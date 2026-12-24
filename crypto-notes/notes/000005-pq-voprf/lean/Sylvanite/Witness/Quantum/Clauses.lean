import Sylvanite.Spec.Claims.Lists
import Sylvanite.Spec.Leak.QExtraRed
import Sylvanite.Spec.Leak.QExtraClaims
import Sylvanite.Spec.Final.QDefined
import Sylvanite.Spec.Final.QCorrect
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Witness.Quantum.SanityPower
/-!
Single clauses of the quantum claims on small inputs: the counts of reductions and simulators refuse a program that
spends more, and the premises on adversaries admit what they should. Each fails if its clause is emptied. The theorem
`frugal_any` shows what the counts leave open.
-/
open ENNReal
namespace Sylvanite.Witness.QClauses
open Final Final.Model Final.Scheme Final.QPrf Quantum Seeding Bridge Sylvanite.Cost
open Sylvanite.Comp hiding pure

section tools
variable {Q : Type} {R : Q → Type} {α : Type}

/-- The query `q`, `n` times, then `k`. -/
def times (q : Q) (k : Comp Q R α) : ℕ → Comp Q R α
  | 0 => k
  | n + 1 => .query q fun _ => times q k n

theorem le_of_times {w : Q → ℕ} {q : Q} (r : R q) (hq : 1 ≤ w q) {k : Comp Q R α} {n m}
    (h : (times q k n).Cost w m) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih => have := h.of_query; have := ih (this.2 r); omega

theorem not_free {w : Q → ℕ} {q : Q} {k : R q → Comp Q R α} (h : (Comp.query q k).Cost w 0) (hq : w q = 1 := by rfl) :
    False := by have := h.of_query.1; omega
end tools

section reductions
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Reg Bytes}

/-- One query, one read, one measurement or one symbol is one too many for the count zero. -/
theorem counts_refuse {E : (C.suite N).cl.Thin} (q : Query _ M) (b : Bytes) (g y) (n o e s : ℕ) :
    ¬ Counts (E := E) (M := M) (.query (.inl (.inl (.inl (.query q)))) fun _ => .pure false) 0 o e s ∧
    ¬ Counts (E := E) (M := M) (.query (.inl (.inl (.inr (.inr b)))) fun _ => .pure false) n 0 e s ∧
    ¬ Counts (E := E) (M := M) (.query (.inl (.inr g)) fun _ => .pure false) n o 0 s ∧
    ¬ Counts (E := E) (M := M) (.query (.inr y) fun _ => .pure false) n o e 0 :=
  ⟨fun h => not_free h.queries, fun h => not_free h.ops, fun h => not_free h.meas,
    fun h => not_free h.syms⟩

theorem countsM_refuse (T : Setting C N) {E u} (q x g y) (n o e s : ℕ) :
    ¬ CountsM T (E := E) (u := u) (M := M) (.query (.inl (.query q)) fun _ => .pure false) 0 o e s ∧
    ¬ CountsM T (E := E) (u := u) (M := M) (.query (.inr (.inl x)) fun _ => .pure false) n 0 e s ∧
    ¬ CountsM T (E := E) (u := u) (M := M) (.query (.inl (.meas g)) fun _ => .pure false) n o 0 s ∧
    ¬ CountsM T (E := E) (u := u) (M := M) (.query (.inr (.inr y)) fun _ => .pure false) n o e 0 :=
  ⟨fun h => not_free h.queries, fun h => not_free h.ops, fun h => not_free h.meas,
    fun h => not_free h.syms⟩

variable (U : Thin C N)

/-- `Uses` implies `Starts` and `Counts`. -/
theorem uses_counts {B : U.Forger M} {size T o e s} (h : U.Uses B size T o e s) :
    U.Starts size ∧ ∀ k, Counts (U.body B k) T o e s :=
  ⟨fun A mat => ⟨h.start A mat, h.quiet A mat⟩, fun k =>
    ⟨(h.queries k).mono_weight (by rintro (((o | _) | _) | _) <;> (try cases o) <;> rfl),
      (h.ops k).mono_weight (by rintro (((o | _) | _) | _) <;> (try cases o) <;> rfl),
      (h.meas k).mono_weight (by rintro ((_ | _) | _) <;> rfl), h.syms k⟩⟩

/-- Hashes, private hashes and programmed entries of the start all count. -/
theorem entry_weights {X : Type} (b v) : wEntry (X := X) (.inl (.hash b)) = 1 ∧
    wEntry (X := X) (.inl (.priv b)) = 1 ∧ wEntry (X := X) (.inl (.put b v)) = 1 := ⟨rfl, rfl, rfl⟩

/-- The start does not depend on the symbols, so the zeros in `Thin.play` stand for any function. -/
theorem starts_refuses {size} (h : U.Starts size) (G G') (A mat t) :
    (U.start A mat).run (semG G) t = (U.start A mat).run (semG G') t := by
  have := (h A mat).2
  generalize U.start A mat = c at this
  induction c generalizing t with
  | pure a => rfl
  | sample p k ih => exact congrArg _ (funext fun b => ih b _ (this.of_sample b))
  | query q k ih =>
    rcases q with q | q
    · exact congrArg _ (funext fun o => ih _ _ (this.of_query.2 _))
    · exact (not_free this).elim

/-- The forger that makes the call `x`, `n` times. -/
def forger (x : Op (RB Bytes Block) M ⊕ TQ C N) (f : (C.suite N).Forgery) (n : ℕ) : U.Forger M := fun _ _ => times (.inl x) (.pure f) n

/-- An instrument, or a read of a long string, that the adversary does not make is refused. -/
theorem plain_refuses (I f) (k : (C.suite N).Pub) {G RG α} (a : α) :
    ¬ U.Plain (M := M) (G := G) (RG := RG) (forger U (.inl (.act I)) f 1) (.pure a) :=
  fun h => not_free (h (fun _ => 1) (fun _ => 0) 0 (.pure _ _) k)

theorem plain_long {b} (hb : ¬ Used b) (f) (k : (C.suite N).Pub) {G RG α} (a : α) :
    ¬ U.Plain (M := M) (G := G) (RG := RG) (forger U (.inr (.inl b)) f 1) (.pure a) :=
  fun h => not_free (h (fun _ => 0) (fun _ => 1) 0 (.pure _ _) k) (if_neg hb)

theorem frugal_refuses (I) (k : (C.suite N).Pub) {G RG α} (a : α) (T o e s) :
    ¬ U.Frugal (M := M) (G := G) (RG := RG)
      (fun _ => .query (.inl (.inl (.inl (.act I)))) fun _ => .pure false) (.pure a) T o e s :=
  fun h => not_free (h.plain (fun _ => 1) (fun _ => 0) 0 (.pure _ _) k)

theorem brisk_refuses (q : Query _ M) (f) (k : (C.suite N).Pub) {Leak} :
    ¬ U.Brisk (M := M) (Leak := Leak) id fun _ _ => forger U (.inl (.query q)) f (2 ^ 50) := fun h => by
  have := h (.pure (0, [], [])) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0 (by constructor <;> exact Cost.pure _ _) rfl rfl rfl k
  have key : ∀ w, w (.inl (.inl (.inl (.query q)))) = 1 → ∀ n m,
      (U.body (forger U (M := M) (.inl (.query q)) f n) k).Cost w m → n ≤ m := fun w hw n => by
    induction n with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ n ih => exact fun m c => by have a := c.of_query; rw [hw] at a; have := ih _ (a.2 ()); omega
  exact absurd (key _ rfl _ _ this) (by norm_num [Count.ops])

variable (T : Setting C N) (π : (C.suite N).pk.Proof)

/-- No other key, and no leakage. -/
def lone : Maker C N := ⟨.pure (0, none), fun _ => .pure 0⟩

theorem expG_start (k) (B : RestS T M Bool) {w n}
    (h : (expG (u := 0) T U.E U.read (standIn π) lone B true (1 : ℕ+) k).Cost w n) : ∃ K G c ks at' pub sec,
    ((stopAt (wStop T true) ((Comp.subst (frontF T at' pub sec) (B ks)).simE (wireF K 0) {}) 0).sim
      (execF T U.E K G U.read c 0) [] >>= fun o => o.1.elim (pure false) (finalE T U.E K 0 true)).Cost w n :=
  ⟨_, _, _, _, _, _, _, (h.of_sample (0 : Fin 1)).of_sample (0 : Fin 1)⟩

/-- Two instruments of their own, or one query, are too many for the searches. -/
theorem frugalM_act (I) (k : (C.suite N).Pub) {G RG β} (a : β) (V o e) :
    ¬ U.FrugalM (M := M) (G := G) (RG := RG) T π lone 0 (fun _ => times (.inl (.inl (.act I))) (.pure false) 2)
      (.pure a) V o e := fun h => by
  obtain ⟨_, _, _, _, _, _, _, c⟩ := expG_start U T π k _ (h.plain (fun _ => 1) (fun _ => 0) 0 0 (.pure _ _) true 1 k)
  have j : Fin I.n := ((I.born M.init).support_nonempty).some.1
  exact not_free (c.of_query.2 j)

theorem frugalM_query (q : Query _ M) (k : (C.suite N).Pub) {G RG β} (a : β) (V o e) :
    ¬ U.FrugalM (M := M) (G := G) (RG := RG) T π lone 0 (fun _ => times (.inl (.inl (.query q))) (.pure false) 1)
      (.pure a) V o e := fun h => by
  obtain ⟨_, _, _, _, _, _, _, c⟩ := expG_start U T π k _ (h.plain (fun _ => 0) (fun _ => 0) 1 0 (.pure _ _) true 1 k)
  exact not_free c

/-- **What the counts leave open.** Any function of the public key, a search for its secret among them, is
frugal at the counts zero: that the reductions compute little is read from their text. -/
theorem frugal_any {G RG α} (A : (Qrom M).Adv G RG α) (h : U.Starts (2 ^ 42)) (f : (C.suite N).Pub → Bool) :
    U.Frugal (fun k => .pure (f k)) A 0 0 0 0 :=
  ⟨h, fun _ => ⟨.pure _ _, .pure _ _, .pure _ _, .pure _ _⟩, fun _ _ _ _ _ => .pure _ _⟩
end reductions

/-- An operation that looks up a longer table is refused. -/
theorem tables_refuse {Q Q₂ β Y : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type} {M : Reg Q} {D₂ : Finset Q₂}
    [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₂ q)] (g L x) {m} (h : m < L.length) :
    ¬ CProg.Tables (cop (.meas g L) : CProg β R R₂ M D₂ Y RY _) m ∧
    ¬ CProg.Tables (cop (.swap L x) : CProg β R R₂ M D₂ Y RY _) m :=
  ⟨fun c => not_free c (if_neg h.not_ge), fun c => not_free c (if_neg h.not_ge)⟩

section simulators
variable {Q Q' Leak : Type} {R : Q → Type} {R' : Q' → Type} {M : Reg Q}

/-- `X` with `n` more classical calls `y` before each instrument. -/
def busy (X : QSim R R' M Leak) (y : Q' ⊕ Triple) (n : ℕ) : QSim R R' M Leak :=
  { X with
    wake := fun s => times (.inr y) (X.wake s) n
    wake_local := fun s K => by
      induction n with
      | zero => exact X.wake_local s K
      | succ n ih => exact .call _ _ fun _ => ih }

theorem spends_refuses (X : QSim R R' M Leak) (p a c) : ¬ (busy X (.inr p) 1).Spends a c :=
  fun h => not_free (h.wake X.init)

theorem spent_weights {M : Reg (Q' ⊕ Triple)} (q : Query (SimR R') M) : wSpent R' (.inl (.query q)) = 1 := rfl

theorem cheap_refuses {M : Reg Bytes} (X : QSim (RB Bytes Block) (RB Bytes Block) M Leak) (b u) {n} (hn : u * 2 ^ 42 < n) :
    ¬ (busy X (.inl b) n).Cheap u := fun ⟨_, ready, h, _⟩ => by
  have := le_of_times (R := SumR OpR (SimR (RB Bytes Block))) (q := Sum.inr (Sum.inl b)) (0 : Block) le_rfl (h.wake X.init).1
  revert this; cases ready X.init <;> simp <;> omega

theorem cheapAt_refuses {M : Reg Bytes} (X : QSim (RB Bytes Block) (RB Bytes Block) M Leak) (b c u) {n} (hn : u * 2 ^ 42 < n) :
    ¬ (busy X (.inl b) n).CheapAt c u := fun ⟨_, ready, h, _⟩ => by
  have := le_of_times (R := SumR OpR (SimR (RB Bytes Block))) (q := Sum.inr (Sum.inl b)) (0 : Block) le_rfl (h.wake X.init).1
  revert this; cases ready X.init <;> simp <;> omega

/-- The start is paid once: two calls in a row cost one start. -/
theorem works_ready {X : QSim R R' M Leak} {w ready boot a h c} (W : X.Works w ready boot a h c) (q q' : SimQ) (s) :
    (X.call (.inr q) s >>= fun o => X.call (.inr q') o.2).Cost w (boot + c + c) := by
  obtain ⟨h₁, h₂⟩ := W.call (.inr q) s
  replace h₁ := h₁.mono (m := boot + c) (by cases ready s <;> simp)
  generalize X.call (.inr q) s = p at h₁ h₂
  generalize boot + c = n at h₁
  induction h₁ with
  | pure o n => cases h₂ with | pure _ r => exact (W.call (.inr q') o.2).1.mono (by simp [r])
  | query x k n _ ih => cases h₂ with | query _ _ r => exact .query' (fun y => ih y (r y)) (by omega)
  | sample p k n _ ih => cases h₂ with | sample _ _ r => exact .sample _ _ _ fun y => ih y (r y)

/-- The exchange of the two values of the input register. -/
def flip : Matrix (Bool × Bool) (Bool × Bool) ℂ := Matrix.of fun v w => if v = (!w.1, w.2) then 1 else 0

/-- The measurement of the input register. -/
noncomputable def look : Instr (Bool × Bool) := .readOff fun w => if w.1 then (1 : Fin 2) else 0

theorem measure_not_local : ¬ (Op.act (R := fun _ => Bool) (M := kickReg Bool) look).Commutes flip := fun h => by
  have := congrFun (congrFun (h (0 : Fin 2)) (true, false)) (false, false)
  change ∑ x : Bool × Bool, flip _ x * look.K _ x _ = ∑ x : Bool × Bool, look.K _ _ x * flip x _ at this
  simp [look, Instr.readOff, Instr.projective, flip, Matrix.diagonal] at this

/-- No simulator begins its answer to a call with this measurement of the adversary's input register. -/
theorem local_refuses (X : QSim (fun _ => Bool) R' (kickReg Bool) Leak) (q s k) :
    X.call q s ≠ .query (.inl (.act (look.onLeft X.e))) k := fun e => by
  have h : Prog.Commutes (onLeft X.e flip) (X.call q s) := X.call_local q s flip
  rw [e] at h
  cases h with | op _ _ h =>
  have := congrFun (congrFun (h (0 : Fin 2)) (X.e.symm ((true, false), X.z₀))) (X.e.symm ((false, false), X.z₀))
  simp [look, Instr.readOff, Instr.projective, Instr.onLeft, onLeft, flip, Matrix.mul_apply, ← X.e.symm.sum_comp,
    Fintype.sum_prod_type, Matrix.diagonal] at this
  change ∑ x : Bool × Bool, _ = ∑ x : Bool × Bool, _ at this
  simp at this
end simulators

section games
variable {Q Leak : Type} {R : Q → Type} (S : Scheme Q R Leak)

/-- After one answer and one point, a second point of that key and tag is refused. -/
theorem tickets_end {Q' R'} (h : S.nOut = 1) (t : Bytes) :
    S.limited (Q' := Q') (R' := R') { cnt := fun _ _ => 1 } (0, t, [1]) { used := [(0, t, [0])] } =
      pure (none, { used := [(0, t, [0])], refused := true }) := by simp [limited, h]

/-- A theft under the named key and an enrolment are allowed; a theft under another key is not. -/
theorem other_counts (i j t D) (h : j ≠ i) : Pw.wOther i (.steal i t) = 0 ∧ Pw.wOther i (.steal j t) = 1 ∧
    Pw.wOther i (.enrol D) = 0 := by simp [Pw.wOther, h]

/-- The uniform law on the bytes may be enrolled at `p = (g + 1) / 256`. -/
theorem loose_allows (g : ℕ) :
    Pw.wLoose g ((g + 1 : ℕ) / 256) (.enrol ((PMF.uniformOfFintype Byte).map ([·]))) = 0 := by
  classical
  refine if_pos ⟨⟨1, by simp⟩, fun s hs => ?_⟩
  rw [Pr, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply]
  gcongr
  · refine le_trans ?_ hs
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun b => ⟨[b.1], b.2⟩) fun a b e => by
      simpa [Subtype.ext_iff] using e
  · exact_mod_cast (by decide +kernel : 256 ≤ Fintype.card Byte)

variable {M : Model Q R} (ok : Bytes → List Bytes → Prop)

/-- For a classical chooser the games of QCorrect.lean are those of Correct.lean. -/
theorem honestIn_checks (A) : S.honestIn (M := M) ok (fun s k => hon (A s k)) = hon (S.honest ok A) := by
  simp only [honestIn, honest, hon_bind]
  congr 1; funext s; congr 1; funext ⟨_, o⟩; rcases o with _ | _ <;> simp [hon_bind]
theorem blindsIn_checks (A) : S.blindsIn (M := M) ok (hon A) = hon (S.blinds ok A) := by
  simp only [blindsIn, blinds, hon_bind, pure_bind]
end games

section model
variable {M : Reg Bytes} {G : Type} {RG : G → Type}

/-- Instruments, and reads of strings of other kinds, are not aimed at a hidden input. -/
theorem aims_skip (I) : Aims (M := M) (G := G) (RG := RG)
    (.query (.inl (.inl (.act I))) fun _ => .query (.inl (.inr [])) fun _ => .pure ()) 0 :=
  .query' (n := 0) (fun _ => .query' (n := 0) (fun _ => .pure _ _) (by simp; decide)) le_rfl

theorem asks_free (I) : Asks (M := Qrom M) (.query (.inl (.act I)) fun _ => .pure ()) 0 :=
  .query' (n := 0) (fun _ => .pure _ _) le_rfl

theorem adds_refuses (I k) : ¬ Adds (M := M) (G := G) (G' := G) (RG := RG) (RG' := RG) (.pure ())
    (.query (.inl (.inl (.act I))) fun _ => .pure ()) k :=
  fun h => not_free (h (Sum.elim (fun _ => 1) fun _ => 0) 0 0 (fun _ _ => le_rfl) (.pure _ _))

/-- A classical hash call leaves the register as it is. -/
theorem hash_keeps (b s) : ∀ o ∈ ((Qrom M).step (.inr b) s).support, o.2.1 = s.1 := fun o h => by
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl

variable {Leak} (S : _ → Scheme Bytes (RB Bytes Block) Leak) (good)

/-- The means are over the games themselves. -/
theorem mean_servers (A) : (qplayMean S good M).servers A = mean fun H => (S H).real (M := qfixed H M) A true := rfl
theorem mean_pw (g p A) : (qplayMean S good M).pw g p A = mean fun H => (S H).pwAdv (M := qfixed H M) g p A := rfl
end model

/-- If a check costs no hash call, the forms with traces imply those without. -/
theorem omuAt_zero {Leak} {M : Reg Bytes} {Γ : Play (Qrom M) Leak} {S k} {Z : Suite} [Nonempty (Fin Z.P.m)] {R : Type 1}
    [QRed R Z] {red : _ → _ → R} {g} (h : QUnforgeableAt 0 Γ S k red g) : QUnforgeable Γ S k red g :=
  fun A n T a b c d e f => by simpa [Count.told] using h A n T a b c d e (by simpa [Count.told] using f)

theorem prfAt_zero {P} {C : Consts P} {N} (U : Thin C N) {M K₁ K₂ Leak} [LinearOrder K₁] [LinearOrder K₂] {T π J}
    {κ₁ : ∀ u, (regE T U.E (u + 1) M).D ↪ K₁} {κ₂ : ∀ u, domO C N (u + 1) M ↪ K₂} {Γ : Play (Qrom M) Leak} {S k r rest Y}
    (h : U.PseudorandomAt T π κ₁ κ₂ J 0 Γ S k r id rest Y) (c : ∀ u V, (Y u V).Cheap (u + 1)) :
    U.PseudorandomG T π κ₁ κ₂ J Γ S k r rest Y :=
  ⟨c, fun A n q u e a V h₁ h₂ h₃ h₄ h₅ h₆ => by
    simpa [Count.told] using h.2 A n q u e a V h₁ h₂ h₃ h₄ h₅ (by simpa [Count.told] using h₆)⟩

/-- Without calls, traces add no hash call, and the terms of the bounds are small or zero. -/
theorem told_hash (h c) : (Count.told ⟨h, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ c).hash = h := by simp [Count.told]

theorem numbers_small (k : Numbers) (g f t : ℕ) : let n : Count := ⟨2 ^ 40, 1, 0, 2 ^ 10, 0, 0, 0, 0, 0, 0, 0⟩
    n.heardAt (2 ^ 20) ≤ 2 ^ 41 ∧ n.ops ≤ 2 ^ 44 ∧ extracting 0 0 = 0 ∧ k.qserver g 0 1 0 0 0 = (1 / 2 ^ 116) ^ 2 ∧
    qfailBound f t ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0 0 = 0 :=
  ⟨max_le (Nat.succ_le_of_lt (Nat.sqrt_lt'.2 (by decide))) (by decide), by decide, by simp [extracting],
    by simp [Numbers.qserver, rt], by simp [qfailBound]⟩

end Sylvanite.Witness.QClauses
