import Sylvanite.Spec.QuantumSeek
import Sylvanite.Proof.Math.Quantum.PrfPwKey
import Sylvanite.Proof.Math.Quantum.LazyInst
import Sylvanite.Proof.Math.Quantum.PrfOuterClosed
/-! What the front and the search on strings cost. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Seeding Bridge Function Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {M : Reg Bytes} {α : Type} {d : (C.suite N).ServerKey}

/-- A request costs `e` and a direct evaluation `v`. -/
def wSrv (e v : ℕ) : Srv → ℕ
  | .eval .. => e
  | .value .. => v
  | _ => 0

section Front
variable {w : FQ C N u M → ℕ} {h c e v : ℕ}
  (hh : ∀ k t, w (.inl (.inr (.inr (.inl (.inl (.ht k t)))))) ≤ h)
  (hc : ∀ x, w (.inr (.inl x)) ≤ c) (he : ∀ i t ct x, w (.inr (.inr (.eval i t ct x))) ≤ e)
  (hv : ∀ i t x, w (.inr (.inr (.value i t x))) ≤ v) (h0 : ∀ i, w (.inr (.inr (.corrupt i))) = 0)
include hh hc he hv h0

theorem cost_frontF (at' pub sec x) : (frontF T (u := u) at' pub sec x).Cost w
    (Sum.elim (fun x => w (.inl x)) (wSrv (h + c + e) v) x) := by
  rcases x with x | q
  · exact Cost.ask _
  cases q <;> simp only [frontF, transC]
  case corrupt i =>
    cases at' i
    exacts [.pure _ _, ((Cost.ask _).mono (h0 _).le).bind (m := 0) fun _ => .pure _ _]
  case eval i t req =>
    cases at' i; · exact .pure _ _
    dsimp only [Option.elim]
    split
    swap; · exact .pure _ _
    rw [subst_bind]
    refine Cost.bind' (n := h) (m := c + e) (((Cost.ask _).mono (hh ..)).bind (m := 0)
      fun _ => .pure _ _) (fun r => ?_) (by simp [wSrv, add_assoc])
    split
    swap; · exact .pure _ _
    rw [subst_bind]
    refine Cost.bind (((Cost.ask _).mono (hc _)).bind (m := 0) fun _ => .pure _ _) fun r => ?_
    split
    swap; · exact .pure _ _
    exact ((Cost.ask _).mono (he ..)).bind (m := 0) fun _ => .pure _ _
  case value i t x =>
    cases at' i; · exact .pure _ _
    dsimp only [Option.elim]
    split
    exacts [((Cost.ask _).mono (hv ..)).bind (m := 0) fun _ => .pure _ _, .pure _ _]
  all_goals exact .pure _ _

theorem cost_advF {A : RestS T M α} {n} (hA : ∀ m, Cost
    (Sum.elim (fun x => w (.inl x)) (wSrv (h + c + e) v)) (A m) n) (ks sec) :
    (advF T d A ks sec).Cost w n := by
  refine Cost.bind' (n := 0) ?_ (fun _ => Cost.subst (cost_frontF hh hc he hv h0 _ _ _) (hA _))
    (by simp)
  induction failed u ks with
  | nil => exact .pure _ _
  | cons j l ih => exact ((Cost.ask _).mono (h0 _).le).bind (m := 0) fun _ => ih
end Front

/-- The typed query behind a hash outside the client's proof. -/
def typedOf : Q₂ C N → (C.seeding N).Q
  | .inl q => .inl (.inl q)
  | .inr (.inl q) => .inl (.inr (.inr q))
  | .inr (.inr q) => .inr q

theorem cost_via₂ {Y RY} {ι : ∀ q : (C.seeding N).Q, Comp Y RY ((C.seeding N).R q)} {w : Y → ℕ}
    {z : (C.seeding N).Q → ℕ} (h : ∀ q, (ι q).Cost w (z q)) (q) :
    (via₂ ι q).Cost w (z (typedOf q)) := by
  rcases q with q | q | q <;> exact h _

/-- The maker makes at most `y` calls for the given key and `u` others. -/
def Maker.Calls (J : Maker C N) (u y : ℕ) : Prop :=
  ∀ k, ∃ a b, (J.first k).QBound a ∧ (iter J.mk u).QBound b ∧ a + b ≤ y

variable (T u) in
theorem Maker.calls_plain : (Maker.plain T).Calls u (u * (P.keyTries * (3 * T.cpk + 8) + 1)) :=
  fun _ => ⟨0, _, .pure _ _, iter_cost (mk₂_cost T) u, by simp⟩

variable {J : Maker C N} {y : ℕ}

theorem cost_amongS (hJ : J.Calls u y) {Y RY} {rd : ∀ q : Q₂ C N, Comp Y RY (R₂ C N q)} {w : Y → ℕ}
    {r n} {F : List (Made C N) → Fin (u + 1) → Comp Y RY Bool} (hr : ∀ q, (rd q).Cost w r)
    (hF : ∀ ks i, (F ks i).Cost w n) (k) : (amongS T d J rd F k).Cost w (y * r + n) := by
  obtain ⟨a, b, ha, hb, e⟩ := hJ k
  have c : ∀ {β m} {c : Comp _ (R₂ C N) β}, c.QBound m → (c.subst rd).Cost w (r * m) := fun h =>
    Cost.subst (w := fun _ => r) hr ((h.smul r).mono_weight (by simp))
  exact ((c ha).bind fun _ => .sample _ _ _ fun _ => (c hb).bind fun _ => hF _ _).mono (by nlinarith)

/-- The server, at a weight `z` of its hashes and `s` of a symbol. -/
theorem cost_symSrv {z : Q₂ C N → ℕ} {a s : ℕ} (ht : ∀ k t, z (.inl (.ht k t)) ≤ a)
    (h1 : ∀ k t x, z (.inl (.h1 k t x)) ≤ a) (h2 : ∀ k t x y, z (.inl (.h2 k t x y)) ≤ a)
    (hc : ∀ k t c y x, z (.inl (.hc k t c y x)) ≤ a) (K G n) (y : PQ (C.suite N) u) (st) :
    (symSrv (RR := RR C N) K G n (.inr y) st).Cost (Sum.elim z fun _ => s)
      (match y with
        | .eval .. => 2 * a + s * (P.nMain + P.nChk)
        | .value .. => 3 * a + s
        | .corrupt _ => 0) := by
  have hq : ∀ q, z (.inl q) ≤ a → (liftL (askH q) : SM (C.suite N) (RR C N) _).Cost
      (Sum.elim z fun _ => s) a := fun q h => ((Cost.ask (w := z) _).mono h).liftL
  have ok : ∀ {β} i {c : (C.suite N).Sym β} {m}, c.QBound m →
      (onKey (RR := RR C N) G n i c).Cost (Sum.elim z fun _ => s) (s * m) := fun i c m h => by
    unfold onKey
    split_ifs
    · exact ((h.smul s).mono_weight (by simp)).liftR
    · exact (Cost.subst (w := fun _ => 0) (fun _ => .pure _ _) (Cost.zero _)).mono (Nat.zero_le _)
  cases y with
  | corrupt => exact .pure _ _
  | eval i t ct x =>
    refine (hq _ (ht ..)).bind' (m := s * (P.nMain + P.nChk) + a) (fun r => ?_) (by dsimp only; omega)
    split
    swap; · exact .pure _ _
    split
    · exact .pure _ _
    split
    · exact .pure _ _
    refine Cost.bind' (m := a) (ok _ (forFin_qbound _ fun j => symbol_qbound ..)) (fun c => ?_)
      (by simp; exact le_rfl)
    dsimp only
    split
    exacts [.pure _ _, ((hq _ (hc ..)).map _).bind (m := 0) fun _ => .pure _ _]
  | value i t x =>
    refine (hq _ (ht ..)).bind' (m := a + (s * 1 + a)) (fun r => ?_) (by dsimp only; omega)
    split
    swap; · exact .pure _ _
    refine (hq _ (h1 ..)).bind fun r => (ok _ (Cost.ask _)).bind fun y => ?_
    split
    exacts [.pure _ _, (hq _ (h2 ..)).map _]

variable {E : (C.suite N).cl.Thin}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}

section Count
variable {v : TQry (RB Bytes Block) M E.T E.D E.Tab (C.suite N).SymQ → ℕ} {a b s : ℕ}
  (hr : ∀ q, v (.inl (.inl (.inr q))) = a) (hm : ∀ g, v (.inl (.inr g)) = b)
  (hy : ∀ y, v (.inr y) = s) {sz iH cv ca} (z : SizesR E ρ sz iH cv ca)

variable (a b s iH cv ca) in
/-- What each call of the front costs: `a` for a read, `b` for a measurement, `s` for a symbol. -/
def wFront (sz : (C.seeding N).Q → ℕ) (o : Op (RB Bytes Block) M → ℕ) : FQ C N u M → ℕ
  | .inl (.inl x) => o x
  | .inl (.inr (.inl _)) => a * 2
  | .inl (.inr (.inr q)) => a * sz q
  | .inr (.inl _) => a * (cv + ca) + b
  | .inr (.inr (.eval ..)) => 2 * (a * iH) + s * (P.nMain + P.nChk)
  | .inr (.inr (.value ..)) => 3 * (a * iH) + s
  | .inr (.inr (.corrupt _)) => 0

include hr z in
theorem cost_rdS (q) : (rdS E ρ q).Cost v (a * sz (typedOf q)) :=
  cost_reads E hr (cost_via₂ z.read q).liftR

include hr hm z in
theorem cost_checkS (st K π) : (E.check (fun q => ρ (.inl (.inr (.inl q)))) st K π :
    SProg E Block M _).Cost v (a * (cv + ca) + b) := by
  unfold ProofSys.Thin.check
  rcases z.aux st K π with ha | ha
  · refine (cost_reads E hr (Cost.subst (qbound_at z) (z.verify ..))).bind' (m := a * ca + b)
      (fun b => ?_) (by rw [mul_add, add_assoc])
    split
    · exact (cost_reads E hr (Cost.liftR (Cost.subst (fun q => z.read _) ha))).bind fun xs =>
        ((Cost.ask _).mono (hm _).le).map _
    · exact .pure _ _
  · rw [ha]; exact .pure _ _

include hr hm hy z

theorem cost_seekStep (ks n x st) : (seekStep T (u := u) d E ρ ks n x st).Cost v
    (wFront a b s iH cv ca sz (fun o => v (.inl (.inl (.inl o)))) x) := by
  rcases x with (o | b | q) | x | y
  · exact (Cost.ask _).map _
  · refine (cost_reads E hr (Cost.bind (n := 1) (m := 1) (Cost.ask _).liftR fun r => ?_)).map _
    cases (carve T.β E).src b
    exacts [.pure _ _, (Cost.ask _).map _]
  · refine (cost_reads E hr ?_).map _
    rcases q with (q | q | q) | q
    case inl.inr.inl => exact qbound_at z q
    all_goals exact (z.read _).liftR
  · exact (cost_checkS hr hm z ..).map _
  · refine Cost.map (Cost.subst (w := Sum.elim (fun q => a * sz (typedOf q)) fun _ => s) ?_
      ((cost_symSrv (a := a * iH) (fun _ _ => Nat.mul_le_mul_left _ (z.ht ..))
        (fun _ _ _ => Nat.mul_le_mul_left _ (z.h1 ..)) (fun _ _ _ _ => Nat.mul_le_mul_left _ (z.h2 ..))
        (fun _ _ _ _ _ => Nat.mul_le_mul_left _ (z.hc ..)) _ _ _ y st).mono ?_)) _
    · rintro (q | q)
      exacts [cost_rdS hr z q, (Cost.ask _).mono (hy q).le]
    · cases y <;> exact le_rfl

/-- The other keys, then the adversary's calls. -/
theorem cost_seekS (hJ : J.Calls u y) {m n} (hs : ∀ q, sz q ≤ m) {A : Fin (u + 1) → RestS T M α}
    (hA : ∀ i l, Cost (Sum.elim (Sum.elim (fun o => v (.inl (.inl (.inl o))))
        (Sum.elim (fun _ => a * 2) fun q => a * sz q))
      (wSrv (a * (3 * iH + (cv + ca)) + b + s * (P.nMain + P.nChk)) (3 * (a * iH) + s))) (A i l) n)
    (W k) : (seekG T d E ρ J A W k).Cost v (y * (a * m) + n) := by
  refine cost_amongS hJ (fun q => (cost_rdS hr z q).mono (Nat.mul_le_mul_left _ (hs _))) (fun ks i => ?_) k
  split_ifs
  swap; · exact .pure _ _
  refine (Cost.simE (cost_seekStep hr hm hy z ks i) (cost_advF (h := a * iH)
    (fun _ _ => Nat.mul_le_mul_left _ (z.ht ..)) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ => rfl) (fun l => (hA i l).mono_weight ?_) _ _) _).map _
  rintro ((_ | _ | _) | q)
  iterate 3 exact le_rfl
  cases q
  case eval =>
    show a * iH + (a * (cv + ca) + b) + (2 * (a * iH) + s * (P.nMain + P.nChk)) ≤
      a * (3 * iH + (cv + ca)) + b + s * (P.nMain + P.nChk)
    exact le_of_eq (by ring)
  all_goals exact le_rfl
end Count

theorem Counts.wQuery {c : SProg E Block M Bool} {n ops e syms} (h : Counts c n ops e syms) :
    c.Cost wQuery n := h.queries.mono_weight fun x => by
  rcases x with (((_ | _) | _) | _) | _ <;> exact le_rfl

theorem Counts.mono {c : SProg E Block M Bool} {n ops e syms n' ops' e' syms'}
    (h : Counts c n ops e syms) (h₁ : n ≤ n') (h₂ : ops ≤ ops') (h₃ : e ≤ e') (h₄ : syms ≤ syms') :
    Counts c n' ops' e' syms' := ⟨h.1.mono h₁, h.2.mono h₂, h.3.mono h₃, h.4.mono h₄⟩

theorem seek_counts (hJ : J.Calls u y) {sz iH cv ca m} (z : SizesR E ρ sz iH cv ca) (hs : ∀ q, sz q ≤ m) (h2 : 2 ≤ m)
    {A : Fin (u + 1) → RestS T M α} {qH qU qE qV} (hA : ∀ i l, SlimBound (A i l) qH qU qE qV) (W k) :
    Counts (seekG T d E ρ J A W k) qH
      (m * (y + qH) + (3 * iH + (cv + ca) + 1) * qE + 3 * iH * qV)
      qE (winN P qE qV) where
  queries := (cost_seekS (a := 0) (b := 0) (s := 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) z hJ hs
    (fun i l => (hA i l).hash.mono_weight fun x => by
      rcases x with ((_ | _) | _ | _) | q
      iterate 2 exact le_rfl
      iterate 2 exact (Nat.zero_mul _).trans_le (Nat.zero_le _)
      cases q
      case eval => show 0 * _ + 0 + 0 * _ ≤ 0; omega
      case value => show 3 * (0 * iH) + 0 ≤ 0; omega
      all_goals exact Nat.zero_le _) W k).mono (by simp)
  ops := (cost_seekS (a := 1) (b := 1) (s := 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) z hJ hs
    (fun i l => (Cost.add (Cost.add (Cost.smul m (hA i l).hash)
      (Cost.smul (3 * iH + (cv + ca) + 1) (hA i l).eval)) (Cost.smul (3 * iH) (hA i l).value)).mono_weight
      fun x => by
      rcases x with ((_ | _) | _ | q) | q
      · exact Nat.zero_le _
      · show 1 ≤ m * 1 + _ + _; omega
      · show 1 * 2 ≤ m * 1 + _ + _; omega
      · have := hs q; show 1 * sz q ≤ m * 1 + _ + _; omega
      · cases q
        case eval => show 1 * _ + 1 + 0 * _ ≤ m * 0 + _ * 1 + _ * 0; omega
        case value => show 3 * (1 * iH) + 0 ≤ m * 0 + _ * 0 + _ * 1; omega
        all_goals exact Nat.zero_le _) W k).mono (le_of_eq (by ring))
  meas := (cost_seekS (a := 0) (b := 1) (s := 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) z hJ hs
    (fun i l => Cost.mono_weight (h := (hA i l).eval) fun x => by
      rcases x with (_ | _ | _) | q
      · exact le_rfl
      iterate 2 exact (Nat.zero_mul _).trans_le (Nat.zero_le _)
      cases q
      case eval => show 0 * _ + 1 + 0 * _ ≤ 1; omega
      case value => show 3 * (0 * iH) + 0 ≤ 0; omega
      all_goals exact Nat.zero_le _) W k).mono (by simp)
  syms := (cost_seekS (a := 0) (b := 0) (s := 1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) z hJ hs
    (fun i l => (Cost.add (Cost.smul (P.nMain + P.nChk) (hA i l).eval) (hA i l).value).mono_weight
      fun x => by
      rcases x with (_ | _ | _) | q
      · exact Nat.zero_le _
      iterate 2 exact (Nat.zero_mul _).trans_le (Nat.zero_le _)
      cases q
      case eval => show 0 * _ + 0 + 1 * _ ≤ _ * 1 + 0; omega
      case value => show 3 * (0 * iH) + 1 ≤ _ * 0 + 1; omega
      all_goals exact Nat.zero_le _) W k).mono (by simp [winN])

section Strings
variable {v : Bytes → ℕ} {p₀ : Op (RB Bytes Block) M → ℕ} (hρ : ∀ q, (ρ q).Cost v 0)
include hρ

theorem strings_reads {α} {p : Comp (E.T ⊕ Bytes) (SumR (fun _ => E.D) (RB Bytes Block)) α} {m}
    (h : p.Cost (Sum.elim (fun _ => 0) v) m) :
    (TProg.reads p : SProg E Block M α).Cost (Seeding.wStr p₀ v) m :=
  Cost.subst (by rintro (_ | _) <;> exact Cost.ask _) h

theorem strings_at (q) :
    (E.read (fun q => ρ (.inl (.inr (.inl q)))) q).Cost (Sum.elim (fun _ => 0) v) 0 := by
  unfold ProofSys.Thin.read
  cases E.src q
  exacts [(hρ _).liftR, (Cost.ask _).map _]

theorem strings_readS (q) : (readS T.β E ρ q).Cost (Sum.elim (fun _ => 0) v)
    (Sum.elim v (fun _ => 0) q) := by
  rcases q with b | (q | q | q) | q
  · refine Cost.bind (m := 0) (Cost.ask (w := v) b).liftR fun r => ?_
    cases (carve T.β E).src b
    exacts [.pure _ _, (Cost.ask _).map _]
  exacts [(hρ _).liftR, strings_at hρ q, (hρ _).liftR, (hρ _).liftR]

/-- If `ρ` asks no string of weight `v`, the search asks those of the adversary only. -/
theorem seekS_strings (hJ : J.Calls u y) {A : Fin (u + 1) → RestS T M α} {n}
    (hA : ∀ i l, Cost (fun | .inl (.inl o) => p₀ o | .inl (.inr (.inl b)) => v b | _ => 0) (A i l) n)
    (W k) :
    (seekG T d E ρ J A W k).Cost (Seeding.wStr p₀ v) n := by
  have rd : ∀ q, (rdS (M := M) E ρ q).Cost (Seeding.wStr p₀ v) 0 := fun q =>
    strings_reads hρ (cost_via₂ (z := fun _ => 0) hρ q).liftR
  refine (cost_amongS hJ (n := n) rd (fun ks i => ?_) k).mono (by simp)
  split_ifs
  swap; · exact .pure _ _
  refine (Cost.simE (w := fun | .inl (.inl o) => p₀ o | .inl (.inr (.inl b)) => v b | _ => 0) (fun x st => ?_)
    (cost_advF (h := 0) (c := 0) (e := 0) (v := 0) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => rfl)
      (fun l => (hA i l).mono_weight ?_) _ _) _).map _
  · rcases x with (o | b | q) | x | y
    · exact (Cost.ask _).map _
    · exact (strings_reads hρ (strings_readS hρ (.inl b))).map _
    · exact (strings_reads hρ (strings_readS hρ (.inr q))).map _
    · refine Cost.map (Cost.bind (n := 0) (m := 0) (strings_reads hρ
        (Cost.subst (w := fun _ => 0) (strings_at hρ) (Cost.zero _))) fun b => ?_) _
      split
      · exact Cost.bind (m := 0) (strings_reads hρ (Cost.liftR (Cost.subst (w := fun _ => 0)
          (fun _ => hρ _) (Cost.zero _)))) fun _ => (Cost.ask _).map _
      · exact .pure _ _
    · exact (Cost.subst (w := fun _ => 0) (by rintro (_ | _); exacts [rd _, Cost.ask _])
        (Cost.zero _)).map _
  · rintro ((_ | _ | _) | q)
    iterate 3 exact le_rfl
    cases q <;> exact le_rfl
end Strings

end Sylvanite.Final.QPrf
