import Pingo.Folding.Witness.Fold
import Pingo.Folding.Proof.Digests

/-! # Witnesses for the folding with coins from a hash

A false proof passes with the chance of one weight, so the event of the claims can occur. It passes for certain if the
equations may read the weights, or if all digests are equal. -/
noncomputable section
namespace Pingo.Folding.Witness
open Finset Function Classical Common
open scoped ENNReal
variable {S : Shape} {F α : Type}

theorem logs_grows (p : Prog (Call S F) (Ans S F) α) (L : Log S F) : Leaves (fun r => L <:+ r.2) (logs p L) := by
  induction p generalizing L with
  | ret a => exact List.suffix_rfl
  | draw l k ih => exact fun b => ih b L
  | ask x k ih => exact fun a => leaves_mono (ih a _) fun r h => (List.suffix_cons _ _).trans h

theorem chance_le {D : PMF S.Digest} {ν : PMF F} {O : (z : S.Other) → PMF (S.Reply z)} {P : Prog (Call S F) (Ans S F) α}
    {E E' : Log S F → Prop} [Field F] (h : Leaves (fun r => Single r.2 → E r.2 → E' r.2) (logs P [])) :
    chance D ν O P E ≤ chance D ν O P E' := by
  have s := (mean_ind_eq_zero _ _).1 (logsClaim.2.2 D ν O P)
  refine mean_ind_mono _ fun r hr => ?_
  have single := not_not.1 (s r hr)
  obtain ⟨T, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves h T t ht single

/-- The premise of `Digests` on the load is met by each program with `Q` calls that hold one digest at most. -/
theorem load_le {held : Call S F → List S.Digest} (h : ∀ c, (held c).length ≤ 1) {P : Prog (Call S F) (Ans S F) α} {Q : ℕ}
    (hP : P.Calls (fun _ => true) Q) (L : Log S F) : Leaves (fun r => load held r.2 ≤ load held L + Q) (logs P L) := by
  induction P generalizing L Q with
  | ret a => exact Nat.le_add_right _ _
  | draw l k ih => exact fun b => ih b (hP b) L
  | ask x k ih =>
    refine fun a => leaves_mono (ih a (hP.2 a) _) fun r hr => hr.trans ?_
    have := hP.1
    simp only [load_cons, max_eq_left (h x), Bool.toNat_true] at this ⊢
    omega

variable [Field F]

/-- One proof in a view, which lists the values of the proof. There is one first input and no other label. -/
abbrev one (F Digest : Type) (m n : ℕ) : Shape := ⟨Unit, (Fin n → F × F) × F, Empty, fun _ => Unit, Digest, m, n, 1⟩

variable {Digest : Type} {m n : ℕ}

/-- The proof in a view. -/
def see (u : (Fin n → F × F) × F) (_ : Fin 1) : Option (Proof (one F Digest m n) F) := some ⟨(), u.1, u.2⟩

/-- The prover runs on the system `E`, a checker makes its calls, and the view is hashed. -/
def play (E : System F m n) : Prog (Call (one F Digest m n) F) (Ans _ F) Unit := do
  let π ← prove (S := one F Digest m n) () E
  let _ ← coins π
  let _ ← call (Call.view (S := one F Digest m n) (π.v, π.x))
  pure ()

theorem play_calls (E : System F m n) : (play (Digest := Digest) E).Calls Call.counts (2 * n + 4) :=
  Prog.Calls.bind_le ((logsClaim (S := one F Digest m n)).2.1 () E) (fun π => Prog.Calls.bind (logsClaim.1 π []).1 fun _ =>
    Prog.Calls.bind (Prog.Calls.call_one _) fun _ => Prog.Calls.pure _ 0) (by show n + 1 + (n + 2 + (1 + 0)) ≤ _; omega)

theorem play_leaves (two : (2 : F) ≠ 0) (E : System F m n) (hE : E.Holds) :
    Leaves (fun r => Single r.2 → ∃ u d γ c, ⟨.view u, (d, γ)⟩ ∈ r.2 ∧ Chain r.2 ⟨(), u.1, u.2⟩ c ∧
      delta (S := one F Digest m n) E ⟨(), u.1, u.2⟩ c = 0) (logs (play (Digest := Digest) E) []) := by
  rw [play, logs_seq]
  refine leaves_bind (completeHashed (S := one F Digest m n) two () E hE []) fun r hr => ?_
  rw [logs_seq]
  refine leaves_bind (logs_coins r.1 r.2) fun t ⟨x, ch⟩ a hS => ?_
  have ch' : Chain (⟨.view (r.1.v, r.1.x), a⟩ :: t.2) r.1 t.1 :=
    ⟨List.mem_cons_of_mem _ ch.1, fun l => List.mem_cons_of_mem _ (ch.2.1 l), List.mem_cons_of_mem _ ch.2.2⟩
  exact ⟨(r.1.v, r.1.x), a.1, a.2, t.1, List.mem_cons_self, ch', hr _ (x.trans (List.suffix_cons _ _)) hS _ ch'⟩

/-- The equations `g_j = 0`. -/
def plain (h : m ≤ 2 ^ n) (g : Fin m → F) : System F m n where
  gap := g
  claim w := ⟨vec g, vec w, 0⟩
  weighs w := by rw [dot_vec h, sub_zero]; exact sum_congr rfl fun j _ => mul_comm _ _
  mask := 0

/-- A prover that follows Fold on the claim of `plain (g w)` at all weights `w` that cancel `g w`. -/
def lucky (h : m ≤ 2 ^ n) (g : (Fin m → F) → Fin m → F) : System F m n where
  gap := 0
  claim w := if ∑ j, w j * g w j = 0 then (plain h (g w)).claim w else ⟨0, 0, 0⟩
  weighs w := by
    split_ifs with e
    · rw [(plain h (g w)).weighs w]; simpa [plain] using e
    · simp [dot]
  mask := 0

/-- **The event can occur.** One false equation passes if its weight is zero. At the numbers of the design this is the chance
`2^-254` with 22 calls, where the claim gives `22 · 2^-253 + 22² · 2^-512`. -/
theorem passes (two : (2 : F) ≠ 0) (h : m + 1 ≤ 2 ^ n) (D : PMF Digest) (ν : PMF F) (O) :
    ν 0 ≤ chance (S := one F Digest (m + 1) n) D ν O (play (lucky h fun _ => Pi.single 0 1))
      (Fooled (fun _ => plain h (Pi.single 0 1)) see) := by
  refine le_trans ?_ (chance_le (E := fun L => ∃ d w, ⟨.first (), (d, w)⟩ ∈ L ∧ w 0 = 0)
    (leaves_mono (play_leaves two _ fun _ => rfl) fun r hr hS ⟨d, w, x, z⟩ => ?_))
  · rw [chance_eq]
    refine le_trans ?_ (mean_bind ..).ge
    refine le_trans ?_ (mean_map ..).ge
    rw [ro_none _ rfl]
    refine le_trans ?_ ((mean_map ..).trans (mean_first (S := one F Digest (m + 1) n) D ν O () _)).ge
    refine le_mean _ fun d _ => ?_
    have e : ν 0 = mean (each (m + 1) fun _ => ν) fun w => ind (w 0 = 0) := by
      simp only [each_succ, mean_bind', mean_pure', Fin.cons_zero, mean_const, mean_ind_eq]
    rw [e]
    refine mean_mono _ fun w _ => ?_
    by_cases z : w 0 = 0
    · rw [ind_pos z]
      refine le_mean _ fun r hr => (ind_pos ⟨d, w, ?_, z⟩).ge
      refine lawWith_inv (Inv := fun u : Log _ F × Tab _ => ⟨.first (), (d, w)⟩ ∈ u.1) (fun c u hu t ht => ?_) _
        List.mem_cons_self r hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
      exact List.mem_cons_of_mem _ hu
    · simp [ind_neg z]
  · obtain ⟨u, d', γ, c, hv, ch, zero⟩ := hr hS
    obtain rfl : w = c.w := (Prod.mk.inj (hS _ _ _ x ch.1)).2
    refine ⟨u, d', γ, 0, hv, fun p π e => ?_, 0, _, rfl, fun t => by simpa [plain] using t 0, .inl rfl⟩
    cases e
    refine ⟨c, ch, zero.symm.trans ?_⟩
    simp [delta, lucky, plain, Pi.single_apply, z]

theorem passes_design (O) : 1 / 2 ^ 254 ≤ chance (S := one Fp Dig 37 9) (unif Dig) feLaw O
    (play (lucky (by norm_num) fun _ => Pi.single 0 1)) (Fooled (fun _ => plain (by norm_num) (Pi.single 0 1)) see) :=
  mass.2.1.ge.trans (passes two_ne (m := 36) _ _ _ O)

/-- Nearly all of a chance lies off clashes. -/
theorem off_clash {D : PMF S.Digest} {ν : PMF F} {O : (z : S.Other) → PMF (S.Reply z)} {η : ℝ≥0∞} (hD : ∀ d, D d ≤ η)
    {P : Prog (Call S F) (Ans S F) α} {Q : ℕ} (hP : P.Calls Call.counts Q) (E : Log S F → Prop) :
    chance D ν O P E ≤ chance D ν O P (fun L => E L ∧ ¬ Clash L) + Q ^ 2 * η :=
  le_trans ((mean_ind_mono _ fun r _ x => by tauto).trans (mean_ind_or_le _ _ _)) (add_le_add le_rfl (clashes D ν O η hD P Q hP))

theorem passes_off_clash (O) : 1 / 2 ^ 254 ≤ chance (S := one Fp Dig 37 9) (unif Dig) feLaw O
    (play (lucky (by norm_num) fun _ => Pi.single 0 1))
    (fun L => Fooled (fun _ => plain (by norm_num) (Pi.single 0 1)) see L ∧ ¬ Clash L) + (22 : ℕ) ^ 2 * (2 ^ 512)⁻¹ :=
  (passes_design O).trans (off_clash (S := one Fp Dig 37 9) (fun x => by rw [unif_apply, card_Dig]) (play_calls _) _)

/-- The same run meets `FooledRead`. -/
theorem reads_design (O) : 1 / 2 ^ 254 ≤ chance (S := one Fp Dig 37 9) (unif Dig) feLaw O
    (play (lucky (by norm_num) fun _ => Pi.single 0 1))
    (FooledRead (fun _ _ => pure (plain (by norm_num) (Pi.single 0 1)))
      fun _ u => pure fun p => (see u p).map fun π => (π, plain (by norm_num) (Pi.single 0 1))) :=
  (passes_design O).trans (chance_mono fun _ hS h => fooledRead_of_fooled hS h)

/-- A proof with `Δ = 1` passes through the weight 0 of its view, and not through the weight 1. -/
theorem view_branch : Passes (S := one F Unit 1 0) (fun _ => (0 : F)) (fun _ => 1) (fun _ => False) 0 ∧
    ¬ Passes (S := one F Unit 1 0) (fun _ => (1 : F)) (fun _ => 1) (fun _ => False) 0 := by simp [Passes, total]

/-- A request for a folding at the numbers of the design, with masks that have hidden pieces. -/
def job (h₀ : Dig) (X Y : ℕ → Fp) (a : (Fin 9 → Fp × Fp) × Fp) : Job (one Fp Dig 37 9) Fp (19 * (19 / 2 ^ 255)) :=
  ⟨h₀, X, Y, 436, by norm_num, masks 9 a, (mass.2.2.2 9 a).trans_eq (by norm_num)⟩

/-- One equation and no level. The gap is a value under another label. -/
abbrev late (F : Type) : Shape := ⟨Unit, Unit, Unit, fun _ => F, Unit, 1, 0, 1⟩

/-- A log with no clash meets `FooledRead` although the value that fixes the equation is drawn after all other calls. -/
theorem reads_late :
    let sys : Prog Unit (fun _ => F) (System F 1 0) := (fun g => plain le_rfl fun _ => g) <$> call ()
    let L : Log (late F) F := [⟨.other (), (1 : F)⟩, ⟨.view (), ((), 0)⟩, ⟨.last () 1, (0 : F)⟩, ⟨.first (), ((), 0)⟩]
    FooledRead (S := late F) (fun _ _ => sys) (fun _ _ => (fun E _ => some (⟨(), Fin.elim0, 1⟩, E)) <$> sys) L ∧ ¬ Clash L := by
  refine ⟨⟨_, (), (), 0, 0, _, ⟨List.suffix_cons _ _, by simp⟩, ⟨_, .head _, rfl⟩, fun p π E e => ?_, 0, _, _, rfl,
    fun t => one_ne_zero (t 0), .inl rfl⟩, ?_⟩
  · cases e
    refine ⟨⟨fun _ => (), 0, Fin.elim0, 0⟩, [], ⟨.tail _ (.tail _ (.tail _ (.head _))), fun l => l.elim0,
      .tail _ (.tail _ (.head _))⟩, ?_, ⟨⟨[_, _, _], rfl⟩, by simp⟩, _, .head _, rfl⟩
    simp [delta, point, close, plain, vec]
  · rintro ⟨A, e, d, x, g, e', y, -⟩
    rcases enters_cons x with x | ⟨rfl, -⟩; rotate_left; · cases g
    rcases enters_cons x with x | ⟨rfl, -⟩; rotate_left; · cases g
    rcases enters_cons x with x | ⟨rfl, -⟩; rotate_left; · cases g
    rcases enters_cons x with x | ⟨-, rfl, -⟩
    · simpa using x.1
    · cases y

/-! ## Control: weights that are known before the entries -/

/-- The event `Fooled` for one proof, if its equations may read the weights. -/
def FooledKnown (sys : (Fin m → F) → System F m n) (L : Log (one F Digest m n) F) : Prop :=
  ∃ u d γ c, ⟨.view u, (d, γ)⟩ ∈ L ∧ Chain L ⟨(), u.1, u.2⟩ c ∧ ¬ (sys c.w).Holds ∧
    delta (S := one F Digest m n) (sys c.w) ⟨(), u.1, u.2⟩ c = 0

/-- Gaps that are not all zero and that the weights `w` cancel. -/
def against (w : Fin (m + 2) → F) : Fin (m + 2) → F :=
  if w 0 = 0 then Pi.single 0 1 else Pi.single 0 (w 1) - Pi.single 1 (w 0)

theorem against_sum (w : Fin (m + 2) → F) : ∑ j, w j * against w j = 0 := by
  unfold against
  split_ifs with e
  · simp [Pi.single_apply, e]
  · simp [Pi.single_apply, mul_sub, sum_sub_distrib, mul_comm]
theorem against_ne (w : Fin (m + 2) → F) : ¬ ∀ j, against w j = 0 := fun t => by
  unfold against at t
  split_ifs at t with e
  · simpa using t 0
  · exact e (by simpa using t 1)

/-- If the entries are chosen after the weights, a false proof passes for certain, with `2n + 4` calls. -/
theorem known_weights (two : (2 : F) ≠ 0) (h : m + 2 ≤ 2 ^ n) (D : PMF Digest) (ν : PMF F) (O) :
    1 ≤ chance (S := one F Digest (m + 2) n) D ν O (play (lucky h against)) (FooledKnown fun w => plain h (against w)) := by
  refine le_trans (by simp [chance]) (chance_le (E := fun _ => True)
    (leaves_mono (play_leaves two _ fun _ => rfl) fun r hr hS _ => ?_))
  obtain ⟨u, d, γ, c, hv, ch, zero⟩ := hr hS
  exact ⟨u, d, γ, c, hv, ch, against_ne _, by simpa [delta, lucky, plain, against_sum] using zero⟩

theorem known_weights_design (O) : 1 ≤ chance (S := one Fp Dig 37 9) (unif Dig) feLaw O (play (lucky (by norm_num) against))
    (fun L => FooledKnown (fun w => plain (by norm_num) (against w)) L ∧ ¬ Clash L) + (22 : ℕ) ^ 2 * (2 ^ 512)⁻¹ :=
  (known_weights two_ne (m := 35) _ _ _ O).trans
    (off_clash (S := one Fp Dig 37 9) (fun x => by rw [unif_apply, card_Dig]) (play_calls _) _)

/-! ## Control: two readings that need not agree -/

/-- `FooledRead` without the clause that the first call has the same system. -/
def Loose (see : Log S F → S.View → Prog S.Other S.Reply (Fin S.k → Option (Proof S F × System F S.m S.n))) (L : Log S F) : Prop :=
  ∃ A u d γ Δ g, Enters L A ⟨.view u, (d, γ)⟩ ∧ Reads L (see A u) g ∧
    (∀ p π E, g p = some (π, E) → ∃ c, Chain L π c ∧ Δ p = delta E π c) ∧
    ∃ p π E, g p = some (π, E) ∧ ¬ E.Holds ∧ Passes γ Δ (g · = none) p

/-- One equation and no level. A call under another label holds a field value. -/
abbrev named (F Digest : Type) : Shape := ⟨Unit, Unit, F, fun _ => Unit, Digest, 1, 0, 1⟩

/-- A false equation whose check value is zero at the last coin `z`. -/
def aimLast (z : F) : System F 1 0 where
  gap _ := 1
  claim w := ⟨fun _ => 1, fun _ => z + w 0, z⟩
  weighs w := by simp [dot]
  mask := Fin.elim0

/-- Reads the system from the newest call under another label. -/
def newest : Log (named F Digest) F → Unit → Prog F (fun _ => Unit) (Fin 1 → Option (Proof (named F Digest) F × System F 1 0))
  | ⟨.other z, _⟩ :: _, _ => .ret fun _ => some (⟨(), Fin.elim0, 0⟩, aimLast z)
  | _, _ => .ret fun _ => none

/-- Names the system after the coins. -/
def after : Prog (Call (named F Digest) F) (Ans _ F) Unit := do
  let a : Digest × (Fin 1 → F) ← call (Call.first (S := named F Digest) ())
  let g : F ← call (Call.last (S := named F Digest) a.1 (0 : F))
  let _ ← call (Call.other (S := named F Digest) g)
  let _ ← call (Call.view (S := named F Digest) ())
  pure ()

/-- If the view alone names the system, a false proof passes for certain and with no clash, for all digests and coins. -/
theorem loose (D : PMF Digest) (ν : PMF F) (O) :
    1 ≤ chance (S := named F Digest) D ν O after (fun L => Loose newest L ∧ ¬ Clash L) := by
  refine le_trans (by simp [chance]) (chance_le (E := fun _ => True) fun a g o v _ _ => ⟨?_, ?_⟩)
  · refine ⟨[⟨.other g, o⟩, ⟨.last a.1 0, g⟩, ⟨.first (), a⟩], (), v.1, v.2, 0, _, ⟨List.suffix_rfl, by simp⟩, rfl,
      fun p π E e => ?_, 0, _, _, rfl, fun t => one_ne_zero (t 0), .inl rfl⟩
    cases e
    refine ⟨⟨fun _ => a.1, a.2, Fin.elim0, g⟩, ⟨.tail _ (.tail _ (.tail _ (.head _))), fun l => l.elim0,
      .tail _ (.tail _ (.head _))⟩, ?_⟩
    simp [delta, point, close, aimLast]
    exact (sub_eq_zero.2 (mul_one (M := F) g)).symm
  · rintro ⟨A, e, d, x, g, e', y, -⟩
    rcases enters_cons x with x | ⟨rfl, -⟩; rotate_left; · cases g
    rcases enters_cons x with x | ⟨rfl, -⟩; rotate_left; · cases g
    rcases enters_cons x with x | ⟨rfl, -⟩; rotate_left; · cases g
    rcases enters_cons x with x | ⟨-, rfl, -⟩
    · simpa using x.1
    · cases y

/-! ## Control: a digest that is known before its call -/

/-- One equation, one level and one digest. The first input and the view are a field value. -/
abbrev flat (F : Type) : Shape := ⟨F, F, Empty, fun _ => Unit, Unit, 1, 1, 1⟩

/-- A false equation whose claim becomes true at the coin `y`. -/
def aimed (y : F) : System F 1 1 where
  gap _ := 1
  claim w := ⟨vec ![y, y - 1], vec ![w 0, -w 0], 0⟩
  weighs w := by rw [dot_vec (by norm_num)]; simp; ring
  mask := 0

/-- Asks for the coin of the level first, and picks the first input after it. -/
def early : Prog (Call (flat F) F) (Ans _ F) Unit := do
  let a : Unit × F ← call (Call.level (S := flat F) 0 () 0)
  let _ ← call (Call.first (S := flat F) a.2)
  let _ ← call (Call.last (S := flat F) () (0 : F))
  let _ ← call (Call.view (S := flat F) a.2)
  pure ()

/-- With one digest a false proof passes for certain with four calls, however small the mass of the coins is. So the claims
need the term for clashes. -/
theorem one_digest (ν : PMF F) (O) : (early (F := F)).Calls Call.counts 4 ∧
    1 ≤ chance (S := flat F) (.pure ()) ν O early (Fooled aimed fun u _ => some ⟨u, fun _ => 0, 0⟩) := by
  refine ⟨⟨by simp [Call.counts], fun _ => ⟨by simp [Call.counts], fun _ => ⟨by simp [Call.counts], fun _ => ⟨by simp [Call.counts],
    fun _ => trivial⟩⟩⟩⟩, le_trans (by simp [chance]) (chance_le (E := fun _ => True) fun a b g v _ _ => ?_)⟩
  refine ⟨a.2, (), v.2, 0, List.mem_cons_self, fun p π e => ?_, 0, _, rfl, fun t => one_ne_zero (t 0), .inl rfl⟩
  cases e
  refine ⟨⟨fun _ => (), b.2, fun _ => a.2, g⟩, ⟨.tail _ (.tail _ (.head _)), fun l => ?_, .tail _ (.head _)⟩, ?_⟩
  · rw [Subsingleton.elim l 0]
    exact .tail _ (.tail _ (.tail _ (.head _)))
  · simp [delta, point, close, step, halve, aimed, vec]
    exact (mul_zero _).symm

end Pingo.Folding.Witness
