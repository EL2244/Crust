import Graupel.Adaptive.Keygen.Proof.Made.Runs
/-! # Keys from the KEM: the steps joined, the counts and the figures -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made
open Classical Finset Function Common Common.Threshold Common.Channels
open Net (Seat Base)
open Rounds (Joint Move)
open scoped ENNReal
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ}
  {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀}

omit [Fintype K₀] [Inhabited K₀] in
/-- The verdict and the marks have a law. -/
theorem worth_law (A : Adversary T J F n κ) (d : Drawn n κ N) : ∃ μ : PMF (Prop × Marks N n), ∀ φ,
    worth T J loads F c n κ A d φ = mean μ fun r => φ r.1 r.2 :=
  ⟨(unif _).bind fun _ => PMF.bind _ fun _ => PMF.map Prod.fst _, fun _ => Eq.symm <|
    (mean_bind ..).trans (mean_congr _ fun _ _ => (mean_bind ..).trans (mean_congr _ fun _ _ => mean_map ..))⟩
/-- The sum of the chances of marks, against the chances that the solvers accept. -/
theorem marks_le {ι : Type} [Fintype ι] (μ : PMF (Prop × (ι → ℕ × Prop))) {q C : ℕ} (few : mean μ (fun r => ind ¬ ∑ s, (r.2 s).1 ≤ q) = 0) :
    ∑ s, mean μ (fun r => ind (r.2 s).2) + Fintype.card ι * (q / C : ℝ≥0∞) ≤
      ∑ s, mean μ (fun r => if (r.2 s).2 then 1 else ((q - (r.2 s).1 : ℕ) : ℝ≥0∞) / C) + q / C + q / C * ∑ s, mean μ fun r => ind (r.2 s).2 := by
  have e : ∀ r ∈ μ.support, ∑ s, (r.2 s).1 ≤ q := fun r m => by_contra fun no => by
    have := ENNReal.tsum_eq_zero.1 few r
    simp only [ind_pos no, mul_one] at this
    exact m this
  rw [← mean_sum, ← mean_sum, ← mean_mul, ← mean_add_const, ← mean_add_const, ← mean_add]
  refine mean_mono _ fun r m => ?_
  have one (s : ι) : ind (r.2 s).2 + (q / C : ℝ≥0∞) ≤ (if (r.2 s).2 then 1 else ((q - (r.2 s).1 : ℕ) : ℝ≥0∞) / C) + (r.2 s).1 / C + q / C * ind (r.2 s).2 := by
    split_ifs with h
    · rw [ind_pos h, mul_one]; exact add_le_add_left le_self_add _
    · rw [ind_neg h, mul_zero, zero_add, add_zero, ← ENNReal.add_div, ← Nat.cast_add]
      exact ENNReal.div_le_div_right (Nat.cast_le.2 (by omega)) _
  have all := sum_le_sum fun s (_ : s ∈ univ) => one s
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at all
  refine all.trans (add_le_add_left (add_le_add_right ?_ _) _)
  simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
  exact mul_le_mul_left (Nat.cast_le.2 (e r m)) _
attribute [local irreducible] toKem Env.Pr in
theorem cca_eq (q s) (A : Adversary T J F n κ) : κ.kem.cca (Env.random fun e : Empty => e.elim) (toKem T J loads F n κ q s A) =
    accepts T J loads F n κ q s A true - accepts T J loads F n κ q s A false := by
  unfold Kem.cca accepts
  refine congrArg₂ (· - ·) ?_ ?_ <;> refine congrArg (Env.Pr _) (congrArg (_ >>= ·) (funext fun k => congrArg (_ >>= ·) (funext fun x =>
    congrArg (_ >>= ·) (funext fun u => congrArg (Prog.via · _) (funext ?_))))) <;> rintro (y | y) <;> rfl
attribute [local irreducible] worth forge RoundsKeyed.forge toKem Kem.cca in
theorem makes_of (unmade : Unmade) (couples : Couples) (faults : Faults) (runs : Runs) (guesses : Guesses) (tallies : Tallies) : Makes :=
  fun T N J loads E F c n K₀ _ _ κ A qH q qF qK M m' most few u => by
  beta_reduce
  choose law e using worth_law (loads := loads) (c := c) A
  let μ := (drawn n κ).bind law
  have e' (φ) : mean (drawn n κ) (fun d => worth T J loads F c n κ A d φ) = mean μ fun r => φ r.1 r.2 := by
    simp only [e]; exact (mean_bind ..).symm
  have pos : (0 : ℝ) < Fintype.card K₀ := by exact_mod_cast Fintype.card_pos
  have fin (p : Prop × Marks N n → Prop) : mean μ (fun r => ind (p r)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_ind_le_one ..)
  set X : ℝ := ∑ s, (mean μ fun r => ind (r.2 s).2).toReal with hX
  have X0 : 0 ≤ X := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have Xe : ∑ s, mean μ (fun r => ind (r.2 s).2) = .ofReal X := by
    rw [hX, ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    exact sum_congr rfl fun s _ => (ENNReal.ofReal_toReal (fin _)).symm
  have a0 (s b) : 0 ≤ accepts T J loads F n κ qK s A b := Env.pr_nonneg ..
  have η0 : (0 : ℝ) ≤ qK / Fintype.card K₀ := by positivity
  have η1 : (qK : ℝ) / Fintype.card K₀ < 1 := (div_lt_one pos).2 (by exact_mod_cast few)
  have ηe : (qK / Fintype.card K₀ : ℝ≥0∞) = .ofReal (qK / Fintype.card K₀) := by
    rw [ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have key := marks_le (C := Fintype.card K₀) μ ((e' fun _ u => ind ¬ ∑ s, (u s).1 ≤ qK).symm.trans
    ((mean_congr _ fun d _ => tallies T N J loads E F c n K₀ κ A most qK d u.halves).trans (mean_const ..)))
  have acc (s) := ((runs T N J loads E F c n K₀ κ A most qK s few.le).trans (e' _)).symm
  simp only [acc] at key
  rw [Xe, ηe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul η0, ← ENNReal.ofReal_add X0 (by positivity),
    ← ENNReal.ofReal_sum_of_nonneg fun s _ => a0 s true, ← ENNReal.ofReal_add (sum_nonneg fun s _ => a0 s true) η0,
    ← ENNReal.ofReal_add (add_nonneg (sum_nonneg fun s _ => a0 s true) η0) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (sum_nonneg fun s _ => a0 s true) η0) (by positivity))] at key
  have low := sum_le_card_nsmul univ _ _ fun s _ => guesses T N J loads E F c n K₀ κ A most qK s u.halves
  rw [card_univ, nsmul_eq_mul] at low
  have marks : X ≤ (∑ s : Slot N n, κ.kem.cca (Env.random fun e : Empty => e.elim) (toKem T J loads F n κ qK s A) + qK / Fintype.card K₀) /
      (1 - qK / Fintype.card K₀) := by
    simp only [cca_eq]
    rw [le_div_iff₀ (sub_pos.2 η1), sum_sub_distrib]
    linarith
  have f0 : 0 ≤ (N ^ 2 * n : ℝ) * κ.failure + (N ^ 2 * n : ℝ) ^ 2 * repeats κ := by unfold Capsule.failure repeats; positivity
  have r0 : 0 ≤ RoundsKeyed.forge T J (2 * n) loads F c n (Made.unmade T J F n κ A) := by unfold RoundsKeyed.forge; exact Env.pr_nonneg ..
  refine le_trans ?_ (add_le_add_right (add_le_add_right marks _) _)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add r0 (by positivity), ENNReal.ofReal_add f0 X0, ← Xe,
    unmade T N J loads E F c n K₀ κ A most, e', add_comm (ENNReal.ofReal _), ← add_assoc]
  refine (couples T N J loads E F c n K₀ κ A most).trans ((mean_mono _ fun d _ => show _ ≤ worth T J loads F c n κ A d
    (fun ok u => ind (ok ∨ ∃ s, (u s).2)) + ind ¬ Good d from ?_).trans ?_)
  · split_ifs with g
    exacts [le_self_add, le_add_left (ind_pos g).ge]
  · rw [mean_add, e']
    refine add_le_add ((mean_ind_or_le ..).trans (add_le_add_right ?_ _)) (faults N n K₀ κ)
    exact (mean_mono _ fun r _ => ind_mono fun ⟨s, h⟩ => ⟨s, mem_univ s, h⟩).trans (mean_ind_exists_le ..)

/-! ## Counts -/
theorem silent {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool} {p : Prog Q R α} (g : (x : Q) → Prog Q' R' (R x))
    (h : Keyed.Keeps (fun _ => False) (fun _ => True) p) (m : ℕ) : Law.Calls o (p.via g) m := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact h.1.elim
omit [Fintype K₀] [Inhabited K₀] in
theorem unmade_calls {A : Adversary T J F n κ} {o : Call T J F n κ → Bool} {o' : RoundsKeyed.Call T J (2 * n) F → Bool} {m : ℕ}
    (u : ∀ s, Law.Calls o (A s) m) (move : ∀ x, o' (.move x) = o (.move x))
    (reply : ∀ j i r x t a a', o' (.move (.reply j i r x t a)) = o (.move (.reply j i r x t a'))) (fall : ∀ j : Seat N, o' (.fall j.party) = o (.fall j))
    (pair : ∀ k x, o' (.pair k x) = o (.pair k x)) (own : ∀ k x, o' (.own k x) = o (.own k x)) (tag : ∀ k x, o' (.tag k x) = o (.tag k x)) (s) :
    Law.Calls o' (unmade T J F n κ A s) m := fun d _ => by
  refine (congrArg (Law.Calls o' · m) ((via_map ..).trans (congrArg _ (via_serve ..)))).mpr
    (Law.calls_map.2 (Keygen.Whole.Counting.serve_one (fun x k => ?_) (u _) _))
  have read {Q} {R : Q → Type} (k : Desk n κ N) (z) : Keyed.Keeps (R := R) (fun _ => False) (fun _ => True) (k.read z) := by
    simp only [Desk.read, Suite.lookup]
    split
    exacts [trivial, fun _ => trivial]
  cases x with
  | move x =>
    simp only [serving]
    unfold named
    split
    · cases k.holds _ _
      exacts [trivial, ⟨(congrArg Bool.toNat (reply ..)).le, fun _ => trivial⟩]
    · exact ⟨(congrArg Bool.toNat (move _)).le, fun _ => trivial⟩
  | fall j => exact ⟨(congrArg Bool.toNat (fall j)).le, fun _ => trivial⟩
  | pair a x => exact ⟨(congrArg Bool.toNat (pair ..)).le, fun _ => trivial⟩
  | own a x => exact ⟨(congrArg Bool.toNat (own ..)).le, fun _ => trivial⟩
  | tag a x => exact ⟨(congrArg Bool.toNat (tag ..)).le, fun _ => trivial⟩
  | half a l => exact silent _ (read ..) _
  | hand j i w =>
    refine silent _ ?_ _
    refine .ite (fun _ => trivial) fun _ => Keyed.Keeps.map (P := fun _ => True) ?_ fun _ _ => trivial
    generalize (List.finRange N) = l
    generalize ((default : Seat N → RoundsKeyed.Naming (2 * n)), k) = v
    induction l generalizing v with
    | nil => trivial
    | cons p l ih =>
      refine Keyed.Keeps.bind (P := fun _ => True) (.ite (fun _ => by exact trivial) fun _ => Keyed.Keeps.map (P := fun _ => True) ?_ fun _ _ => trivial)
        fun v _ => ih v
      have other : Keyed.Keeps (Q := RoundsKeyed.Call T J (2 * n) F ⊕ Empty) (R := Two (RoundsKeyed.Call.Ans T J _ F) Nothing) (fun _ => False)
          (fun _ : Key × Desk n κ N => True) (((slotOf d.2 j (w p)).elim (pure (κ.decaps (d.1 j).2 (w p))) fun s => pure (d.2 s).2) >>= fun a =>
            v.2.read (a, p, j, w p, (d.2 (j, i, p)).1)) := by
        cases slotOf d.2 j (w p) <;> exact read ..
      unfold Desk.name
      refine .ite (fun _ => other.bind fun a _ => (read ..).bind fun _ _ => trivial) fun _ => ?_
      cases v.2.numbers _
      exacts [other.bind fun _ _ => trivial, trivial]
theorem costs : Costs := fun T N J loads E F c n K₀ _ _ κ A qH q qF qK M m' _ _ u => by
  refine ⟨unmade_calls u.oracles ?_ ?_ ?_ ?_ ?_ ?_, unmade_calls u.hashes ?_ ?_ ?_ ?_ ?_ ?_, unmade_calls u.keyed ?_ ?_ ?_ ?_ ?_ ?_,
    unmade_calls u.later ?_ ?_ ?_ ?_ ?_ ?_, unmade_calls u.early ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    first | (intros; rfl) | (rintro ((_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl)

/-! ## The joined bounds and the figures -/
theorem holds_of (makes : Makes) {b : Net.Bound} (keyed : RoundsKeyed.Holds b) : Holds b :=
  fun T N J loads E F c n K₀ _ _ κ A qH q qF qK M m' most few u ε two room ε0 blind right => by
  have := keyed T N J (2 * n) loads E F c n _ qH q qF M m' most (costs T N J loads E F c n K₀ κ A qH q qF qK M m' most few u) ε two room ε0 blind right
  have := makes T N J loads E F c n K₀ κ A qH q qF qK M m' most few u
  dsimp only at *
  linarith
theorem fromStandard_of (makes : Makes) (keyed : RoundsKeyed.FromStandard) : FromStandard := fun x m =>
  ⟨fun y n => holds_of makes ((keyed x m).1 y n), fun p pre S a b => holds_of makes ((keyed x m).2 p pre S a b)⟩
theorem figures : Figures := fun q x l x0 => by
  intro η
  have η0 : 0 ≤ η := by positivity
  have η1 : η ≤ 1 / 2 ^ 128 := by
    have : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast l
    exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)
  have a : (2 : ℝ) ^ (-127 : ℝ) = 1 / 2 ^ 127 := by rw [Real.rpow_neg (by norm_num), one_div]; norm_num
  have b : (1.01 : ℝ) / 2 ^ 128 ≤ 2 ^ (-127.9 : ℝ) := by
    rw [show (-127.9 : ℝ) = 0.1 - (128 : ℕ) by norm_num, Real.rpow_sub two_pos, Real.rpow_natCast]
    refine div_le_div_of_nonneg_right (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_) (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [div_le_iff₀ (by linarith [show (1 : ℝ) / 2 ^ 128 < 1 by norm_num]), a]
  have c : (1 : ℝ) ≤ (1 + 1 / 2 ^ 127) * (1 - η) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left (sub_le_sub_left η1 1) (by norm_num))
  have d : η ≤ 2 ^ (-127.9 : ℝ) * (1 - η) := η1.trans (le_trans (by norm_num)
    (mul_le_mul b (sub_le_sub_left η1 1) (by norm_num) (by positivity)))
  nlinarith [mul_le_mul_of_nonneg_right c x0]
end Graupel.Adaptive.Keygen.Made
