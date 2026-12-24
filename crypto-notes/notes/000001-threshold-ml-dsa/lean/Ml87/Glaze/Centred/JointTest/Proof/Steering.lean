import Ml87.Glaze.Centred.JointTest.Proof.Hosts
import Ml87.Glaze.Centred.JointTest.Proof.SteerRare
import Ml87.Glaze.Centred.JointTest.Proof.SteerFit
import Ml87.Glaze.JointTest.Nonce.Main
-- A copy of `Glaze.Centred.JointTest.Proof.Steering` at the constants of ML-DSA-87.
/-! # Facts on steering -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Test Units
open Finset hiding image
open scoped ENNReal
variable (R : Rules) (p : Public)
theorem high_injective (x : Pad 11) : Injective (R.high p x) := by
  intro j j' e
  have m (j : Fin 64) (n : Fin 6) : ((R.move p x j (R.near p (trim R.ten x) n) : ℤ) : ZMod 16) ≠ 0 ↔ j.val.testBit n := by
    have a : (∃ n', R.near p (trim R.ten x) n' = R.near p (trim R.ten x) n ∧ j.val.testBit n') ↔ j.val.testBit n :=
      ⟨fun ⟨n', e, b⟩ => (R.near p _).injective e ▸ b, fun b => ⟨n, rfl, b⟩⟩
    rw [Rules.move, ← a]
    split_ifs with c d
    · exact iff_of_true (by decide) c
    · exact iff_of_true (by decide) c
    · exact iff_of_false (by decide) c
  refine Fin.ext (Nat.eq_of_testBit_eq fun n => ?_)
  by_cases hn : n < 6
  · have := add_left_cancel (congrFun e (R.near p (trim R.ten x) ⟨n, hn⟩))
    rw [Bool.eq_iff_iff, ← m j ⟨n, hn⟩, ← m j' ⟨n, hn⟩, this]
  · have l (j : Fin 64) : j.val < 2 ^ n := j.2.trans_le (Nat.pow_le_pow_right (n := 2) (i := 6) two_pos (by omega))
    rw [Nat.testBit_lt_two_pow (l j), Nat.testBit_lt_two_pow (l j')]
/-- A given `w₁` is rarely among the candidates of a uniform sum. -/
theorem high_rare (w : High) : mean (Common.unif (Pad 11)) (fun x => ind (∃ j, R.high p x j = w)) ≤ 1 / 2 ^ 7000 :=
  high_rare' R p w
theorem pick_fit {x : Pad 11} {c : Fin 64 → Chal} {j : Fin 64} (h : R.pick p x c = some j) : Fit (c j) := by
  have : j ∈ (List.finRange 64).filter fun j => decide (Fit (c j)) := by
    simp only [Rules.pick] at h
    generalize (if R.ten then (x 0).val / 2 else (x 0).val) = a at h
    split_ifs at h
    · exact List.mem_of_mem_head? h
    · exact List.argmin_mem h
  exact of_decide_eq_true (List.mem_filter.1 this).2
theorem pick_none {x : Pad 11} {c : Fin 64 → Chal} : R.pick p x c = none ↔ ∀ j, ¬ Fit (c j) := by
  have : ((List.finRange 64).filter fun j => decide (Fit (c j))) = [] ↔ ∀ j, ¬ Fit (c j) := by
    simp only [List.filter_eq_nil_iff, List.mem_finRange, decide_eq_true_eq, forall_const]
  simp only [Rules.pick]
  generalize (if R.ten then (x 0).val / 2 else (x 0).val) = a
  split_ifs
  · rw [List.head?_eq_none_iff, this]
  · rw [List.argmin_eq_none, this]
theorem pick_first {x : Pad 11} {c : Fin 64 → Chal} (hx : firstCell R.ten x % 16 = 0) (hc : Fit (c 0)) : R.pick p x c = some 0 := by
  simp only [Rules.pick]
  rw [firstCell] at hx
  rw [if_pos hx, List.finRange_succ, List.filter_cons_of_pos (by simpa using hc), List.head?_cons]
/-- The test in integers is the test on the roots. -/
theorem fit_admissible {c : Chal} (h : Fit c) : Glaze.Admissible 60 54.9 fun i => (c i : ℝ) :=
  fit_admissible' h
theorem unif_event {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) (G : Finset α) (hG : ∀ w, w ∈ G ↔ P w) :
    (Common.unif α).toOuterMeasure {x | P x} = #G * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [show {x | P x} = (G : Set α) from Set.ext fun w => (hG w).symm, PMF.toOuterMeasure_apply_finset]
  simp only [unif_apply, sum_const, nsmul_eq_mul]
theorem given_unif {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) (G : Finset α) (hG : ∀ w, w ∈ G ↔ P w) (some : G.Nonempty) :
    given (Common.unif α) P = PMF.uniformOfFinset G some := by
  have c := unif_event P G hG
  have n0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have g0 : (#G : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 some.card_pos.ne'
  ext w
  rw [given_apply (by rw [c]; exact mul_ne_zero g0 (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))), c,
    PMF.uniformOfFinset_apply, unif_apply]
  by_cases h : P w
  · rw [if_pos h, if_pos ((hG w).2 h), ENNReal.mul_inv (.inl g0) (.inl (ENNReal.natCast_ne_top _)), inv_inv, mul_left_comm,
      ENNReal.inv_mul_cancel n0 (ENNReal.natCast_ne_top _), mul_one]
  · rw [if_neg h, if_neg (mt (hG w).1 h), zero_mul]
theorem inside_eq (A : Mat) (some : (images A).good.Nonempty) : inside = PMF.uniformOfFinset _ some := by
  unfold inside
  exact @given_unif _ (_) (_) Inside _ (mem_good A) some
theorem card_avoid {α : Type} [Finite α] (a : α) (n : ℕ) (G : Finset (Fin n → α)) (hG : ∀ w, w ∈ G ↔ ∀ i, w i ≠ a) :
    #G = (Nat.card α - 1) ^ n := by
  haveI := Fintype.ofFinite α
  rw [show G = Fintype.piFinset fun _ => univ.erase a from Finset.ext fun w => by
      simp only [hG, Fintype.mem_piFinset, mem_erase, mem_univ, and_true], Fintype.card_piFinset, prod_const,
    card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_fin, Nat.card_eq_fintype_card]
theorem inside_apply (w : Common.Vec 8 Fq) : inside w = if Inside w then ((q - 1 : ℕ) ^ 2048 : ℝ≥0∞)⁻¹ else 0 := by
  have c : #(images 0).good = (q - 1) ^ 2048 :=
    (card_avoid _ _ _ (mem_good 0)).trans (congrArg₂ Nat.pow (by rw [Nat.card_zmod]) (by norm_num))
  have e : w ∈ (images 0).good ↔ Inside w := by rw [mem_good, Inside]
  rw [inside_eq 0 (good_nonempty 0), PMF.uniformOfFinset_apply, c, Nat.cast_pow]
  generalize (images 0).good = G at e
  simp only [e]
/-- The opened sum is uniform for every shift, in the width of its cells. -/
theorem inside_cells (ten : Bool) (shift : Pad 11) {G : Pad 11 → ℝ≥0∞} (hG : ∀ x y, trim ten x = trim ten y → G x = G y) :
    mean inside (fun w => G (cellsAt ten w + shift)) = mean (Common.unif (Pad 11)) G := by
  rw [← mean_unif_equiv (Equiv.addRight (trim ten shift)), ← cellsUniform 0 (good_nonempty 0), ← inside_eq, mean_map]
  exact congrArg _ (funext fun w => hG _ _ (by rw [trim_cellsAt_add, cellsAt_eq]; exact (trim_add_trim ..).symm))
theorem mean_unif_place {n : ℕ} {α : Type} [Fintype α] [Nonempty α] (i : Fin n) (g : α → ℝ≥0∞) :
    mean (Common.unif (Fin n → α)) (fun x => g (x i)) = mean (Common.unif α) g := by
  rw [unif_pi, mean_each_update _ i]
  simp only [update_self, mean_const]
/-- The four low bits of the first cell are zero for one in sixteen images. -/
theorem inside_low (ten : Bool) (shift : Pad 11) : mean inside (fun w => ind (firstCell ten (cellsAt ten w + shift) % 16 = 0)) = 1 / 16 := by
  have c : #{a : ZMod (2 ^ 11) | (if ten then a.val / 2 else a.val) % 16 = 0} = 128 := by revert ten; decide +kernel
  rw [inside_cells ten shift (G := fun x => ind (firstCell ten x % 16 = 0)) fun x y e => by rw [← firstCell_trim, e, firstCell_trim]]
  refine (mean_unif_place 0 fun a : ZMod (2 ^ 11) => ind ((if ten then a.val / 2 else a.val) % 16 = 0)).trans ?_
  rw [mean_ind, unif_event _ {a : ZMod (2 ^ 11) | (if ten then a.val / 2 else a.val) % 16 = 0} fun a => by simp only [mem_filter, mem_univ, true_and], c, ZMod.card,
    ← div_eq_mul_inv, ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (ENNReal.natCast_ne_top _)]
  norm_num
variable (T : Test) (ball : Dig → Out)
theorem fixed_seq {α β : Type} (u : OnBall α) (f : α → OnBall β) :
    fixed ball (u >>= f) = (fixed ball u).bind fun a => fixed ball (f a) := by
  induction u with
  | ret a => exact (PMF.pure_bind a fun a => fixed ball (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_each_pure {α : Type} (n : ℕ) (u : Fin n → OnBall α) (v : Fin n → α) (h : ∀ i, fixed ball (u i) = pure (v i)) :
    fixed ball (each n u) = pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each, fixed_seq, h 0]
    refine (PMF.pure_bind ..).trans ?_
    rw [fixed_seq, ih _ (fun i => v i.succ) fun i => h _]
    exact (PMF.pure_bind ..).trans (congrArg PMF.pure (Fin.cons_self_tail v))
theorem fixed_challenges (y : Fin 64 → Out) : fixed ball (challenges call y : OnBall _) = pure (chals ball y) :=
  fixed_each_pure ball 64 _ _ fun _ => rfl
theorem fixed_picking {A} : fixed ball (T.picking A p) =
    (Common.unif (Pad 11)).bind fun x => (Common.unif (Fin 64 → Out)).map fun y => (T.picked ball A p x y, y) := by
  refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun y => ?_))
  refine (fixed_seq ball (challenges call y) _).trans ?_
  rw [fixed_challenges]
  exact PMF.pure_bind ..
theorem picked_some {A x y} {c : Dig × Chal} (h : T.picked ball A p x y = some c) : c.2 = sampleInBall (ball c.1) ∧ Fit c.2 := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  have := pick_fit (T.rules A) p hj
  exact ⟨by simp only [chals], by simp only [this]⟩
theorem picked_none {A x y} : T.picked ball A p x y = none ↔ ∀ j, ¬ Fit (chals ball y j) :=
  Option.map_eq_none_iff.trans (pick_none _ _)
end JointTest.Proof
