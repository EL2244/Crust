import Ml87.Glaze.Joined.Proof.Core.Hosts
-- A copy of `Glaze.Joined.Proof.Core.Steering` at the constants of ML-DSA-87.
/-! # Facts on steering -/
noncomputable section
namespace Glaze.Game.Joined.Core
open Common Common.KeyOnly Function Classical JointTest Glaze.Game.Joined.Test
open JointTest.Proof (cell_high all_on mean_again nat_div_le union_le inside_eq unif_event mean_unif_place fixed_seq fixed_each_pure good_nonempty)
open Finset hiding image
open scoped ENNReal
variable (R : Rules) (p : Public)
theorem high_injective (x : Pad 11) : Injective (R.high p x) := by
  intro j j' e
  have m (j : Fin 1024) (n : Fin 10) : ((R.move p x j (R.near p x n) : ℤ) : ZMod 16) ≠ 0 ↔ j.val.testBit n := by
    have a : (∃ n', R.near p x n' = R.near p x n ∧ j.val.testBit n') ↔ j.val.testBit n :=
      ⟨fun ⟨n', e, b⟩ => (R.near p _).injective e ▸ b, fun b => ⟨n, rfl, b⟩⟩
    rw [Rules.move, ← a]
    split_ifs with c d
    · exact iff_of_true (by decide) c
    · exact iff_of_true (by decide) c
    · exact iff_of_false (by decide) c
  refine Fin.ext (Nat.eq_of_testBit_eq fun n => ?_)
  by_cases hn : n < 10
  · have := add_left_cancel (congrFun e (R.near p x ⟨n, hn⟩))
    rw [Bool.eq_iff_iff, ← m j ⟨n, hn⟩, ← m j' ⟨n, hn⟩, this]
  · have l (j : Fin 1024) : j.val < 2 ^ n := j.2.trans_le (Nat.pow_le_pow_right (n := 2) (i := 10) two_pos (by omega))
    rw [Nat.testBit_lt_two_pow (l j), Nat.testBit_lt_two_pow (l j')]
theorem rare_figure : ((512 * 32 * (2048 * 3) ^ 10 : ℕ) : ℝ≥0∞) * (130 / 2048) ^ 1792 ≤ 1 / 2 ^ 6900 := by
  have h := nat_div_le (a := 512 * 32 * (2048 * 3) ^ 10 * 130 ^ 1792) (b := 2048 ^ 1792) (c := 2 ^ 6900) (pow_ne_zero _ (by decide))
    (pow_ne_zero _ (by decide)) (by decide +kernel)
  rw [Nat.cast_mul, Nat.cast_pow 130, Nat.cast_pow 2048, Nat.cast_pow 2, mul_div_assoc] at h
  rw [div_eq_mul_inv 130, mul_pow 130, ← ENNReal.inv_pow, ← div_eq_mul_inv]
  exact h
/-- A given `w₁` is rarely among the candidates of a uniform sum. -/
theorem high_rare (w : High) : mean (Common.unif (Pad 11)) (fun x => ind (∃ j, R.high p x j = w)) ≤ 1 / 2 ^ 6900 := by
  let S : Finset (Fin (8 * 256)) := Ici ⟨256, by norm_num⟩
  rw [mean_again S]
  refine mean_le _ fun x _ => ?_
  let E (u : (ZMod 512 × Fin 32) × (Fin 10 → Fin (8 * 256) × Fin 3)) (i : Fin (8 * 256)) (a : ZMod (2 ^ 11)) : Prop :=
    useHint false (4092 * ((if false then 2 * (a.val / 2) else a.val : ℕ) : Fq) + (2046 * R.signers +
      p.1.2.app (modq (R.offsets p (rowZero x) u.1)) i)) = w i - ∑ n, if (u.2 n).1 = i then ((u.2 n).2.val - 1 : ℤ) else 0
  refine (mean_ind_mono _ (E' := fun y => ∃ u, ∀ i ∈ S, E u i (y i)) ?_).trans ?_
  · rintro y - ⟨j, rfl⟩
    set z := S.piecewise y x with hz
    have row : rowZero z = rowZero x := funext fun t => by
      have : t.castLE (by norm_num) ∉ S := fun m => absurd (mem_Ici.1 m) (Fin.lt_def.2 t.2).not_ge
      simp only [rowZero, hz, piecewise_eq_of_notMem _ _ _ this]
    let e := R.near p z
    have m (i) : ∃ s : Fin 3, R.move p z j i = s.val - 1 := by
      unfold Rules.move; split_ifs; exacts [⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    choose s hs using m
    refine ⟨(R.index p z, fun n => (e n, s (e n))), fun i hi => eq_sub_of_add_eq ?_⟩
    refine congrArg₂ (· + ·) (Eq.trans (congrArg (useHint false) ?_) (highBits_form _ _).symm) (congrArg _ ?_)
    · rw [← piecewise_eq_of_mem S y x hi, ← hz, ← row]
      exact (add_assoc ..).symm
    · by_cases c : ∃ n, e n = i
      · obtain ⟨n, rfl⟩ := c
        simp only [e.injective.eq_iff, sum_ite_eq', mem_univ, if_true]
        exact (hs _).symm
      · exact (sum_eq_zero fun n _ => if_neg fun h => c ⟨n, h⟩).trans (if_neg fun ⟨n, h, _⟩ => c ⟨n, h⟩).symm
  · have h := union_le (Common.unif (Pad 11)) (fun u y => ∀ i ∈ S, E u i (y i)) fun u => all_on S (E u) fun i => cell_high _ _ _
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin, Nat.card_fin,
      Fin.card_Ici] at h
    exact h.trans rare_figure
theorem choice_mem {α : Type} {l : List α} {P : Prop} [Decidable P] {f : α → ℤ} {j : α} (h : (if P then l.head? else l.argmin f) = some j) : j ∈ l := by
  split_ifs at h
  · exact List.mem_of_mem_head? h
  · exact List.argmin_mem h
theorem choice_none {α : Type} {l : List α} {P : Prop} [Decidable P] {f : α → ℤ} : (if P then l.head? else l.argmin f) = none ↔ l = [] := by
  split_ifs
  · exact List.head?_eq_none_iff
  · exact List.argmin_eq_none
theorem filter_none {n : ℕ} {P : Fin n → Prop} : ((List.finRange n).filter fun j => decide (P j)) = [] ↔ ∀ j, ¬ P j := by
  simp only [List.filter_eq_nil_iff, List.mem_finRange, decide_eq_true_eq, forall_const]
theorem head_first {n : ℕ} [NeZero n] {P : Fin n → Prop} (h : P 0) : ((List.finRange n).filter fun j => decide (P j)).head? = some 0 := by
  obtain _ | n := n
  · exact absurd rfl (NeZero.ne 0)
  · rw [List.finRange_succ, List.filter_cons_of_pos (by simpa using h), List.head?_cons]
theorem pick_eq (x : Pad 11) (c : Fin 1024 → Chal) : R.pick p x c = if (x 0).val % 256 = 0 then ((List.finRange 1024).filter fun j => decide (Fit (c j))).head?
    else ((List.finRange 1024).filter fun j => decide (Fit (c j))).argmin fun j => R.cost p x j (c j) := by rw [Rules.pick]
theorem pick_fit {x : Pad 11} {c : Fin 1024 → Chal} {j : Fin 1024} (h : R.pick p x c = some j) : Fit (c j) := by
  rw [pick_eq] at h
  exact of_decide_eq_true (List.mem_filter.1 (choice_mem h)).2
theorem pick_none {x : Pad 11} {c : Fin 1024 → Chal} : R.pick p x c = none ↔ ∀ j, ¬ Fit (c j) := by
  rw [pick_eq, choice_none, filter_none]
theorem pick_first {x : Pad 11} {c : Fin 1024 → Chal} (hx : (x 0).val % 256 = 0) (hc : Fit (c 0)) : R.pick p x c = some 0 := by
  rw [pick_eq, if_pos hx, head_first (P := fun j => Fit (c j)) hc]
/-- The opened sum is uniform for every shift. -/
theorem inside_shift (shift : Pad 11) (G : Pad 11 → ℝ≥0∞) : mean inside (fun w => G (cells w + shift)) = mean (Common.unif (Pad 11)) G := by
  rw [← mean_unif_equiv (Equiv.addRight shift), ← cellsUniform 0 (good_nonempty 0), ← inside_eq, mean_map]
  rfl
/-- The eight low bits of the first cell are zero for one in 256 images. -/
theorem inside_low (shift : Pad 11) : mean inside (fun w => ind (((cells w + shift) 0).val % 256 = 0)) = 1 / 256 := by
  have c : #{a : ZMod (2 ^ 11) | a.val % 256 = 0} = 8 := by decide +kernel
  rw [inside_shift shift fun x => ind ((x 0).val % 256 = 0)]
  refine (mean_unif_place 0 fun a : ZMod (2 ^ 11) => ind (a.val % 256 = 0)).trans ?_
  rw [mean_ind, unif_event _ {a : ZMod (2 ^ 11) | a.val % 256 = 0} fun a => by simp only [mem_filter, mem_univ, true_and], c, ZMod.card,
    ← div_eq_mul_inv, ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (ENNReal.natCast_ne_top _)]
  norm_num
variable (T : Test) (ball : Dig → Out)
theorem fixed_challenges (y : Fin 1024 → Out) : fixed ball (challenges call y : OnBall _) = pure (chals ball y) := by
  rw [challenges]
  exact fixed_each_pure ball 1024 _ (chals ball y) fun _ => rfl
theorem fixed_picking {A} : fixed ball (T.picking A p) =
    (Common.unif (Pad 11)).bind fun x => (Common.unif (Fin 1024 → Out)).map fun y => (T.picked ball A p x y, y) := by
  simp only [Test.picking, fixed_bind, fixed_sample, fixed_challenges, fixed_pure, PMF.pure_bind,
    show ∀ (α : Type) (a : α), (pure a : PMF α) = PMF.pure a from fun _ _ => rfl]
  rfl
theorem picked_some {A x y} {c : Dig × Chal} (h : T.picked ball A p x y = some c) : c.2 = sampleInBall (ball c.1) ∧ Fit c.2 := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  have := pick_fit (T.rules A) p hj
  exact ⟨by simp only [chals], by simp only [this]⟩
theorem picked_none {A x y} : T.picked ball A p x y = none ↔ ∀ j, ¬ Fit (chals ball y j) :=
  Option.map_eq_none_iff.trans (pick_none _ _)
theorem fixed_each {α : Type} (n : ℕ) (u : Fin n → OnBall α) : fixed ball (each n u) = each n fun i => fixed ball (u i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [each, fixed_seq, each]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    rw [fixed_seq, ih]
    rfl
/-- The start of a block in the simulator. -/
theorem fixed_planning (A e) : fixed ball (T.planning p A e) = (each (T.size A) fun _ => fixed ball (T.picking A p)).bind fun q =>
    (T.tilted A e fun n => (q n).1.map (·.2)).map fun r => (r.1, pad {} fun n => ({ pick := (q n).1, values := (q n).2, v := r.2 n } : T.Plan)) := by
  rw [planning, fixed_seq, fixed_each]
  rfl
end Glaze.Game.Joined.Core
