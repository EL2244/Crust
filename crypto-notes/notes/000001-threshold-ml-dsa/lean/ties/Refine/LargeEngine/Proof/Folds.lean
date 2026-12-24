import Refine.LargeEngine.Proof.Folds.Steps
import Refine.LargeEngine.Proof.Layout
/-! # A level keeps the inner product -/
noncomputable section
namespace Refine.LargeEngine
namespace Folding
open Finset Proof
open large_engine.base (Ring)
open large_engine.program
variable {ρ : Ring} (P : Plan) (pts : List Vector) (me : ℕ) (S : Sided ρ) {L : Lay} (hL : layout P.steps.val ρ = L) {l : ℕ} {w : List (Chk ρ)}

section
include hL
theorem stay_cases : L.stay = 1 ∨ L.stay = 2 := by
  subst hL; unfold layout; dsimp only; split <;> simp
theorem fill_far : (L.blocks.take L.stay).prod * L.each = L.blocks[0]! * farIn L := by
  subst hL; unfold layout farIn; dsimp only; split <;> simp [mul_assoc]
theorem groups_first (m m' : ℕ) : S.crossGroups P 0 m m' = ∑ r ∈ range (farIn L), term S (m * farIn L + r) (m' * farIn L + r) := by
  simp [Sided.crossGroups, runIn, term, hL]
theorem groups_later (hl : l ≠ 0) (m m' : ℕ) : S.crossGroups P l m m' = ∑ e' ∈ range L.blocks[0]!, S.first.getD e' 0 • ∑ r ∈ range L.each,
    ∑ e ∈ range L.blocks[0]!, term S (e * farIn L + (m * L.each + r)) (e' * farIn L + (m' * L.each + r)) := by
  simp only [Sided.crossGroups, runIn, term, hL, if_neg hl, add_assoc]
theorem total_first : S.total P pts me 0 = pairs ρ (reader P me S) ((if 0 < L.stay then ∑ j ∈ range S.rows.groups.length, term S j j else 0) +
    ∑ k ∈ range L.stars, (S.star P pts k).1 • tensor ρ ((S.star P pts k).2.1.times ρ (elem ρ (S.star P pts k).2.2))) + whole P me S := by
  simp only [Sided.total, hL, if_true, sum_range_one, one_smul, zero_mul, zero_add]
  rfl
theorem total_later (hl : l ≠ 0) : S.total P pts me l = pairs ρ (reader P me S) (if l < L.stay then ∑ e' ∈ range L.blocks[0]!,
    S.first.getD e' 0 • ∑ e ∈ range L.blocks[0]!, ∑ j ∈ range (farIn L), term S (e * farIn L + j) (e' * farIn L + j) else 0) + whole P me S := by
  simp only [Sided.total, hL, if_neg hl, add_zero]
  rfl
theorem cross_eq (m m' : ℕ) : S.cross P pts me l m m' = pairs ρ (reader P me S) (if l < L.stay then S.crossGroups P l m m' else 0) +
    pairs ρ (reader P me S) (if l = 0 then S.crossStars P pts m m' else 0) +
    crossing S.s.length (upTo S.s.length L.blocks[l]!) m m' fun x y => pairing ρ (S.left P me x) (S.y.getD y 0) := by
  rw [← map_add, ← hL]
  rfl

/-- The cross terms of a block with itself add up to the product before the level. -/
theorem before_level (hb : 0 < L.blocks[l]!) (fill : l = 0 → S.rows.groups.length ≤ L.blocks[0]! * farIn L) :
    ∑ m ∈ range L.blocks[l]!, S.cross P pts me l m m = S.total P pts me l := by
  simp only [cross_eq P pts me S hL, sum_add_distrib, ← map_sum, diagonal (cover _ hb)]
  by_cases hl : l = 0
  · subst hl
    rw [total_first P pts me S hL, map_add]
    simp only [if_true, groups_first P S hL, Sided.crossStars, hL, diagonal (cover _ hb), sum_ite_irrel, sum_const_zero]
    rw [← sum_blocks _ _ fun k => term S k k, ← sum_subset (f := fun k => term S k k) (range_subset_range.2 (fill rfl))
      fun k _ hk => if_neg fun e => hk (mem_range.2 e.1)]
    rfl
  · rw [total_later P pts me S hL hl]
    simp only [if_neg hl, groups_later P S hL hl, sum_ite_irrel, sum_const_zero, map_zero, add_zero]
    refine congrArg₂ _ (congrArg _ (if_ctx_congr Iff.rfl (fun lt => ?_) fun _ => rfl)) rfl
    obtain ⟨rfl, two⟩ : l = 1 ∧ L.stay = 2 := by have := stay_cases P hL; omega
    rw [sum_comm]
    refine sum_congr rfl fun e' _ => ?_
    rw [← smul_sum, ← sum_blocks _ _ fun j => ∑ e ∈ range L.blocks[0]!, term S (e * farIn L + j) (e' * farIn L + j), sum_comm, farIn, if_pos two]
end

/-- The state after a level with the weights w. -/
def stepped (l : ℕ) (w : List (Chk ρ)) : Sided ρ :=
  let L := layout P.steps.val ρ
  let S := S.fold w
  let S := if l = 0 then S.spreadStars P pts w else S
  let S := if l < L.stay then S.weigh P l w else S
  if l + 1 = L.stay then S.spreadGroups P (if l = 1 then S.first.flatMap fun a => w.map (a * ·) else w) else S

theorem products_at (u : List (Chk ρ)) {e m : ℕ} (he : e < u.length) (hm : m < w.length) :
    (u.flatMap fun a => w.map (a * ·)).getD (e * w.length + m) 0 = u.getD e 0 * w.getD m 0 := by
  rw [← rows_at u 0 he hm (fun a i => a * w.getD i 0) 0]
  congr 2
  funext a
  exact List.ext_getElem (by simp) fun i h _ => by simp [List.getElem?_eq_getElem (show i < w.length by simpa using h)]

include hL
/-- The cross terms under the weights of the blocks give the product after the level. -/
theorem after_level (h : ρ ≠ .Huge) (e : Even S) (hw : w.length = L.blocks[l]!) (hb : 0 < w.length)
    (hg : ∀ x ∈ S.rows.groups, x.1.count = L.width) (hd : L.width ≤ degreeOf ρ) (hf : l ≠ 0 → S.first.length = L.blocks[0]!) :
    (stepped P pts S l w).total P pts me (l + 1) =
      ∑ m ∈ range w.length, ∑ m' ∈ range w.length, w.getD m 0 * w.getD m' 0 * S.cross P pts me l m m' := by
  have pull : ∀ f : ℕ → ℕ → Ten ρ, ∑ m ∈ range w.length, ∑ m' ∈ range w.length, w.getD m 0 * w.getD m' 0 * pairs ρ (reader P me S) (f m m') =
      pairs ρ (reader P me S) (∑ m ∈ range w.length, ∑ m' ∈ range w.length, (w.getD m 0 * w.getD m' 0) • f m m') := fun f => by
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [cross_eq P pts me S hL, mul_add, sum_add_distrib, pull, ← hw, ← whole_fold P me e hb]
  rw [total_later P pts me _ hL l.succ_ne_zero]
  have e1 := e.fold hb
  have two := stay_cases P hL
  subst hL
  by_cases hl : l = 0
  · subst hl
    have e2 := e1.spreadStars P pts (w := w)
    have s := whole_stars P pts me h e1 hw
    rcases two with one | two
    · have far : farIn (layout P.steps.val ρ) = (layout P.steps.val ρ).each := by simp [farIn, one]
      rw [show stepped P pts S 0 w = (((S.fold w).spreadStars P pts w).weigh P 0 w).spreadGroups P w by simp [stepped, one],
        whole_groups P me h (S := ((S.fold w).spreadStars P pts w).weigh P 0 w) e2 (counts_weigh P 0 hg) hd, if_neg (by omega), map_zero, zero_add]
      simp only [one, zero_lt_one, if_true, groups_first P S rfl, term_weigh, runIn, far]
      refine (congrArg₂ _ s (congrArg (pairs ρ (reader P me S)) (sum_congr rfl fun m hm => sum_congr rfl fun m' _ => ?_))).trans
        (by rw [add_comm, add_comm (whole _ _ _), ← add_assoc]; rfl)
      rw [mul_comm (w.getD m 0), mul_smul, smul_sum (r := w.getD m 0)]
      exact congrArg _ (sum_congr rfl fun r hr => by rw [block_div _ (mem_range.1 hr), Nat.mod_eq_of_lt (mem_range.1 hm)]; rfl)
    · rw [show stepped P pts S 0 w = ((S.fold w).spreadStars P pts w).weigh P 0 w by simp [stepped, two], if_pos (by omega)]
      simp only [two, zero_lt_two, if_true, groups_first P S rfl, term_weigh, runIn, ← hw]
      refine (congrArg₂ _ (congrArg (pairs ρ (reader P me S)) ?_) s).trans (by rw [add_comm (whole _ _ _), ← add_assoc]; rfl)
      rw [sum_comm]
      refine sum_congr rfl fun m' _ => ?_
      rw [smul_sum]
      refine sum_congr rfl fun m hm => ?_
      rw [mul_comm (w.getD m 0), mul_smul, smul_sum (r := w.getD m 0)]
      exact congrArg _ (sum_congr rfl fun r hr => by rw [block_div _ (mem_range.1 hr), Nat.mod_eq_of_lt (mem_range.1 hm)]; rfl)
  · rw [if_neg (by omega), map_zero, zero_add]
    by_cases lt : l < (layout P.steps.val ρ).stay
    · obtain ⟨rfl, two⟩ : l = 1 ∧ (layout P.steps.val ρ).stay = 2 := by omega
      have far : farIn (layout P.steps.val ρ) = w.length * (layout P.steps.val ρ).each := by simp [farIn, two, hw]
      rw [show stepped P pts S 1 w = ((S.fold w).weigh P 1 w).spreadGroups P (S.first.flatMap fun a => w.map (a * ·)) by
          simp [stepped, two, Sided.weigh, Sided.fold],
        whole_groups P me h (S := (S.fold w).weigh P 1 w) e1 (counts_weigh P 1 hg) hd]
      simp only [if_pos lt, if_neg hl, groups_later P S rfl hl, term_weigh, runIn, far, ← hf hl, smul_zero, sum_const_zero, map_zero, add_zero]
      rw [add_comm, show (S.first.flatMap fun a => w.map (a * ·)).length = S.first.length * w.length by simp [List.length_flatMap]]
      refine congrArg₂ _ (congrArg (pairs ρ (reader P me S)) ?_) rfl
      simp only [sum_blocks, smul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun m hm => ?_
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun e' he' => ?_
      rw [sum_comm]
      refine sum_congr rfl fun m' hm' => ?_
      rw [sum_comm]
      refine sum_congr rfl fun r hr => sum_congr rfl fun e _ => ?_
      rw [products_at _ (mem_range.1 he') (mem_range.1 hm'), block_div _ (mem_range.1 hr), block_mod _ (mem_range.1 hm), smul_smul, smul_smul,
        add_mul, add_mul, mul_assoc e, mul_assoc e', add_assoc, add_assoc]
      exact congrArg₂ _ (by ring) rfl
    · rw [show stepped P pts S l w = S.fold w by simp [stepped, hl, lt, show l + 1 ≠ (layout P.steps.val ρ).stay by omega]]
      simp [hl, lt]
end Folding
open Folding

theorem folds_holds : Folds := by
  intro W P pts me ρ S l hP h z hl b
  obtain ⟨-, -, h1, -, -, -, h2, h3, -⟩ := Build.layouts_holds W P ρ hP.toShaped hP.mass
  have hb : 0 < b := by
    have := h1 b (by rw [show b = _ from getElem!_pos _ l hl]; exact List.getElem_mem _)
    omega
  refine ⟨?_, fun sums g y x hy hx => ?_⟩
  · rw [← before_level P pts me S rfl hb fun e => ?_]
    · exact Finset.sum_congr rfl fun m hm => if_pos (Finset.mem_range.1 hm)
    · have := stay_cases P (ρ := ρ) rfl
      rw [z.groups.1, if_pos (by omega), ← fill_far P rfl]
      exact h3
  · have hw : (basisAt ρ b x.1).length = b := by simp [basisAt]
    have := after_level P pts me { S with claim := S.moved P me b sums (basisAt ρ (2 * b - 1) x.1) } rfl h ⟨z.entries.1, z.extra.2⟩ hw (by omega)
      (fun x hx => (z.groups.2 x hx).1) h2 z.first
    rw [Sided.takeLevel, hx, Option.map_some, Option.some.injEq] at hy
    rw [hw] at this
    rw [← hy]
    exact this

end Refine.LargeEngine
