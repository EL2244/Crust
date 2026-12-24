-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ShapeCount`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeProg
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G}

theorem sum_zipIdx {α : Type} {l : List α} {g : α × ℕ → ℕ} (q : α → ℕ) (h : ∀ y, g y = q y.1) :
    (l.zipIdx.map g).sum = (l.map q).sum := by
  have : l.zipIdx.map g = (l.zipIdx.map Prod.fst).map q := by
    rw [List.map_map]; exact List.map_congr_left fun y _ => h y
  rw [this, List.zipIdx_map_fst]

theorem sum_flatMap_pair {α β : Type} (l : List α) (x y : α → β) (g : β → ℕ) :
    ((l.flatMap fun a => [x a, y a]).map g).sum = (l.map fun a => g (x a) + g (y a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]; ring

theorem claims_len (F : Facts t) (hc : CoinsProf) {n : ℕ} (hn : n ∈ Icc 4 11) :
    (claimsAt t n).length = zeroed t n + if n = 11 then 242 * attemptGroups t else 0 := by
  rw [claims_length F hc hn]
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> simp [progProf, coinProf, coinCount]
theorem claims_pairs (F : Facts t) (hc : CoinsProf) {n : ℕ} (hn : n ∈ Icc 4 11) :
    productsOf (claimsAt t n) = (if n = 4 then 22 * polysPerVector t + 764 * attemptGroups t else if n = 11 then 0 else zeroed t n) := by
  obtain ⟨-, -, -, h⟩ := claims_prof F hc hn
  rw [h]
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> simp [progProf, coinProf, coinCount]

theorem leading_len (r : Broadcast G) (n : ℕ) : (leading t r n).length = ahead t n := by simp [leading]
theorem leading_pairs (r : Broadcast G) (n : ℕ) :
    ((leading t r n).map (·.pairs.length)).sum = if n = 5 then 15 * polysPerVector t else if n = 6 then polysPerVector t else 0 := by
  unfold leading ahead
  by_cases h5 : n = 5
  · subst h5; simp [signs, Function.comp_def]; ring
  by_cases h6 : n = 6
  · subst h6; simp [Function.comp_def]
  simp [h5, h6]
theorem less_len (r : Broadcast G) (n : ℕ) (x : ℕ → Affine) : (less t r n x).length = ahead t n + (claimsAt t n).length := by
  simp [less, leading_len]
theorem less_pairs (r : Broadcast G) (n : ℕ) (x : ℕ → Affine) :
    ((less t r n x).map (·.pairs.length)).sum = ((leading t r n).map (·.pairs.length)).sum + productsOf (claimsAt t n) := by
  unfold less
  rw [List.map_append, List.sum_append, List.map_map, sum_zipIdx (q := fun x : Relation Affine => x.pairs.length)]
  · rfl
  · intro y; rfl

variable (F : Facts t) (hc : CoinsProf) (γ : ℕ → Broadcast G)
include F hc
theorem shows_len (r : Broadcast G) {n : ℕ} (hn : n ∈ Icc 3 11) : (showsAt t r n).length = openedIn t n := by
  unfold showsAt
  by_cases h3 : n = 3
  · subst h3; simp [roots]
  have hn' : n ∈ Icc 4 11 := by simp at hn ⊢; omega
  rw [if_neg h3]
  by_cases h11 : n = 11
  · subst h11; simp [claims_len F hc hn']; ring
  rw [if_pos (by simp at hn; omega), less_len, claims_len F hc hn', if_neg h11]
  simp [openedIn, h11]
omit F hc in
theorem checked_len3 : (checkedAt t γ 3).length = 2 * roots t := by
  simp [checkedAt, List.length_flatMap, List.sum_replicate]; ring
theorem checked_len {n : ℕ} (hn : n ∈ Icc 4 11) : (checkedAt t γ n).length = openedIn t n := by
  have h3 : n ≠ 3 := by simp at hn; omega
  unfold checkedAt
  rw [if_neg h3]
  by_cases h11 : n = 11
  · subst h11; simp [claims_len F hc hn]; ring
  rw [if_pos (by simp at hn; omega), less_len, claims_len F hc hn, if_neg h11]
  simp [openedIn, h11]
omit F hc in
theorem spent_len : (spent t γ).length = 256 * t.attempts := by simp [spent, crossRelations]

theorem checked_pairs : ((checked t γ).map (·.pairs.length)).sum = 82 * polysPerVector t + 3457 * attemptGroups t := by
  have p3 : ((checkedAt t γ 3).map (·.pairs.length)).sum = 2 * roots t := by
    unfold checkedAt
    rw [if_pos rfl, sum_flatMap_pair]
    simp; ring
  have pn (n : ℕ) (hn : n ∈ Icc 4 10) : ((checkedAt t γ n).map (·.pairs.length)).sum =
      (if n = 5 then 15 * polysPerVector t else if n = 6 then polysPerVector t else 0) +
        (if n = 4 then 22 * polysPerVector t + 764 * attemptGroups t else zeroed t n) := by
    have hn' : n ∈ Icc 4 11 := by simp at hn ⊢; omega
    unfold checkedAt
    rw [if_neg (by simp at hn; omega), if_pos (by simp at hn; omega), less_pairs, leading_pairs, claims_pairs F hc hn',
      if_neg (show ¬ n = 11 by simp at hn; omega)]
  have p11 : ((checkedAt t γ 11).map (·.pairs.length)).sum = 0 := by
    unfold checkedAt
    simp only [show ¬ (11 : ℕ) = 3 by decide, show ¬ (11 : ℕ) < 11 by decide, if_false]
    rw [List.map_map, sum_zipIdx (q := fun x : Relation Affine => x.pairs.length)]
    · have := claims_pairs F hc (n := 11) (by simp)
      simpa [productsOf] using this
    · intro y; rfl
  unfold checked
  rw [show List.range' 3 9 = [3, 4, 5, 6, 7, 8, 9, 10, 11] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.sum_append]
  rw [p3, pn 4 (by simp), pn 5 (by simp), pn 6 (by simp), pn 7 (by simp), pn 8 (by simp), pn 9 (by simp), pn 10 (by simp), p11]
  simp [roots]; ring
omit F hc in
theorem spent_pairs : products (spent t γ) = 2816 * t.attempts := by
  unfold products spent
  rw [List.map_map, sum_zipIdx (q := fun x : List (Affine × Affine) × Affine => x.1.length)]
  · simp [crossRelations, Function.comp_def]; ring
  · intro y; rfl
end MoulinMajority.Adaptive.Packed
