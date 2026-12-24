import Mathlib
/-! Lemma 7, given the petals: swapping petals keeps the side data, so their labels lie in one ball. -/
open Finset
namespace BlindSetDigests.PetalSwapBall
variable {U C ι : Type*}

/-- congruent under the cap n (only used on u, v of equal size) -/
def Congr (c : Multiset U → C) (n : ℕ) : Prop :=
  ∀ u v w, u.card = v.card → (u + w).card ≤ n → c u = c v → c (u + w) = c (v + w)

theorem card_petals (P : ι → Multiset U) (k : ℕ) (hk : ∀ i, (P i).card = k) (a : Multiset ι) :
    (a.map P).sum.card = a.card * k := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons i a ih => simp [ih, hk, add_mul, add_comm]

/-- B = catalyst, w = any bystander; a = multiset of petal indices, repeats allowed -/
theorem swap (c : Multiset U → C) (n k : ℕ) (hc : Congr c n) (B : Multiset U) (P : ι → Multiset U)
    (hk : ∀ i, (P i).card = k) (i0 : ι) (h : ∀ i, c (B + P i) = c (B + P i0)) (a : Multiset ι) :
    ∀ w : Multiset U, B.card + a.card * k + w.card ≤ n →
      c (B + (a.map P).sum + w) = c (B + a.card • P i0 + w) := by
  induction a using Multiset.induction_on with
  | empty => intro w _; simp
  | cons i a ih =>
    intro w hw
    rw [Multiset.card_cons, add_mul, one_mul] at hw
    have h1 := hc (B + P i) (B + P i0) ((a.map P).sum + w) (by simp [hk])
      (by simp only [Multiset.card_add, card_petals P k hk, hk]; omega) (h i)
    have h2 := ih (P i0 + w) (by simp only [Multiset.card_add, hk]; omega)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, succ_nsmul]
    calc c (B + (P i + (a.map P).sum) + w) = c (B + P i + ((a.map P).sum + w)) := by congr 1; abel
      _ = c (B + P i0 + ((a.map P).sum + w)) := h1
      _ = c (B + (a.map P).sum + (P i0 + w)) := by congr 1; abel
      _ = c (B + a.card • P i0 + (P i0 + w)) := h2
      _ = _ := by congr 1; abel

/-- all B + w + sum a_i P_i with sum a_i = mu lie in one fibre, that of B + w + mu P_i0,
for every index i0. -/
theorem fibre (c : Multiset U → C) (n k mu : ℕ) (hc : Congr c n) (B w : Multiset U)
    (P : ι → Multiset U) (hk : ∀ i, (P i).card = k) (h : ∀ i j, c (B + P i) = c (B + P j))
    (hcap : B.card + mu * k + w.card ≤ n) (s : Finset ι) (a : ι → ℕ) (ha : ∑ i ∈ s, a i = mu) (i0 : ι) :
    c (B + ∑ i ∈ s, a i • P i + w) = c (B + mu • P i0 + w) := by
  have e1 : (∑ i ∈ s, a i • ({i} : Multiset ι)).card = mu := by
    rw [Multiset.card_sum]; simpa using ha
  have e2 : ((∑ i ∈ s, a i • ({i} : Multiset ι)).map P).sum = ∑ i ∈ s, a i • P i := by
    clear ha e1
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [sum_cons, sum_cons, Multiset.map_add, Multiset.sum_add, ih]
      simp [Multiset.map_nsmul, Multiset.sum_nsmul]
  have := swap c n k hc B P hk i0 (fun i => h i i0) _ w (e1 ▸ hcap)
  rwa [e1, e2] at this

/-- Any (semi)norm. T = B + sum_(i in s) P_i, |s| = mu, s' accepted for T's fibre. -/
theorem ball {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (c : Multiset U → C) (n k : ℕ) (hc : Congr c n) (B : Multiset U)
    (P : ι → Multiset U) (hk : ∀ i, (P i).card = k) (h : ∀ i j, c (B + P i) = c (B + P j))
    (s : Finset ι) (hs : 0 < s.card) (hcap : B.card + s.card * k ≤ n)
    (lab : Multiset U →+ V) (s' : V) (beta : ℝ)
    (hfibre_ball : ∀ S, S.card ≤ n → c S = c (B + ∑ i ∈ s, P i) → ‖lab S - s'‖ ≤ beta) (i0 : ι) :
    ‖lab (P i0) - (s.card : ℝ)⁻¹ • (s' - lab B)‖ ≤ beta / s.card := by
  have hf := fibre c n k s.card hc B 0 P hk h (by simpa using hcap) s (fun _ => 1) (by simp) i0
  simp only [one_nsmul, add_zero] at hf
  have h1 := hfibre_ball _ (by simpa [hk] using hcap) hf.symm
  have hp : (0:ℝ) < s.card := by exact_mod_cast hs
  have e : lab (B + s.card • P i0) - s' = (s.card : ℝ) • (lab (P i0) - (s.card : ℝ)⁻¹ • (s' - lab B)) := by
    rw [map_add, map_nsmul, smul_sub, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, Nat.cast_smul_eq_nsmul]
    abel
  rw [e, norm_smul, Real.norm_of_nonneg hp.le] at h1
  rw [le_div_iff₀ hp]; linarith

#print axioms swap
#print axioms fibre
#print axioms ball
end BlindSetDigests.PetalSwapBall
