import Aggregate.Outer.Proof.Fold.NearWit
import Aggregate.Outer.Proof.Opening.List

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

theorem lam_honest {K : Type} [Field K] {cm : ℕ → K} {mu : ℕ} {l : Lv} {W₀ : ℕ → K}
    {f : ℕ → ℕ → K} (hk : l.k ≤ mu) (hk2 : l.k ≤ 2 ^ (mu - l.k))
    (hdeg : 2 ^ (mu - l.k) - 1 + l.k < l.A - 1) (hdepth : mu - l.k + l.rate ≤ 27)
    (hA : l.A + l.k ≤ 2 ^ (mu - l.k + l.rate)) (hcm : Set.InjOn cm (Set.Iio (2 ^ 27)))
    (hH : Honest cm mu l W₀ f) : Candidates cm mu l f = {W₀} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨opening_list K cm mu l W₀ f hA hH, ?_⟩
  rintro W ⟨hz, o, hS⟩
  obtain ⟨hz₀, hf⟩ := hH
  have hmu : 2 ^ mu = 2 ^ l.k * 2 ^ (mu - l.k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  generalize mu - l.k = n at *
  let Sf : Finset (Fin (2 ^ (n + l.rate))) := Finset.univ.filter fun x => ∀ t < 2 ^ l.k,
    enc n (fun j => W (t * 2 ^ n + j)) (cm x) + above n l.k (o t) (cm x) = f x t
  have hSf : l.A - 1 ≤ Sf.card := by
    refine hS.trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [Sf]
  have hNle : 2 ^ (n + l.rate) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) hdepth
  have hSinj : Set.InjOn (fun x : Fin (2 ^ (n + l.rate)) => cm x) (Sf : Set _) := by
    intro x _ y _ hxy
    exact Fin.ext (hcm (show (x : ℕ) < 2 ^ 27 from lt_of_lt_of_le x.2 hNle)
      (show (y : ℕ) < 2 ^ 27 from lt_of_lt_of_le y.2 hNle) hxy)
  have hcol : ∀ t < 2 ^ l.k, ∀ j < 2 ^ n, W (t * 2 ^ n + j) = W₀ (t * 2 ^ n + j) := by
    intro t ht j hj
    have hPQ : encP n (fun j => W (t * 2 ^ n + j)) + overP n l.k (o t) =
        encP n (fun j => W₀ (t * 2 ^ n + j)) + overP n l.k fun _ => 0 := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _
        (Sf.image fun x : Fin (2 ^ (n + l.rate)) => cm x)
      · intro z hz'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz'
        rw [eval_add, eval_encP, eval_overP, (Finset.mem_filter.mp hx).2 t ht, eval_add, eval_encP,
          eval_overP, hf x x.2 t ht]
        simp [above]
      · rw [Finset.card_image_of_injOn hSinj]
        exact lt_of_le_of_lt (max_le (natDegree_encP_add_overP hk2 _ _)
          (natDegree_encP_add_overP hk2 _ _)) (lt_of_lt_of_le hdeg hSf)
    have hc := coord_encP_add_overP (E := K) hk2 hj (fun j => W (t * 2 ^ n + j)) (o t)
    rw [hPQ, coord_encP_add_overP hk2 hj] at hc
    exact hc.symm
  funext y
  by_cases hy : y < 2 ^ mu
  · have hp : 0 < 2 ^ n := by positivity
    have h := hcol (y / 2 ^ n) ((Nat.div_lt_iff_lt_mul hp).2 (hmu ▸ hy)) (y % 2 ^ n)
      (Nat.mod_lt _ hp)
    rwa [Nat.div_add_mod'] at h
  · rw [hz y (not_lt.mp hy), hz₀ y (not_lt.mp hy)]

namespace OpWit

abbrev E : Type := NearWit.K

section Instance

variable {K : Type} [Field K] [Algebra K E]

omit [Algebra K E] in
theorem enc_zero (n : ℕ) {a : ℕ → K} (ha : ∀ j, a j = 0) (z : K) : enc n a z = 0 :=
  Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (ha j) _

end Instance

end OpWit

end Aggregate.Iop
