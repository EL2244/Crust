import Rejected.GroupsA
open Finset Real
namespace Rejected
noncomputable section
open Classical
attribute [local irreducible] q suppIn
namespace Groups

theorem stride_zero {e : ℕ} (he : e ≤ 8) (d : Poly) (j : ℕ)
    (h : ∀ t < 2 ^ e, synth d (j + 2 ^ (8 - e) * t) = 0) (t : ℕ) : synth d (j + 2 ^ (8 - e) * t) = 0 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 2 ^ e
    · exact h t ht
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 ht)
      have hpos : 0 < 2 ^ e := Nat.pow_pos (by omega)
      rw [Nat.mul_add, gm he, show j + (256 + 2 ^ (8 - e) * u) = j + 2 ^ (8 - e) * u + 256 by omega,
        Packing.synth_add_256, ih u (by omega), neg_zero]

theorem class_zero {e : ℕ} (T : Finset (Fin 256)) (d : Poly) (hd : d ∈ suppIn T) (j : ℕ)
    (h : ∀ t, synth d (j + 2 ^ (8 - e) * t) = 0) (x : Zq) (hx : x ∈ T.image (cls e)) :
    ∑ s ∈ T.filter (fun s => cls e s = x), d s * root s ^ j = 0 := by
  refine vandermonde (T.image (cls e)) id (fun x => ∑ s ∈ T.filter (fun s => cls e s = x), d s * root s ^ j)
    (fun s _ t _ h => h) ?_ x hx
  intro t _
  rw [← h t, Window.synth_eq T d hd,
    ← sum_fiberwise_of_maps_to (s := T) (t := T.image (cls e)) (g := cls e) (fun s hs => mem_image_of_mem _ hs)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun s hs => ?_
  have hy : cls e s = y := (mem_filter.1 hs).2
  rw [id, ← hy, pow_add, pow_mul, mul_assoc]; rfl

theorem exists_ne {d : Poly} (hd : d ≠ 0) : ∃ s, d s ≠ 0 := by
  by_contra hn
  exact hd (funext fun s => by_contra fun h => hn ⟨s, h⟩)

theorem small_class {ι κ : Type} [DecidableEq κ] (T : Finset ι) (f : ι → κ) (hT : T.Nonempty) (n : ℕ) (hn : T.card ≤ n) :
    ∃ s ∈ T, (T.filter fun t => f t = f s).card ≤ n / (T.image f).card := by
  by_contra hc
  have h1 : ∀ x ∈ T.image f, n / (T.image f).card + 1 ≤ (T.filter fun t => f t = x).card := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    by_contra hlt
    exact hc ⟨s, hs, by omega⟩
  have h2 : T.card = ∑ x ∈ T.image f, (T.filter fun t => f t = x).card :=
    card_eq_sum_card_fiberwise (fun s hs => mem_coe.2 (mem_image_of_mem _ (mem_coe.1 hs)))
  have h3 := sum_le_sum h1
  rw [sum_const, smul_eq_mul, ← h2] at h3
  have hpos : 0 < (T.image f).card := card_pos.2 (hT.image f)
  have h4 := Nat.lt_mul_div_succ n hpos
  omega

end Groups
open Groups

/-- sepNorm for the coefficients j, j + g, j + 2g, ... of an element with free positions T, g = 2^(8-e). -/
theorem sepStride (e : ℕ) (he : e ≤ 8) (T : Finset (Fin 256)) (d : Poly) (j B : ℕ) (U : ℕ → ℤ)
    (hU : ∀ t < 2 ^ e, (U t : Zq) = ∑ s ∈ T, d s * root s ^ (j + 2 ^ (8 - e) * t))
    (hB : ∀ t < 2 ^ e, |U t| ≤ B) (h : (2 ^ e * B ^ 2) ^ 2 ^ e < q ^ (2 * (2 ^ e - T.card))) :
    ∀ t < 2 ^ e, U t = 0 :=
  sepC e he T (T.image (cls e)) (fun s hs => mem_image_of_mem _ hs) T.card card_image_le d j B U hU hB h

/-- Packing with the Euclidean minimum. -/
theorem packingN {a : ℝ} (ha : 0 < a) (T : Finset (Fin 256)) (h J : ℕ) (b : ℕ → ℝ)
    (hsep : (256 * (2 * h) ^ 2) ^ 256 < q ^ (2 * (256 - T.card)))
    (hJ : (q - 1) / 2 + h < (2 * h + 1) * (J + 1)) (hb0 : ∀ j, 0 ≤ b j)
    (hb : ∀ (j : ℕ) (x : Zq), 1 ≤ j → ((2 * h + 1) * j - h : ℤ) ≤ size x → w a x ≤ b j) :
    Ssum a T ≤ (1 + 2 * ∑ j ∈ Icc 1 J, b j) ^ 256 := by
  refine Packing.packing_of_sep ha T h J b (fun d U hU hB hper t => ?_) hJ hb0 hb
  have h8 : (2 : ℕ) ^ 8 = 256 := by norm_num
  have hz := sepStride 8 le_rfl T d 0 (2 * h) U
    (fun t _ => by rw [hU t, Nat.sub_self, pow_zero, Nat.one_mul, Nat.zero_add]) (fun t _ => hB t)
    (by rw [h8]; exact hsep)
  rw [h8] at hz
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 256
    · exact hz t ht
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 256 := ⟨t - 256, by omega⟩
      rw [hper, ih u (by omega), neg_zero]

end
end Rejected
