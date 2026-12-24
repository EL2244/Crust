import LowerBounds.Copies.Rings.Main
import LargeTables.Proof.Rings.Four
/-! # Witnesses: silence limits packing on the rings of the engine for large groups

The rings are `GR(2^(n + 1), 8)` on the polynomial of AES: the field of 256 elements at `n = 0`, and the rings for `ℤ/2^17` and
`ℤ/2^64` at `n = 16` and `63`. Slots and holders stand at the elements with the binary digits of `0, 1, 2, …`, slots first. -/
noncomputable section
namespace LowerBounds.Copies.Rings.Witness
open Classical Finset Polynomial LargeTables.Proof.Lanes
variable {n : ℕ}

/-- The element with the binary digits of `i`. -/
def pt (n i : ℕ) : GR n := el n (digits i)
/-- The elements with the digits of the numbers from `a` up to `b - 1`. -/
def span (n a b : ℕ) : Finset (GR n) := (Ico a b).image (pt n)
/-- The values that hold four lanes. -/
def laned (n : ℕ) : AddSubgroup (GR n) := (inn n).toAddMonoidHom.range

local instance : Nontrivial (GR n) :=
  haveI : Nontrivial (GR 0) := ⟨isField.exists_pair_ne⟩
  (red (Nat.zero_le n)).domain_nontrivial

theorem pt_inj {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : pt n a = pt n b) : a = b := by
  by_contra ne
  exact (isUnit_digits (n := n) ha hb ne).ne_zero (sub_eq_zero.2 h)

theorem card_span {a b : ℕ} (hb : b ≤ 256) : #(span n a b) = b - a := by
  rw [span, card_image_of_injOn fun x hx y hy h => pt_inj (by simp at hx; omega) (by simp at hy; omega) h, Nat.card_Ico]

theorem apart {k a b : ℕ} (hk : k ≤ a) (ha : a ≤ 256) (hb : b ≤ 256) : Apart (span n a b) (span n 0 k) := by
  have digit : ∀ x ∈ (span n a b ∪ span n 0 k : Set (GR n)), ∃ i < 256, pt n i = x := by
    rintro x (hx | hx) <;> obtain ⟨i, hi, rfl⟩ := mem_image.1 hx <;> exact ⟨i, by simp at hi; omega, rfl⟩
  refine ⟨disjoint_left.2 fun z hz hz' => ?_, fun x hx y hy ne => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    obtain ⟨y, hy, e⟩ := mem_image.1 hz'
    rw [mem_Ico] at hx hy
    have := pt_inj (by omega) (by omega) e
    omega
  · obtain ⟨i, hi, rfl⟩ := digit x hx
    obtain ⟨j, hj, rfl⟩ := digit y hy
    exact isUnit_digits hi hj fun e => ne (e ▸ rfl)

theorem serves_span {k a m f : ℕ} (h0 : 0 < k) (hk : k ≤ a) (hm : a + m ≤ 256) (hf : f ≤ m) :
    Serves ⊤ (.id (GR n)) (span n a (a + m)) (span n 0 k) f ↔ 2 * k + 2 * f ≤ m + 1 := by
  have h1 : #(span n a (a + m)) = m := by rw [card_span hm]; omega
  have h2 : #(span n 0 k) = k := card_span (by omega)
  simpa [h2] using (whole _ (span n a (a + m)) (span n 0 k) m 0 f (apart hk (by omega) hm) (card_pos.1 (by omega)) h1 (by omega)).1

/-- **Witness, whole values.** On each of these rings, with secrecy against 8, 25 live holders serve five slots and not six, and
17 serve one slot and not two. With secrecy against 33, 67 live holders serve one slot and not two. -/
theorem whole_at (n : ℕ) :
    (Serves ⊤ (.id (GR n)) (span n 6 31) (span n 0 5) 8 ∧ ¬ Serves ⊤ (.id (GR n)) (span n 6 31) (span n 0 6) 8) ∧
    (Serves ⊤ (.id (GR n)) (span n 2 19) (span n 0 1) 8 ∧ ¬ Serves ⊤ (.id (GR n)) (span n 2 19) (span n 0 2) 8) ∧
    Serves ⊤ (.id (GR n)) (span n 2 69) (span n 0 1) 33 ∧ ¬ Serves ⊤ (.id (GR n)) (span n 2 69) (span n 0 2) 33 := by
  refine ⟨⟨(serves_span (m := 25) ?_ ?_ ?_ ?_).2 ?_, mt (serves_span (m := 25) ?_ ?_ ?_ ?_).1 ?_⟩,
    ⟨(serves_span (m := 17) ?_ ?_ ?_ ?_).2 ?_, mt (serves_span (m := 17) ?_ ?_ ?_ ?_).1 ?_⟩,
    (serves_span (m := 67) ?_ ?_ ?_ ?_).2 ?_, mt (serves_span (m := 67) ?_ ?_ ?_ ?_).1 ?_⟩ <;> norm_num

theorem minus (a b c : ℕ) (h : ∀ k, (digits a k - digits b k - digits c k) % 2 = 0 := by decide +kernel) :
    pt 0 a - pt 0 b = pt 0 c := by
  rw [pt, pt, pt, ← el_sub]
  exact el_congr fun k => by simpa using Int.dvd_of_emod_eq_zero (h k)

theorem times (a b c : ℕ) (h : ∀ k, (mulv (digits a) (digits b) k - digits c k) % 2 = 0 := by decide +kernel) :
    pt 0 a * pt 0 b = pt 0 c := by
  rw [pt, pt, pt, ← el_mulv]
  exact el_congr fun k => by simpa using Int.dvd_of_emod_eq_zero (h k)

/-- Nine of the 17 live holders. -/
def nine : Finset ℕ := {2, 3, 4, 5, 6, 7, 8, 14, 17}

/-- The polynomial that vanishes on these nine points has one value modulo 2 at both slots. -/
theorem nine_even : ((2 : ℕ) : GR n) ∣ ∏ i ∈ nine, (pt n 1 - pt n i) - ∏ i ∈ nine, (pt n 0 - pt n i) := by
  have r : ∀ i, red (Nat.zero_le n) (pt n i) = pt 0 i := fun _ => red_el _ _
  refine red_ker _ ?_
  simp only [map_sub, map_prod, r]
  rw [sub_eq_zero, nine]
  iterate 8 rw [prod_insert (by decide), prod_insert (f := fun i => pt 0 0 - pt 0 i) (by decide)]
  rw [prod_singleton, prod_singleton]
  rw [minus 1 2 3, minus 1 3 2, minus 1 4 5, minus 1 5 4, minus 1 6 7, minus 1 7 6, minus 1 8 9, minus 1 14 15,
      minus 1 17 16]
  rw [minus 0 2 2, minus 0 3 3, minus 0 4 4, minus 0 5 5, minus 0 6 6, minus 0 7 7, minus 0 8 8, minus 0 14 14,
      minus 0 17 17]
  conv_lhs => rw [times 15 16 240, times 9 240 49, times 6 49 166, times 7 166 95, times 4 95 103, times 5 103 224,
      times 2 224 219, times 3 219 118]
  rw [times 14 17 238, times 8 238 49, times 7 49 151, times 6 151 95, times 5 95 56, times 4 56 224,
      times 3 224 59, times 2 59 118]

/-- **Witness, four lanes.** On each of these rings, with values in four lanes and products read lane by lane, 17 live holders with
secrecy against 8 serve one slot and not two. -/
theorem lanes_at (n : ℕ) : Serves (laned n) (out n).toAddMonoidHom (span n 2 19) (span n 0 1) 8 ∧
    ¬ Serves (laned n) (out n).toAddMonoidHom (span n 2 19) (span n 0 2) 8 := by
  have h17 : #(span n 2 19) = 17 := card_span (by norm_num)
  have h1 : #(span n 0 1) = 1 := card_span (by norm_num)
  have h2 : #(span n 0 2) = 2 := card_span (by norm_num)
  have ap : Apart (span n 2 19) (span n 0 2) := apart le_rfl (by norm_num) (by norm_num)
  refine ⟨(lanes _ _ _ _ _ _ 8 (apart (by norm_num) (by norm_num) (by norm_num)) (card_pos.1 (by omega)) (by omega)).1
    (by omega), fun hs => ?_⟩
  have one : (1 : GR n) ∈ laned n := ⟨1, inn_one⟩
  have sub : nine ⊆ Ico 2 19 := by decide
  let A := nine.image (pt n)
  have hA : A ⊆ span n 2 19 := image_subset_image sub
  have inj : Set.InjOn (pt n) nine := fun x hx y hy h =>
    pt_inj (by have := mem_Ico.1 (sub hx); omega) (by have := mem_Ico.1 (sub hy); omega) h
  have cA : #A = 9 := (card_image_of_injOn inj).trans (by decide)
  have cB := card_sdiff_add_card_eq_card hA
  have ev : ∀ s, (vanishing A).eval (pt n s) = ∏ i ∈ nine, (pt n s - pt n i) := fun s => by
    rw [vanishing_eval, prod_image inj]
  obtain ⟨c, hc⟩ := (vanishing_unit (A := A) (y := pt n 0) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have := mem_Ico.1 (sub hi)
    exact isUnit_digits (by norm_num) (by omega) (by omega)).exists_left_inv
  have hu : ∀ a ∈ span n 0 2, (C (2 ^ n * c) * vanishing A).eval a = 2 ^ n := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    obtain ⟨t, ht⟩ := nine_even (n := n)
    rw [← ev, ← ev] at ht
    rw [eval_mul, eval_C]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by have := mem_Ico.1 hi; omega
    · rw [mul_assoc, hc, mul_one]
    · push_cast at ht
      linear_combination 2 ^ n * hc + 2 ^ n * c * ht + c * t * two_pow (n := n)
  obtain ⟨v, hv, hv0, hv1⟩ := ap.exists_poly (C := span n 2 19 \ A) sdiff_subset 0 1
  have big : (2 : GR n) ^ n = (2 ^ n : ℕ) • (1 : GR n) := by simp
  have h0 : pt n 0 ∈ span n 0 2 := mem_image_of_mem _ (by decide)
  have := (lanes _ _ _ _ _ _ 8 ap (card_pos.1 (by omega)) (by omega)).2
    (fun e => one_ne_zero (AddSubgroup.mem_bot.1 (e ▸ one))) hs (C (2 ^ n * c) * vanishing A) v
    ⟨(natDegree_C_mul_le _ _).trans ((vanishing_natDegree_le A).trans (by omega)),
      fun a ha => by rw [hu a ha, big]; exact nsmul_mem one _⟩
    ⟨hv.trans (by omega), fun a ha => by rw [hv1 a ha]; exact one⟩
    (fun x hx => by
      by_cases hx' : x ∈ A
      · rw [eval_mul, vanishing_mem hx', mul_zero, zero_mul]
      · rw [hv0 x (mem_sdiff.2 ⟨hx, hx'⟩), Pi.zero_apply, mul_zero]) _ h0
  have o1 : out n 1 = 1 := by simpa [inn_one] using out_mul (n := n) 1 1
  rw [hu _ h0, hv1 _ h0, Pi.one_apply, mul_one, big, map_nsmul, LinearMap.toAddMonoidHom_coe, o1] at this
  have e := congrFun this 0
  rw [Pi.smul_apply, Pi.one_apply, nsmul_one, Pi.zero_apply, ZMod.natCast_eq_zero_iff] at e
  exact absurd (Nat.le_of_dvd (by positivity) e) (not_le.2 (Nat.pow_lt_pow_right one_lt_two n.lt_succ_self))
end LowerBounds.Copies.Rings.Witness
