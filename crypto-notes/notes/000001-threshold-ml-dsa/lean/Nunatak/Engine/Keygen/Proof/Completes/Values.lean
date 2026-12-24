import Nunatak.Engine.Keygen.Statement.Basic
import Nunatak.Engine.Witness.Check
import Common.Tools.Ring
import Common.Tools.Norm
/-! # The values of an honest run

The relations of the three proofs hold at the values that honest parties compute, the three pieces sum to a vector with
coefficients in `[-4, 4]`, and the parts of `ρ` and `t` add up in any order. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Honest
open Classical Finset Function Common Nunatak.Protocol

/-! ## The relations -/

/-- With `n` relations of `a` products in each lane, relation `r` has its constants at place `r` and its products at the places
`a r + t`. -/
theorem holds_replicate {K : Type} [CommRing K] (n a : ℕ) (u v l₁ l₂ : ℕ → K)
    (h : ∀ r < 16 * n, ∑ t ∈ range a, u (a * r + t) * v (a * r + t) + l₁ r + l₂ r = 0) :
    Check.Holds (List.replicate n a) u v l₁ l₂ := by
  intro x hx j hj
  rw [List.length_replicate] at hj ⊢
  have e : ∀ t, x * (List.replicate n a).sum + Check.slot (List.replicate n a) j t = a * (x * n + j) + t := fun t => by
    simp only [Check.slot, List.take_replicate, min_eq_left hj.le, List.sum_replicate, smul_eq_mul]; ring
  have ea : (List.replicate n a).getD j 0 = a := by simp [hj]
  simp only [e, ea]
  exact h _ (by nlinarith)

theorem digit_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
theorem digit_ne : (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 0 ∧ (1 : ZMod 3) ≠ 2 ∧ (2 : ZMod 3) ≠ 0 ∧
    (2 : ZMod 3) ≠ 1 := by decide

theorem sum_digits (a b v : ZMod 3) :
    ∑ t ∈ range 3, (if a = ((t : ℕ) : ZMod 3) then (1 : Fq) else 0) * (if b = v - ((t : ℕ) : ZMod 3) then 1 else 0) =
      if a + b = v then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := digit_ne
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    eq_sub_iff_add_eq, add_comm a b]
  rcases digit_cases a with rfl | rfl | rfl <;> simp [*]

theorem dealtAt_dealtTwo (xA xB : Digits) (o : Dealt) {p : ℕ} (hp : p < 11264) :
    dealtAt o p + dealtAt (dealtTwo xA xB o) p =
      if digitAt xA (p / 2) + digitAt xB (p / 2) = ((p % 2 + 1 : ℕ) : ZMod 3) then 1 else 0 := by
  simp only [dealtAt, dif_pos hp, dealtTwo]; ring

/-- The relations of the dealer's proof hold at `o⁽²⁾ = [x_A + x_B = v] - o⁽¹⁾`. -/
theorem holds_dealer (xA xB : Digits) (o : Dealt) :
    Check.Holds (shape 0) (u₀ xA) (v₀ xB) (negDealt o) (negDealt (dealtTwo xA xB o)) := by
  refine holds_replicate 704 3 _ _ _ _ fun r hr => ?_
  have e : ∑ t ∈ range 3, u₀ xA (3 * r + t) * v₀ xB (3 * r + t) =
      ∑ t ∈ range 3, (if digitAt xA (r / 2) = ((t : ℕ) : ZMod 3) then (1 : Fq) else 0) *
        (if digitAt xB (r / 2) = ((r % 2 + 1 : ℕ) : ZMod 3) - ((t : ℕ) : ZMod 3) then 1 else 0) := by
    refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    have h1 : 3 * r + t < 3 * 11264 := by omega
    have h2 : (3 * r + t) / 3 = r := by omega
    have h3 : (3 * r + t) % 3 = t := by omega
    simp only [u₀, v₀, if_pos h1, h2, h3]
  rw [e, sum_digits, ← dealtAt_dealtTwo xA xB o (by omega), negDealt, negDealt]; ring

theorem coeff_ofCoeffs (f : ℕ → Fq) {c : ℕ} (hc : c < 2816) : coeff (ofCoeffs f) c = f c := by
  unfold coeff ofCoeffs
  split_ifs with h1 h2
  · rfl
  · exact congrArg f (show 5 * 256 + (c - 5 * 256) = c by omega)
  · omega

/-- The relations of a signer's proof hold at `d = ∑ u v - s`. -/
theorem holds_signer (o : Dealt) (xC : Digits) (s : ModPair) :
    Check.Holds (List.replicate 176 4) (uOf o) (vOf xC) (negPiece s) (negPiece (dOf o xC s)) := by
  refine holds_replicate 176 4 _ _ _ _ fun r hr => ?_
  rw [negPiece, negPiece, dOf, coeff_ofCoeffs _ (by omega)]; ring

/-! ## The sizes of the levels -/

theorem shape_sum (p : Fin 3) : (shape p).sum = 2112 ∨ (shape p).sum = 704 := by
  have a : (List.replicate 704 3).sum = 2112 := by rw [List.sum_replicate]; rfl
  have b : (List.replicate 176 4).sum = 704 := by rw [List.sum_replicate]; rfl
  fin_cases p
  exacts [.inl a, .inr b, .inr b]

theorem fits_shape (p : Fin 3) : Check.Fits (shape p).sum := by
  rcases shape_sum p with h | h <;> rw [h]
  exacts [Check.fits_2112, Check.fits_704]

theorem count_shape (p : Fin 3) (i : Fin 5) : Check.count (shape p).sum i ≤ 128 := by
  obtain ⟨a1, a2, a3, a4⟩ := Check.plan_2112
  obtain ⟨b1, b2, b3, b4⟩ := Check.plan_704
  rcases shape_sum p with h | h <;> rw [h] <;> fin_cases i <;> simp [Check.count, *]

/-! ## The sum of the pieces -/

theorem kOf_spec (a x : ZMod 3) :
    (if a = 1 then (1 : Fq) else 0) * (kOf x).2.1 + (if a = 2 then (1 : Fq) else 0) * (kOf x).2.2 + (x.val : Fq) =
      ((a + x).val : Fq) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := digit_ne
  rcases digit_cases a with rfl | rfl | rfl <;> rcases digit_cases x with rfl | rfl | rfl <;> simp [kOf, *] <;> decide

theorem coeff_add (s s' : ModPair) (c : ℕ) : coeff (s + s') c = coeff s c + coeff s' c := by
  unfold coeff; split_ifs <;> simp

/-- Each value of the sum of the three pieces is `3x + x' - 4` for two digits `x, x'`. -/
theorem coeff_sum (xA xB xC : Digits) (o : Dealt) (sA sB : ModPair) {c : ℕ} (hc : c < 2816) :
    ∃ x x' : ZMod 3, coeff (sA + sB + pieceC (dOf o xC sA) (dOf (dealtTwo xA xB o) xC sB) xC) c =
      3 * (x.val : Fq) + (x'.val : Fq) - 4 := by
  refine ⟨digitAt xA (2 * c) + digitAt xB (2 * c) + digitAt xC (2 * c),
    digitAt xA (2 * c + 1) + digitAt xB (2 * c + 1) + digitAt xC (2 * c + 1), ?_⟩
  rw [← kOf_spec, ← kOf_spec]
  have d (t : ℕ) (ht : t < 4) := dealtAt_dealtTwo xA xB o (p := 4 * c + t) (by omega)
  have d0 := d 0 (by omega); have d1 := d 1 (by omega); have d2 := d 2 (by omega); have d3 := d 3 (by omega)
  have v (t : ℕ) (ht : t < 4) : vOf xC (4 * c + t) =
      if t % 2 = 0 then (kOf (digitAt xC (2 * c + t / 2))).2.1 else (kOf (digitAt xC (2 * c + t / 2))).2.2 := by
    have h1 : 4 * c + t < 11264 := by omega
    have h2 : 2 * ((4 * c + t) / 4) + (4 * c + t) % 4 / 2 = 2 * c + t / 2 := by omega
    have h3 : (4 * c + t) % 2 = t % 2 := by omega
    simp only [vOf, if_pos h1, h2, h3]
  have u (o' : Dealt) (t : ℕ) (ht : t < 4) : uOf o' (4 * c + t) = (if t < 2 then 3 else 1) * dealtAt o' (4 * c + t) := by
    have h : (4 * c + t) % 4 = t := by omega
    simp only [uOf, h]
  rw [show (4 * c + 0) / 2 = 2 * c by omega, show (4 * c + 0) % 2 = 0 by omega] at d0
  rw [show (4 * c + 1) / 2 = 2 * c by omega, show (4 * c + 1) % 2 = 1 by omega] at d1
  rw [show (4 * c + 2) / 2 = 2 * c + 1 by omega, show (4 * c + 2) % 2 = 0 by omega] at d2
  rw [show (4 * c + 3) / 2 = 2 * c + 1 by omega, show (4 * c + 3) % 2 = 1 by omega] at d3
  simp only [Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat] at d0 d1 d2 d3
  rw [← d0, ← d1, ← d2, ← d3]
  simp only [coeff_add, pieceC, dOf, coeff_ofCoeffs _ hc, sum_range_succ, range_zero, sum_empty,
    u _ 0 (by omega), u _ 1 (by omega), u _ 2 (by omega), u _ 3 (by omega),
    v 0 (by omega), v 1 (by omega), v 2 (by omega), v 3 (by omega)]
  norm_num
  ring

theorem digits_small (x x' : ZMod 3) : (3 * (x.val : Fq) + (x'.val : Fq) - 4).valMinAbs.natAbs ≤ 4 := by
  fin_cases x <;> fin_cases x' <;> decide

/-- The sum of the three pieces has its coefficients in `[-4, 4]`. -/
theorem sum_small (xA xB xC : Digits) (o : Dealt) (sA sB : ModPair) :
    let s := sA + sB + pieceC (dOf o xC sA) (dOf (dealtTwo xA xB o) xC sB) xC
    size (centred s.1) ≤ 4 ∧ size (centred s.2) ≤ 4 := by
  intro s
  refine ⟨size_le_iff.2 fun i => ?_, size_le_iff.2 fun i => ?_⟩
  · obtain ⟨x, x', e⟩ := coeff_sum xA xB xC o sA sB (c := i) (by omega)
    have : coeff s i = s.1 i := by simp [coeff]
    rw [centred, ← this, e]; exact digits_small x x'
  · obtain ⟨x, x', e⟩ := coeff_sum xA xB xC o sA sB (c := 5 * 256 + i) (by omega)
    have : coeff s (5 * 256 + i) = s.2 i := by simp [coeff]
    rw [centred, ← this, e]; exact digits_small x x'

/-! ## The parts of the public key -/

theorem tOf_add (A : Mat) (s s' : ModPair) : tOf A (s + s') = tOf A s + tOf A s' := by
  simp only [tOf, Prod.fst_add, Prod.snd_add, app_add]; abel

theorem byte_xor_val (a b : Fin 256) : (a ^^^ b).val = a.val ^^^ b.val :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) a.isLt b.isLt)

theorem xor_comm (x y : Rho) : xor x y = xor y x :=
  funext fun i => Fin.ext (by simp only [Keygen.xor, byte_xor_val, Nat.xor_comm])

theorem xor_assoc (x y z : Rho) : xor (xor x y) z = xor x (xor y z) :=
  funext fun i => Fin.ext (by simp only [Keygen.xor, byte_xor_val, Nat.xor_assoc])

/-- The XOR of three parts does not depend on the party at which it starts. -/
theorem xor_three (r : Party → Rho) (i : Party) : xor (xor (r i) (r (i + 1))) (r (i + 2)) = xor (xor (r 0) (r 1)) (r 2) := by
  fin_cases i
  · rfl
  · show xor (xor (r 1) (r 2)) (r 0) = _
    rw [xor_comm, ← xor_assoc]
  · show xor (xor (r 2) (r 0)) (r 1) = _
    rw [xor_assoc, xor_comm]

theorem add_three {M : Type} [AddCommMonoid M] (r : Party → M) (i : Party) : r i + r (i + 1) + r (i + 2) = ∑ p, r p := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · show r 1 + r 2 + r 0 = _
    abel
  · show r 2 + r 0 + r 1 = _
    abel

end Nunatak.Engine.Keygen.Honest
