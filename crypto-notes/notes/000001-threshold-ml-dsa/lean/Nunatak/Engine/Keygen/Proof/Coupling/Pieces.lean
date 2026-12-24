import Nunatak.Engine.Keygen.Proof.Coupling.World
import Nunatak.Engine.Keygen.Proof.Completes.Values
/-! # The pieces sum to the key

The relations of each proof hold at the values that its prover forms. Conversely, the relations of the dealer's proof fix
`o⁽²⁾`, and those of a signer's proof fix its `d`, so the three pieces sum to the key of the summed digits. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

/-- With `n` relations of `a` products in each lane, the relations that hold are those at the places `r < 16 n`. -/
theorem of_holds_replicate {K : Type} [CommRing K] {n a : ℕ} {u v l₁ l₂ : ℕ → K}
    (h : Check.Holds (List.replicate n a) u v l₁ l₂) {r : ℕ} (hr : r < 16 * n) :
    ∑ t ∈ range a, u (a * r + t) * v (a * r + t) + l₁ r + l₂ r = 0 := by
  have hn : 0 < n := by omega
  have hj : r % n < n := Nat.mod_lt _ hn
  have h' := h (r / n) (Nat.div_lt_of_lt_mul (by omega)) (r % n) (by rwa [List.length_replicate])
  have er : r / n * n + r % n = r := Nat.div_add_mod' r n
  have e : ∀ t, r / n * (List.replicate n a).sum + Check.slot (List.replicate n a) (r % n) t = a * r + t := fun t => by
    simp only [Check.slot, List.take_replicate, min_eq_left hj.le, List.sum_replicate, smul_eq_mul]
    conv_rhs => rw [← er]
    ring
  have ea : (List.replicate n a).getD (r % n) 0 = a := by simp [hj]
  simpa only [e, ea, List.length_replicate, er] using h'

/-- Two pieces with the same values are equal. -/
theorem piece_ext {s s' : ModPair} (h : ∀ c < 2816, coeff s c = coeff s' c) : s = s' := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [coeff] using h i (by omega)
  · simpa [coeff] using h (5 * 256 + i) (by omega)

/-- The relations of the dealer's proof fix `o⁽²⁾`. -/
theorem dealt_of_holds {xA xB : Digits} {o₁ o₂ : Dealt}
    (h : Check.Holds (shape 0) (u₀ xA) (v₀ xB) (negDealt o₁) (negDealt o₂)) : o₂ = dealtTwo xA xB o₁ := by
  funext p
  have h1 := of_holds_replicate (n := 704) (a := 3) h (r := p) (by omega)
  have h2 := of_holds_replicate (n := 704) (a := 3) (Honest.holds_dealer xA xB o₁) (r := p) (by omega)
  simp only [negDealt, dealtAt, dif_pos p.isLt] at h1 h2
  linear_combination h2 - h1

/-- The relations of a signer's proof fix its `d`. -/
theorem piece_of_holds {o : Dealt} {xC : Digits} {s d : ModPair}
    (h : Check.Holds (List.replicate 176 4) (uOf o) (vOf xC) (negPiece s) (negPiece d)) : d = dOf o xC s := by
  refine piece_ext fun c hc => ?_
  have h1 := of_holds_replicate h (r := c) (by omega)
  have h2 := of_holds_replicate (Honest.holds_signer o xC s) (r := c) (by omega)
  simp only [negPiece] at h1 h2
  linear_combination h2 - h1

theorem digitAt_add (x y : Digits) (e : ℕ) : digitAt (x + y) e = digitAt x e + digitAt y e := by
  unfold digitAt; split_ifs <;> simp

/-- Each value of the sum of the three honest pieces is `3x + x' - 4` for the two summed digits `x, x'` of its place. -/
theorem coeff_pieces (xA xB xC : Digits) (o : Dealt) (sA sB : ModPair) {c : ℕ} (hc : c < 2816) :
    coeff (sA + sB + pieceC (dOf o xC sA) (dOf (dealtTwo xA xB o) xC sB) xC) c =
      3 * ((digitAt (xA + xB + xC) (2 * c)).val : Fq) + ((digitAt (xA + xB + xC) (2 * c + 1)).val : Fq) - 4 := by
  simp only [digitAt_add]
  rw [← Honest.kOf_spec, ← Honest.kOf_spec]
  have d (t : ℕ) (ht : t < 4) := Honest.dealtAt_dealtTwo xA xB o (p := 4 * c + t) (by omega)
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
  simp only [Honest.coeff_add, pieceC, dOf, Honest.coeff_ofCoeffs _ hc, sum_range_succ, range_zero, sum_empty,
    u _ 0 (by omega), u _ 1 (by omega), u _ 2 (by omega), u _ 3 (by omega),
    v 0 (by omega), v 1 (by omega), v 2 (by omega), v 3 (by omega)]
  norm_num
  ring

/-- The values of the key of the digits `x`, modulo `q`. -/
theorem coeff_keyOf (x : Digits) {c : ℕ} (hc : c < 2816) :
    coeff (modq (keyOf x).1, modq (keyOf x).2) c =
      3 * ((digitAt x (2 * c)).val : Fq) + ((digitAt x (2 * c + 1)).val : Fq) - 4 := by
  unfold coeff
  split_ifs with h1 h2
  · simp [modq, keyOf]
  · have e : 5 * 256 + (c - 5 * 256) = c := by omega
    simp only [modq, keyOf, e]; push_cast; rfl
  · omega

/-- **The pieces sum to the key.** -/
theorem piecesSum : PiecesSum := by
  refine ⟨Honest.holds_dealer, fun q o xC s hq => ?_, fun xA xB xC o₁ o₂ sA sB d₁ d₂ h0 h1 h2 => ?_⟩
  · fin_cases q
    · exact absurd rfl hq
    · exact Honest.holds_signer o xC s
    · exact Honest.holds_signer o xC s
  · rw [piece_of_holds h1, piece_of_holds h2, dealt_of_holds h0]
    exact piece_ext fun c hc => by rw [coeff_pieces _ _ _ _ _ _ hc, coeff_keyOf _ hc]

end Nunatak.Engine.Keygen.Couple
