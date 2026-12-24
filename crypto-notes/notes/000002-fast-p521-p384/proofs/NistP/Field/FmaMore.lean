import NistP.Field.Fma
import NistP.Field.Carry
import NistP.Spec.Params
import Mathlib.Algebra.Order.Round

/-!
# Further devices for arithmetic in doubles
-/
namespace NistP.Limbs
set_option exponentiation.threshold 800

section
variable {rnd : ℚ → ℚ}

/-- STATUS: the split at any weight and with free constants. The product `P` is a multiple of
`u = 2^f`; `X` and `C` are multiples of `2^48 u` with `0 ≤ X`, `X + C ≤ 2^101 u`,
`2^100 u ≤ P + X ≤ 2^101 u` and `(2^52 + 2^48) u ≤ C ≤ (2^53 - 2^48) u`. With `h = fma(a, b, X)` both
`fma(a, b, (X + C) - h)` and `fmsub(a, b, h - (X + C))` are `l = P + X + C - h` exactly, and `h`, `l` lie
in one closed binade each; any rounding mode. -/
theorem split_weight (hr : Faithful rnd) {f : ℤ} {P X C : ℚ} (hP : Grid f P) (hX : Grid (f + 48) X)
    (hC : Grid (f + 48) C) (x0 : 0 ≤ X) (x1 : X + C ≤ 2 ^ 101 * 2 ^ f)
    (lo : 2 ^ 100 * 2 ^ f ≤ P + X) (hi : P + X ≤ 2 ^ 101 * 2 ^ f)
    (c0 : (2 ^ 52 + 2 ^ 48) * 2 ^ f ≤ C) (c1 : C ≤ (2 ^ 53 - 2 ^ 48) * 2 ^ f) :
    let h := rnd (P + X)
    let l := P + X + C - h
    rnd (P + rnd (rnd (X + C) - h)) = l ∧ rnd (P - rnd (h - rnd (X + C))) = l ∧
      (∃ k : ℕ, h = k * 2 ^ (f + 48) ∧ 2 ^ 52 ≤ k ∧ k ≤ 2 ^ 53) ∧
      (∃ k : ℕ, l = k * 2 ^ f ∧ 2 ^ 52 ≤ k ∧ k ≤ 2 ^ 53) := by
  intro h l
  have hu := two_zpow_pos f
  have z : (2 : ℚ) ^ (f + 48) = 2 ^ 48 * 2 ^ f := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have gh : Grid (f + 48) h := hr.grid (by rw [z]; linarith)
  have h0 : 2 ^ 52 * 2 ^ (f + 48) ≤ h := hr.ge _ _ (rep_two52 _) (by rw [z]; linarith)
  have h1 : h ≤ 2 ^ 53 * 2 ^ (f + 48) := hr.le _ _ (rep_two53 _) (by rw [z]; linarith)
  have he : |h - (P + X)| < 2 ^ (f + 48) := hr.err (by rw [z]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨e1, e2⟩ := abs_lt.1 he
  have gl : Grid f l := (((hP.add (hX.mono (by omega))).add (hC.mono (by omega))).sub (gh.mono (by omega)))
  have l0 : 2 ^ 52 * 2 ^ f ≤ l := by rw [z] at e1 e2; simp only [l]; linarith
  have l1 : l ≤ 2 ^ 53 * 2 ^ f := by rw [z] at e1 e2; simp only [l]; linarith
  have xl : rnd l = l := hr.exact_grid gl (abs_le.2 ⟨by linarith, l1⟩)
  have a : rnd (X + C) = X + C :=
    hr.exact_grid (hX.add hC) (by rw [z]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  have b : rnd (X + C - h) = X + C - h := hr.exact_grid ((hX.add hC).sub gh)
    (by rw [z] at h0 h1 ⊢; exact abs_le.2 ⟨by linarith, by linarith⟩)
  have b' : rnd (h - (X + C)) = h - (X + C) := hr.exact_grid (gh.sub (hX.add hC))
    (by rw [z] at h0 h1 ⊢; exact abs_le.2 ⟨by linarith, by linarith⟩)
  have nat : ∀ {g : ℤ} {y : ℚ}, Grid g y → 2 ^ 52 * 2 ^ g ≤ y → y ≤ 2 ^ 53 * 2 ^ g →
      ∃ k : ℕ, y = k * 2 ^ g ∧ 2 ^ 52 ≤ k ∧ k ≤ 2 ^ 53 := by
    rintro g y ⟨k, rfl⟩ p q
    have p' : (2 : ℤ) ^ 52 ≤ k := by exact_mod_cast le_of_mul_le_mul_right p (two_zpow_pos g)
    have q' : k ≤ (2 : ℤ) ^ 53 := by exact_mod_cast le_of_mul_le_mul_right q (two_zpow_pos g)
    lift k to ℕ using by omega
    exact ⟨k, by simp, by omega, by omega⟩
  refine ⟨?_, ?_, nat gh h0 h1, nat gl l0 l1⟩
  · rw [a, b, ← xl]; congr 1; simp only [l]; ring
  · rw [a, b', ← xl]; congr 1; simp only [l]; ring

/-- STATUS: cross products that come out doubled. For an integer product `P` with `|P| ≤ 2^98` and the
constants `1.5 · 2^99` and `1.5 · 2^51` (half the usual ones), the significands `kh`, `kl` of the two
parts satisfy `2 P = 2^48 (kh - 1.5 · 2^52) + (kl - 1.5 · 2^52)`: read as words, the parts are those
of `2 P`, and no operand has to be doubled. -/
theorem split_doubled (hr : Faithful rnd) {P : ℤ} (hP : |P| ≤ 2 ^ 98) :
    let h := rnd (P + 3 * 2 ^ 98)
    let l := rnd (P - rnd (h - rnd (3 * 2 ^ 98 + 3 * 2 ^ 50)))
    ∃ kh kl : ℕ, h = kh * 2 ^ 47 ∧ l = kl / 2 ∧ 2 ^ 52 ≤ kh ∧ kh ≤ 2 ^ 53 ∧ 2 ^ 52 ≤ kl ∧ kl ≤ 2 ^ 53 ∧
      2 * P = 2 ^ 48 * ((kh : ℤ) - 3 * 2 ^ 51) + ((kl : ℤ) - 3 * 2 ^ 51) := by
  intro h l
  have hP' : |(P : ℚ)| ≤ 2 ^ 98 := by exact_mod_cast hP
  obtain ⟨p1, p2⟩ := abs_le.1 hP'
  obtain ⟨-, a, ⟨kh, b1, b2, b3⟩, ⟨kl, c1, c2, c3⟩⟩ := split_weight hr (f := -1) (P := P)
    (X := 3 * 2 ^ 98) (C := 3 * 2 ^ 50) ((Grid.int P).mono (by norm_num)) ⟨3 * 2 ^ 51, by norm_num⟩
    ⟨24, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num at p1 ⊢; linarith)
    (by norm_num at p2 ⊢; linarith) (by norm_num) (by norm_num)
  have b1' : h = kh * 2 ^ 47 := by rw [show (-1 + 48 : ℤ) = (47 : ℕ) by norm_num, zpow_natCast] at b1; exact b1
  have c1' : P + 3 * 2 ^ 98 + 3 * 2 ^ 50 - h = kl / 2 := by
    rw [zpow_neg_one] at c1; exact c1
  refine ⟨kh, kl, b1', a.trans c1', b2, b3, c2, c3, ?_⟩
  have : (2 * P : ℚ) = 2 ^ 48 * (kh - 3 * 2 ^ 51) + (kl - 3 * 2 ^ 51) := by linarith
  exact_mod_cast this

/-- STATUS: carrying in integers on the bits of doubles. `T` and `T'` are the 64-bit sums of this limb
(width `w`) and of the limb below (width `w'`), each a constant multiple `Z`, `Z'` of `2^48` plus the
column's value plus half a unit. The low `w` bits of `T` put under the exponent of `2^28`, plus
`T' >> w'`, are the word of a double `G`, and one exact subtraction of a constant gives `2^-24` times
the centred digit plus the carry. Of the rounding it asks only that multiples of `2^-24` up to `2^26` in size are kept. -/
theorem integer_tail (hr : ∀ m : ℤ, |m| ≤ 2 ^ 50 → rnd (m / 2 ^ 24) = m / 2 ^ 24) {w w' : ℕ} (hw : 1 ≤ w ∧ w ≤ 48) (hw' : 47 ≤ w' ∧ w' ≤ 48)
    {T T' z z' : ℕ} {V V' : ℤ} (hT : (T : ℤ) = z * 2 ^ 48 + V + 2 ^ (w - 1))
    (hT' : (T' : ℤ) = z' * 2 ^ 48 + V' + 2 ^ (w' - 1)) (h64 : T' < 2 ^ 64) (hz : z' < 2 ^ 16) :
    let G := ((T &&& (2 ^ w - 1)) ||| 0x41B0000000000000) + T' >>> w'
    rnd (decodeNormal G - (2 ^ 28 + (2 ^ (w - 1) + z' * 2 ^ (48 - w')) / 2 ^ 24)) =
      (((V + 2 ^ (w - 1)) % 2 ^ w - 2 ^ (w - 1) + (V' + 2 ^ (w' - 1)) / 2 ^ w' : ℤ) : ℚ) / 2 ^ 24 := by
  intro G
  have d1 : T % 2 ^ w < 2 ^ 48 :=
    (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) hw.2)
  have d2 : T' / 2 ^ w' < 2 ^ 17 := by
    apply Nat.div_lt_of_lt_mul
    calc T' < 2 ^ 47 * 2 ^ 17 := h64
      _ ≤ 2 ^ w' * 2 ^ 17 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hw'.1)
  have eG : G = 1050 * 2 ^ 52 + (2 ^ 52 + T % 2 ^ w + T' / 2 ^ w') := by
    simp only [G, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [Nat.or_comm, show 0x41B0000000000000 = 2 ^ 52 * 1051 by norm_num,
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  have e1 : ((T % 2 ^ w : ℕ) : ℤ) = (V + 2 ^ (w - 1)) % 2 ^ w := by
    push_cast
    rw [hT, show (2 : ℤ) ^ 48 = 2 ^ (48 - w) * 2 ^ w by rw [← pow_add]; congr 1; omega,
      add_assoc, add_comm, ← mul_assoc, Int.add_mul_emod_self_right]
  have e2 : ((T' / 2 ^ w' : ℕ) : ℤ) = z' * 2 ^ (48 - w') + (V' + 2 ^ (w' - 1)) / 2 ^ w' := by
    push_cast
    rw [hT', show (2 : ℤ) ^ 48 = 2 ^ (48 - w') * 2 ^ w' by rw [← pow_add]; congr 1; omega,
      add_assoc, add_comm, ← mul_assoc, Int.add_mul_ediv_right _ _ (by positivity), add_comm]
  have b1 : (2 : ℤ) ^ (w - 1) ≤ 2 ^ 47 := pow_le_pow_right₀ (by norm_num) (by omega)
  have b2 : (2 : ℤ) ^ (48 - w') ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
  have b3 : (z' : ℤ) * 2 ^ (48 - w') ≤ 2 ^ 17 := by
    have : (z' : ℤ) < 2 ^ 16 := by exact_mod_cast hz
    nlinarith [show (0 : ℤ) < 2 ^ (48 - w') by positivity]
  have b4 : (0 : ℤ) ≤ z' * 2 ^ (48 - w') := by positivity
  have b5 : (0 : ℤ) < 2 ^ (w - 1) := by positivity
  rw [eG, decodeNormal_word ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (by linarith), ← e1]
  rw [show (V' + 2 ^ (w' - 1)) / 2 ^ w' = ((T' / 2 ^ w' : ℕ) : ℤ) - z' * 2 ^ (48 - w') by linarith]
  generalize T % 2 ^ w = d at *
  generalize T' / 2 ^ w' = s at *
  rw [← hr (d - 2 ^ (w - 1) + (s - z' * 2 ^ (48 - w'))) (abs_le.2 ⟨by omega, by omega⟩)]; congr 1
  push_cast; norm_num; ring

/-- Every rounding of the model keeps them. -/
example (hr : Faithful rnd) (m : ℤ) (h : |m| ≤ 2 ^ 50) : rnd (m / 2 ^ 24) = m / 2 ^ 24 :=
  hr.exact ⟨m, -24, by linarith, by rw [div_eq_mul_inv]; congr 1⟩
end

/-- STATUS: biases cost nothing: constants added to the limbs or to the starts of the columns do not
change the value modulo `m` if their own value is 0 modulo `m`. -/
theorem valAt_add_const {L : ℕ} {e : ℕ → ℕ} {c : ℕ → ℤ} {m : ℤ} (hc : valAt L e c ≡ 0 [ZMOD m])
    (x : ℕ → ℤ) : valAt L e (fun i => x i + c i) ≡ valAt L e x [ZMOD m] := by
  rw [valAt_add]; simpa using hc.add_left (valAt L e x)

/-- STATUS: centred table limbs for `2^N - 1`: a stored limb `m` of `w` bits may stand for
`m - (2^w - 1)/2`. Doubled to stay in the integers, these limbs have the value of `2 m` modulo
`2^N - 1`, and complementing the stored bits negates every limb. -/
theorem centred_limbs {N L : ℕ} (hL : 0 < L) (m : ℕ → ℤ) :
    let c := fun (m : ℕ → ℤ) i => 2 * m i - (2 ^ mixWidth N L i - 1)
    mixVal N L (c m) ≡ 2 * mixVal N L m [ZMOD 2 ^ N - 1] ∧
      ∀ i, c (fun j => 2 ^ mixWidth N L j - 1 - m j) i = -c m i := by
  refine ⟨?_, fun i => by ring⟩
  unfold mixVal
  rw [valAt_sub, valAt_smul, valAt_ones (mixLayout hL)]
  simpa using ((mix_wrap (N := N) hL).sub_right 1).sub_left (2 * valAt L (mixPos N L) m)

/-- STATUS: twelve limbs in two halves of 261 bits, at bits 0, 44, 87, 131, 174, 218 of each half: the
product of limbs `i` and `j` enters limb `(i + j) mod 12` with a factor 1, 2 or 4, since `2^522 ≡ 2`. -/
theorem two_halves_layout :
    (∀ i < 12, mixPos 522 12 i = 261 * (i / 6) + [0, 44, 87, 131, 174, 218].getD (i % 6) 0) ∧
    ∀ i < 12, ∀ j < 12, (2 : ℤ) ^ (mixPos 522 12 i + mixPos 522 12 j) ≡
      mixWrap 522 12 i j * (if 12 ≤ i + j then 2 else 1) * 2 ^ mixPos 522 12 ((i + j) % 12)
        [ZMOD params521.p] := by
  unfold Int.ModEq; decide +kernel

/-! ## Splitting the ring over the reals -/

/-- STATUS: the algebra of the split over the reals. If `t² = 2` the product `(A + t B)(C + t D)` has
the halves `A C + 2 B D` and `A D + B C`, and with `s² = 2` both follow from the two products
`(A ± s B)(C ± s D)`. With `γ⁴ = 2^7`, `x^24 - 2^7 = (x^6 - γ)(x^6 + γ)(x^12 + γ²)`. These are ring
identities only, to be used modulo `p` for `t` and over the reals for `s` and `γ` (where `2 s` is
invertible); the rounding error of these evaluations is not bounded here. -/
theorem real_split {R : Type*} [CommRing R] (A B C D x : R) {t s γ : R} (ht : t ^ 2 = 2)
    (hs : s ^ 2 = 2) (hγ : γ ^ 4 = 2 ^ 7) :
    (A + t * B) * (C + t * D) = (A * C + 2 * (B * D)) + t * (A * D + B * C) ∧
    (A + s * B) * (C + s * D) + (A - s * B) * (C - s * D) = 2 * (A * C + 2 * (B * D)) ∧
    (A + s * B) * (C + s * D) - (A - s * B) * (C - s * D) = 2 * s * (A * D + B * C) ∧
    x ^ 24 - 2 ^ 7 = (x ^ 6 - γ) * (x ^ 6 + γ) * (x ^ 12 + γ ^ 2) :=
  ⟨by linear_combination B * D * ht, by linear_combination 2 * B * D * hs, by ring,
    by linear_combination hγ⟩

/-- Modulo `p`, `t = 2^261` has `t² = 2`, and `x = 2^22` is a root of `x^24 - 2^7`. -/
example : (2 ^ 261) ^ 2 % params521.p = 2 ∧ (2 ^ 22) ^ 24 % params521.p = 2 ^ 7 := by decide +kernel

/-- An integer is recovered from any approximation within less than one half. -/
theorem round_recovers {y : ℚ} {k : ℤ} (h : |y - k| < 1 / 2) : round y = k := by
  rw [round_eq, Int.floor_eq_iff]
  obtain ⟨a, b⟩ := abs_lt.1 h
  constructor <;> linarith

end NistP.Limbs
