import NistP.Protocol.PrimeGroup
import NistP.Protocol.Compare
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Module

/-!
# Verification with half-size scalars

A check `s G - c A = R` is multiplied by a number `v` for which both `v` and `u = v c mod n` have
half the length of `n`. With a table for `2^h G` beside the one for `G`, the sum then needs half
the doublings. The technique is due to Antipa, Brown, Gallant, Lambert, Struik and Vanstone
("Accelerated verification of ECDSA signatures", SAC 2005); Pornin ("Optimized lattice basis
reduction in dimension 2, and fast Schnorr and EdDSA signature verification", ePrint 2020/454)
made the reduction cheap.
-/
namespace NistP

section Group
variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-- STATUS: In a group of prime exponent `n`, if `v c = u (mod n)`, `t = v s (mod n)` and `v` is
not `0` modulo `n`, then `s G - c K = R` holds exactly if `t G - u K - v R = 0`. -/
theorem halfSize_iff (h : PrimeExponent n A) {c s t u v : ℤ} (hu : v * c ≡ u [ZMOD n])
    (ht : v * s ≡ t [ZMOD n]) (hv : ¬ (n : ℤ) ∣ v) (G K R : A) :
    s • G - c • K = R ↔ t • G - u • K - v • R = 0 := by
  rw [← h.zsmul_congr hu, ← h.zsmul_congr ht, ← sub_eq_zero,
    ← h.zsmul_eq_zero_iff_of_not_dvd hv]
  have : v • (s • G - c • K - R) = (v * s) • G - (v * c) • K - v • R := by module
  rw [this]

/-- STATUS: The same check with the scalar of `G` cut at bit `l` and a second base point `2^l G`:
for `0 < |v| < n` it is equivalent to `t₀ G + t₁ (2^l G) - u K - v R = 0`, where
`t₀ = t mod 2^l`, `t₁ = t div 2^l` and `t = v s mod n`; and `t₀ < 2^l`, `t₁ < 2^k` if
`n ≤ 2^(l+k)`. -/
theorem halfSize_split_iff (h : PrimeExponent n A) {c s u v : ℤ} (hu : v * c ≡ u [ZMOD n])
    (hv0 : v ≠ 0) (hv : |v| < n) (l k : ℕ) (hn : n ≤ 2 ^ (l + k)) (G K R : A) :
    let t := (v * s) % n
    (s • G - c • K = R ↔
      (t % 2 ^ l) • G + (t / 2 ^ l) • ((2 : ℤ) ^ l • G) - u • K - v • R = 0) ∧
    0 ≤ t % 2 ^ l ∧ t % 2 ^ l < 2 ^ l ∧ 0 ≤ t / 2 ^ l ∧ t / 2 ^ l < 2 ^ k := by
  intro t
  have hn0 : (0 : ℤ) < n := by exact_mod_cast h.prime.pos
  have h2 : (0 : ℤ) < 2 ^ l := by positivity
  have ht0 : 0 ≤ t := Int.emod_nonneg _ hn0.ne'
  have ht1 : t < n := Int.emod_lt_of_pos _ hn0
  refine ⟨?_, Int.emod_nonneg _ h2.ne', Int.emod_lt_of_pos _ h2, Int.ediv_nonneg ht0 h2.le, ?_⟩
  · have e : (t % 2 ^ l) • G + (t / 2 ^ l) • ((2 : ℤ) ^ l • G) = t • G := by
      rw [← mul_smul, ← add_smul, mul_comm, Int.emod_add_mul_ediv]
    rw [e]
    exact halfSize_iff h hu (Int.mod_modEq _ _).symm (not_dvd_of_abs_lt hv0 hv) G K R
  · rw [Int.ediv_lt_iff_lt_mul h2, ← pow_add, add_comm]
    have : (n : ℤ) ≤ 2 ^ (l + k) := by exact_mod_cast hn
    omega

-- For a true statement with `R ≠ 0` the sum below is not `0`, so that `Z = 0` can mean "undecided".
/-- STATUS: (Aiming at `R`) Under the conditions of `halfSize_iff`, `s G - c K = R` holds exactly if
`t G - u K - (v - 1) R = R`. -/
theorem halfSize_compare_iff (h : PrimeExponent n A) {c s t u v : ℤ} (hu : v * c ≡ u [ZMOD n])
    (ht : v * s ≡ t [ZMOD n]) (hv : ¬ (n : ℤ) ∣ v) (G K R : A) :
    s • G - c • K = R ↔ t • G - u • K - (v - 1) • R = R := by
  rw [halfSize_iff h hu ht hv, ← sub_eq_zero (b := R)]
  apply iff_of_eq; congr 1; module

/-- STATUS: (Aiming at any point) Whatever is added to the three scalars, the check holds exactly
if the sum is what was added. -/
theorem halfSize_target_iff (h : PrimeExponent n A) {c s t u v : ℤ} (hu : v * c ≡ u [ZMOD n])
    (ht : v * s ≡ t [ZMOD n]) (hv : ¬ (n : ℤ) ∣ v) (G K R : A) (γ α β : ℤ) :
    s • G - c • K = R ↔
      (t + γ) • G + (u + α) • (-K) + (v + β) • (-R) = γ • G + α • (-K) + β • (-R) := by
  rw [halfSize_iff h hu ht hv, ← sub_eq_zero (b := γ • G + α • (-K) + β • (-R))]
  apply iff_of_eq; congr 1; module

/-- STATUS: (Odd scalars and a target at once) If `u` and `v` are not both even, add `1` to the
even one, or to the scalar of `G` if both are odd. Then the scalars of `-K` and `-R` are odd, and
the check holds exactly if the sum is the one point whose scalar was raised. -/
theorem halfSize_odd_target_iff (h : PrimeExponent n A) {c s t u v : ℤ}
    (hu : v * c ≡ u [ZMOD n]) (ht : v * s ≡ t [ZMOD n]) (hv : ¬ (n : ℤ) ∣ v)
    (huv : Odd u ∨ Odd v) (G K R : A) :
    let u' := if Even u then u + 1 else u
    let v' := if Even v then v + 1 else v
    let t' := if Odd u ∧ Odd v then t + 1 else t
    let T := if Even u then -K else if Even v then -R else G
    Odd u' ∧ Odd v' ∧ (s • G - c • K = R ↔ t' • G + u' • (-K) + v' • (-R) = T) := by
  rcases Int.even_or_odd u with h1 | h1 <;> rcases Int.even_or_odd v with h2 | h2
  · exact absurd huv (by simp [h1, h2])
  · have := halfSize_target_iff h hu ht hv G K R 0 1 0
    simpa [h1, h2, Int.not_even_iff_odd.2 h2, Int.not_odd_iff_even.2 h1] using this
  · have := halfSize_target_iff h hu ht hv G K R 0 0 1
    simpa [h1, h2, Int.not_even_iff_odd.2 h1, Int.not_odd_iff_even.2 h2] using this
  · have := halfSize_target_iff h hu ht hv G K R 1 0 0
    simpa [h1, h2, Int.not_even_iff_odd.2 h1, Int.not_even_iff_odd.2 h2] using this

/-- The condition `v ≠ 0` cannot be dropped: with `v = u = t = 0` every statement passes. -/
example (G K R : A) : (0 : ℤ) • G - (0 : ℤ) • K - (0 : ℤ) • R = 0 := by simp

end Group

/-! ## Short pairs exist -/

/-- STATUS: (Thue's lemma) For every `c` and all bounds `U < n` and `V` with
`(U + 1) (V + 1) > n` there are `u`, `v` with `v c = u (mod n)`, `|u| ≤ U` and `0 < v ≤ V`. -/
theorem exists_short_pair {n U V : ℕ} (hU : U < n) (hUV : n < (U + 1) * (V + 1)) (c : ℤ) :
    ∃ u v : ℤ, v * c ≡ u [ZMOD n] ∧ |u| ≤ U ∧ 0 < v ∧ v ≤ V := by
  have : NeZero n := ⟨by omega⟩
  let f : Fin (U + 1) × Fin (V + 1) → ZMod n := fun x => (((x.2 : ℕ) : ℤ) * c - (x.1 : ℕ) : ℤ)
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hUV)
  have hm : ((b : ℕ) : ℤ) * c - (a : ℕ) ≡ ((b' : ℕ) : ℤ) * c - (a' : ℕ) [ZMOD n] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).1 he
  have ha := a.2; have ha' := a'.2; have hb := b.2; have hb' := b'.2
  have hd := hm.dvd
  rcases lt_trichotomy (b : ℕ) b' with hlt | heq | hgt
  · refine ⟨(a' : ℕ) - (a : ℕ), (b' : ℕ) - (b : ℕ), ?_, ?_, by omega, by omega⟩
    · rw [Int.modEq_iff_dvd, ← dvd_neg]; convert hd using 1; ring
    · rw [abs_le]; omega
  · exfalso
    have : (n : ℤ) ∣ ((a : ℕ) : ℤ) - (a' : ℕ) := by convert hd using 1; rw [heq]; ring
    have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; omega)
    exact hne (Prod.ext (Fin.ext (show (a : ℕ) = a' by omega)) (Fin.ext heq))
  · refine ⟨(a : ℕ) - (a' : ℕ), (b : ℕ) - (b' : ℕ), ?_, ?_, by omega, by omega⟩
    · rw [Int.modEq_iff_dvd]; convert hd using 1; ring
    · rw [abs_le]; omega

/-- STATUS: For `n ≥ 2` and every `c` there are `u`, `v` with `v c = u (mod n)`, `v > 0`, both at
most `√n` in size. -/
theorem exists_half_size_pair {n : ℕ} (hn : 2 ≤ n) (c : ℤ) :
    ∃ u v : ℤ, v * c ≡ u [ZMOD n] ∧ |u| ≤ n.sqrt ∧ 0 < v ∧ v ≤ n.sqrt :=
  exists_short_pair (Nat.sqrt_lt_self (by omega)) (Nat.lt_succ_sqrt n) c

/-! ## Pairs of given parity

Recodings into odd digits want `u` and `v` odd. Two lattice vectors `(a, s)`, `(b, t)` of odd
determinant (a basis has determinant `±n`) are independent modulo 2. -/

/-- STATUS: If `a t - b s` is odd, then for any wanted parities `pu`, `pw` every combination
`x (b, t) + y (a, s)` with `x = a pw + s pu` and `y = b pw + t pu` modulo 2 has these parities. -/
theorem parity_of_combination {a s b t pu pw x y : ℤ} (hdet : Odd (a * t - b * s))
    (hx : x ≡ a * pw + s * pu [ZMOD 2]) (hy : y ≡ b * pw + t * pu [ZMOD 2]) :
    x * b + y * a ≡ pu [ZMOD 2] ∧ x * t + y * s ≡ pw [ZMOD 2] := by
  have key : ∀ a s b t pu pw : ZMod 2, a * t - b * s = 1 →
      (a * pw + s * pu) * b + (b * pw + t * pu) * a = pu ∧
      (a * pw + s * pu) * t + (b * pw + t * pu) * s = pw := by decide
  have c2 : ∀ {x y : ℤ}, x ≡ y [ZMOD 2] ↔ (x : ZMod 2) = y :=
    (ZMod.intCast_eq_intCast_iff _ _ 2).symm
  have hd : ((a * t - b * s : ℤ) : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hdet
    have : a * t - b * s ≡ 1 [ZMOD 2] := by rw [hk, Int.modEq_iff_dvd]; exact ⟨-k, by ring⟩
    simpa using c2.1 this
  rw [c2] at hx hy ⊢
  rw [c2]
  push_cast at *
  rw [hx, hy]
  exact key _ _ _ _ _ _ hd

/-- STATUS: If `a t - b s` is odd and the short vector `(b, t)` is not odd in both entries, there
is a parity such that `(a - k b, s - k t)` is odd in both entries for every `k` of that parity. -/
theorem exists_parity_odd_pair {a s b t : ℤ} (hdet : Odd (a * t - b * s))
    (hbt : ¬ (Odd b ∧ Odd t)) :
    ∃ κ : ℤ, (κ = 0 ∨ κ = 1) ∧ ∀ k, k ≡ κ [ZMOD 2] → Odd (a - k * b) ∧ Odd (s - k * t) := by
  have hk : ∀ (k x : ℤ), (k * x) % 2 = (k % 2) * (x % 2) % 2 := fun k x => Int.mul_emod k x 2
  simp only [Int.odd_iff, Int.ModEq] at *
  rw [Int.sub_emod, hk a t, hk b s] at hdet
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
  rcases Int.emod_two_eq_zero_or_one s with hs | hs <;>
  rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
  rcases Int.emod_two_eq_zero_or_one t with ht | ht <;>
  simp only [ha, hs, hb, ht] at hdet hbt <;>
  first
  | (exfalso; revert hdet; decide)
  | (exfalso; revert hbt; decide)
  | (refine ⟨0, .inl rfl, fun k hk0 => ?_⟩
     rw [Int.sub_emod, Int.sub_emod s, hk k b, hk k t, hk0, ha, hs, hb, ht]; decide)
  | (refine ⟨1, .inr rfl, fun k hk0 => ?_⟩
     rw [Int.sub_emod, Int.sub_emod s, hk k b, hk k t, hk0, ha, hs, hb, ht]; decide)

/-- STATUS: (Negative) Short pairs that are odd in both entries need not exist: for `c = 2` every
pair with `v c = u (mod n)` and `u` odd has `|u| + 2 |v| ≥ n`. A verifier that wants odd pairs
needs another way for such `c`. -/
theorem no_short_odd_pair {n : ℕ} {u v : ℤ} (h : v * 2 ≡ u [ZMOD n]) (hu : Odd u) :
    (n : ℤ) ≤ |u| + 2 * |v| := by
  have h0 : u - v * 2 ≠ 0 := by obtain ⟨k, rfl⟩ := hu; omega
  have := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 h.dvd)
  have h3 : |u - v * 2| ≤ |u| + |v * 2| := abs_sub _ _
  rw [abs_mul, abs_two] at h3
  omega

/-! ## The curve: Schnorr and ECDSA -/
namespace Curve
variable (C : Curve)

/-- STATUS: (Schnorr) On the curve, `s G - c K = R` holds exactly if
`(v s mod n) G - u K - v R` is the point at infinity, for any `u`, `v` with `v c = u (mod n)` and
`0 < |v| < n`; and for every `c` there are such `u`, `v` of size at most `√n`. -/
theorem schnorr_halfSize (c : ℤ) :
    (∀ (s u v : ℤ) (K R : C.Point), v * c ≡ u [ZMOD C.n] → v ≠ 0 → |v| < C.n →
      (s • C.G - c • K = R ↔ ((v * s) % C.n) • C.G - u • K - v • R = 0)) ∧
    ∃ u v : ℤ, v * c ≡ u [ZMOD C.n] ∧ v ≠ 0 ∧ |v| < C.n ∧ |u| ≤ C.n.sqrt ∧ |v| ≤ C.n.sqrt := by
  refine ⟨fun s u v K R hu h0 hv => halfSize_iff C.primeExponent hu (Int.mod_modEq _ _).symm
    (not_dvd_of_abs_lt h0 hv) _ _ _, ?_⟩
  obtain ⟨u, v, h1, h2, h3, h4⟩ := exists_half_size_pair C.n_prime.two_le c
  have : C.n.sqrt < C.n := Nat.sqrt_lt_self C.n_prime.one_lt
  exact ⟨u, v, h1, h3.ne', by rw [abs_of_pos h3]; omega, h2, by rwa [abs_of_pos h3]⟩

/-- The last step of ECDSA verification: `X` (which is `u₁ G + u₂ Q`) is finite and its
`x`-coordinate, taken as an integer, is `r` modulo `n`. For `r < n` this is `XModN` of
`NistP.Protocol.Ecdsa` (`xModN_iff_of_isAff`). -/
def XModEq (X : C.Point) (r : ℕ) : Prop := ∃ x y, IsAff X x y ∧ x.val % C.n = r

/-- STATUS: (ECDSA) With `v u₂ = u`, `v u₁ = t (mod n)` and `v ≠ 0 (mod n)`, the check
`x(u₁ G + u₂ Q) mod n = r` holds exactly if some finite point `R` with `x(R) ∈ {r, r + n}` has
`t G + u Q - v R = O`. -/
theorem ecdsa_halfSize_iff {u₁ u₂ t u v : ℤ} (hu : v * u₂ ≡ u [ZMOD C.n])
    (ht : v * u₁ ≡ t [ZMOD C.n]) (hv : ¬ (C.n : ℤ) ∣ v) (Q : C.Point) {r : ℕ} (hr : r < C.n) :
    C.XModEq (u₁ • C.G + u₂ • Q) r ↔
      ∃ R x y, IsAff R x y ∧ (x.val = r ∨ x.val = r + C.n) ∧ t • C.G + u • Q - v • R = 0 := by
  have key : ∀ R : C.Point, u₁ • C.G + u₂ • Q = R ↔ t • C.G + u • Q - v • R = 0 := by
    intro R
    have := halfSize_iff C.primeExponent hu ht hv C.G (-Q) R
    simpa [sub_eq_add_neg] using this
  constructor
  · rintro ⟨x, y, hX, hx⟩
    exact ⟨_, x, y, hX, (mod_n_eq_iff (ZMod.val_lt x) hr).1 hx, (key _).1 rfl⟩
  · rintro ⟨R, x, y, hR, hx, he⟩
    exact ⟨x, y, (key R).2 he ▸ hR, (mod_n_eq_iff (ZMod.val_lt x) hr).2 hx⟩

/-- STATUS: (ECDSA) A square root recovers `R` from its `x` only up to sign. If `R₀` is either
point with that `x`, some point with that `x` satisfies `T - v R = O` exactly if `T - v R₀ = O` or
`T + v R₀ = O`: accepting on one sign is sound, refusing needs both. -/
theorem ecdsa_halfSize_sign {R₀ : C.Point} {x y₀ : C.F} (h₀ : IsAff R₀ x y₀) (T : C.Point)
    (v : ℤ) :
    (∃ R y, IsAff R x y ∧ T - v • R = 0) ↔ T - v • R₀ = 0 ∨ T + v • R₀ = 0 := by
  constructor
  · rintro ⟨R, y, hR, he⟩
    rcases (hR.x_eq_iff h₀).1 rfl with rfl | rfl
    · exact .inl he
    · right; simpa using he
  · rintro (he | he)
    · exact ⟨R₀, y₀, h₀, he⟩
    · exact ⟨-R₀, -y₀, h₀.neg, by simpa using he⟩

-- Replacing `s` by `n - s` turns `X = u₁ G + u₂ Q` into `-X`.
/-- STATUS: (Negative, ECDSA) One sign is not enough: if the check of `r` and the half-size equation
with the recovered point `R₀` hold for `X`, then for `-X` the check of `r` still holds and the
equation with `R₀` fails. -/
theorem ecdsa_one_sign_incomplete {X R₀ : C.Point} {r : ℕ} (hX : C.XModEq X r) {v : ℤ}
    (hv : ¬ (C.n : ℤ) ∣ v) (he : v • X - v • R₀ = 0) :
    C.XModEq (-X) r ∧ v • (-X) - v • R₀ ≠ 0 := by
  obtain ⟨x, y, hX, hx⟩ := hX
  refine ⟨⟨x, -y, hX.neg, hx⟩, fun h' => ?_⟩
  have h2 : (v * 2) • X = 0 := by
    have : (v * 2) • X = (v • X - v • R₀) - (v • (-X) - v • R₀) := by module
    rw [this, he, h', sub_zero]
  rcases C.primeExponent.zsmul_eq_zero_iff.1 h2 with hd | h0
  · rcases (Nat.prime_iff_prime_int.1 C.n_prime).dvd_or_dvd hd with h | h
    · exact hv h
    · have h1 := Int.le_of_dvd (by norm_num) h
      have h2 := C.two_lt_n
      omega
  · exact hX.ne_zero h0

end Curve

/-- An instance in the group `ZMod 101`: `c = 37`, `v = 3`, `u = 10` (`3 · 37 = 111`). -/
example : (5 : ℤ) • (1 : ZMod 101) - (37 : ℤ) • 7 = 49 ↔
    (15 : ℤ) • (1 : ZMod 101) - (10 : ℤ) • 7 - (3 : ℤ) • 49 = 0 :=
  halfSize_iff (primeExponent_zmod 101 (by decide +kernel)) (by decide) (by decide) (by decide) _ _ _

example : (5 : ℤ) • (1 : ZMod 101) - (37 : ℤ) • 7 = 49 := by decide

end NistP
