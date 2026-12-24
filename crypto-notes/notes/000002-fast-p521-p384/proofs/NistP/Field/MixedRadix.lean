import NistP.Field.Limbs
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# One ring for every radix modulo `2^N - 1`

Put limb `i` of `L` at bit `e i = ⌈N i / L⌉` and let `f i = L e i - N i`. Then `0 ≤ f i < L`, and the
only correction in a product is a factor 2 where `f i + f j ≥ L`. If `N` and `L` are coprime, limb `i` is
the coefficient of `t^(f i)` in `ℤ[t]/(t^L - 2)`: modulo `2^N - 1`, `t` is `2^m` for `m L ≡ 1 (mod N)`.
So such a mixed radix is a plain radix in another order. (The positions `⌈N i / L⌉` are those of Crandall and
Fagin's irrational-base transform, and of Bernstein's radix `2^25.5` for `2^255 - 19`;
Granger and Scott, ePrint 2014/852, use `t^9 = 2` with `t = 2^58`. The ring is an adapted modular number
system of Bajard, Imbert and Plantard, SAC 2004; Didier, Dosso and Véron, arXiv 1901.11485, give `L = 10`
and the library MPHELL uses `L = 22` for `2^521 - 1`.)
-/
namespace NistP.Limbs
open Finset Polynomial

variable {N L : ℕ}

theorem mixPos_spec (hL : 0 < L) (i : ℕ) : L * mixPos N L i = N * i + mixIdx N L i := by
  have h1 := Nat.div_add_mod (N * i + (L - 1)) L
  have h2 := Nat.mod_lt (N * i + (L - 1)) hL
  unfold mixIdx mixPos; omega

theorem mixIdx_lt (hL : 0 < L) (i : ℕ) : mixIdx N L i < L := by
  have h1 := Nat.div_add_mod (N * i + (L - 1)) L
  unfold mixIdx mixPos; omega

@[simp] theorem mixPos_zero (hL : 0 < L) : mixPos N L 0 = 0 := by
  simp only [mixPos, mul_zero, zero_add]; exact Nat.div_eq_of_lt (by omega)

@[simp] theorem mixPos_top (hL : 0 < L) : mixPos N L L = N := by
  rw [mixPos, mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega), add_zero]

theorem mixPos_mono (i : ℕ) : mixPos N L i ≤ mixPos N L (i + 1) :=
  Nat.div_le_div_right (by rw [mul_add]; omega)

theorem mixPos_succ (i : ℕ) : mixPos N L (i + 1) = mixPos N L i + mixWidth N L i := by
  have := mixPos_mono (N := N) (L := L) i
  unfold mixWidth; omega

/-- Positions and exponents add up, but for one unit of position where `f i + f j ≥ L`. -/
theorem mix_add (hL : 0 < L) (i j : ℕ) :
    let w := if L ≤ mixIdx N L i + mixIdx N L j then 1 else 0
    mixPos N L i + mixPos N L j = mixPos N L ((i + j) % L) + N * ((i + j) / L) + w ∧
    mixIdx N L i + mixIdx N L j = mixIdx N L ((i + j) % L) + L * w := by
  intro w
  have hi := mixPos_spec (N := N) hL i
  have hj := mixPos_spec (N := N) hL j
  have hk := mixPos_spec (N := N) hL ((i + j) % L)
  have li := mixIdx_lt (N := N) hL i
  have lj := mixIdx_lt (N := N) hL j
  have lk := mixIdx_lt (N := N) hL ((i + j) % L)
  have hd := Nat.div_add_mod (i + j) L
  generalize mixPos N L i = ei at *
  generalize mixPos N L j = ej at *
  generalize mixPos N L ((i + j) % L) = ek at *
  generalize hfi : mixIdx N L i = fi at *
  generalize hfj : mixIdx N L j = fj at *
  generalize mixIdx N L ((i + j) % L) = fk at *
  generalize (i + j) / L = q at *
  generalize (i + j) % L = k at *
  have key : (L : ℤ) * (ei + ej - ek - N * q) = fi + fj - fk := by
    zify at hi hj hk hd
    linear_combination hi + hj - hk - (N : ℤ) * hd
  obtain ⟨d, hdd⟩ : ∃ d : ℤ, d = ei + ej - ek - N * q := ⟨_, rfl⟩
  rw [← hdd] at key
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have h0 : 0 ≤ d := by
    by_contra h
    have : (L : ℤ) * d ≤ L * (-1) := mul_le_mul_of_nonneg_left (by omega) hL'.le
    omega
  have h1 : d ≤ 1 := by
    by_contra h
    have : (L : ℤ) * 2 ≤ L * d := mul_le_mul_of_nonneg_left (by omega) hL'.le
    omega
  have hNq : ((N * q : ℕ) : ℤ) = N * q := by push_cast; rfl
  simp only [w]
  rcases (by omega : d = 0 ∨ d = 1) with h | h <;> rw [h] at key hdd <;> split_ifs <;> omega

theorem sub_add_mod {i k : ℕ} (hi : i < L) (hk : k < L) : (i + (k + L - i) % L) % L = k := by
  rw [Nat.add_mod_mod, show i + (k + L - i) = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

theorem add_sub_mod {i j : ℕ} (hi : i < L) (hj : j < L) : ((i + j) % L + L - i) % L = j := by
  rcases lt_or_ge (i + j) L with h | h
  · rw [Nat.mod_eq_of_lt h, show i + j + L - i = j + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : i + j - L < L),
      show i + j - L + L - i = j by omega, Nat.mod_eq_of_lt hj]

/-- A cyclic product is right for any weights `u` that multiply as the factors `c` say. -/
theorem cyclic_mul {R : Type*} [CommRing R] (c : ℕ → ℕ → R) (u a b : ℕ → R)
    (h : ∀ i < L, ∀ j < L, u i * u j = c i j * u ((i + j) % L)) :
    ∑ k ∈ range L, (∑ i ∈ range L, c i ((k + L - i) % L) * (a i * b ((k + L - i) % L))) * u k
      = (∑ i ∈ range L, a i * u i) * ∑ j ∈ range L, b j * u j := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm, sum_comm (f := fun j i => a i * u i * (b j * u j))]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have hL : 0 < L := by omega
  refine sum_nbij' (fun k => (k + L - i) % L) (fun j => (i + j) % L)
    (fun k _ => mem_range.2 (Nat.mod_lt _ hL)) (fun k _ => mem_range.2 (Nat.mod_lt _ hL))
    (fun k hk => sub_add_mod hi (mem_range.1 hk)) (fun j hj => add_sub_mod hi (mem_range.1 hj))
    fun k hk => ?_
  have := h i hi _ (Nat.mod_lt (k + L - i) hL)
  rw [sub_add_mod hi (mem_range.1 hk)] at this
  linear_combination (-(a i * b ((k + L - i) % L))) * this

theorem mixMul_weights {R : Type*} [CommRing R] (u : ℕ → R) (a b : ℕ → ℤ)
    (h : ∀ i < L, ∀ j < L, u i * u j = (mixWrap N L i j : R) * u ((i + j) % L)) :
    ∑ k ∈ range L, (mixMul N L a b k : R) * u k
      = (∑ i ∈ range L, (a i : R) * u i) * ∑ j ∈ range L, (b j : R) * u j := by
  rw [← cyclic_mul (fun i j => (mixWrap N L i j : R)) u _ _ h]
  simp only [mixMul, sumTo_eq]; push_cast; rfl

/-- In any ring with `t^L = 2`, `mixMul` is the product of the elements `∑ a i t^(f i)`. -/
theorem mixMul_ring {R : Type*} [CommRing R] {t : R} (ht : t ^ L = 2) (a b : ℕ → ℤ) :
    ∑ k ∈ range L, (mixMul N L a b k : R) * t ^ mixIdx N L k
      = (∑ i ∈ range L, (a i : R) * t ^ mixIdx N L i) * ∑ j ∈ range L, (b j : R) * t ^ mixIdx N L j :=
  mixMul_weights _ a b fun i hi j _ => by
    rw [← pow_add, (mix_add (by omega) i j).2, pow_add, pow_mul, ht, mixWrap]
    split_ifs <;> simp [mul_comm]

theorem two_pow_zmod (N : ℕ) : (2 : ZMod (2 ^ N - 1)) ^ N = 1 := by
  have h : ((2 ^ N - 1 : ℕ) : ZMod (2 ^ N - 1)) = 0 := ZMod.natCast_self _
  rw [Nat.cast_sub Nat.one_le_two_pow] at h
  push_cast at h
  exact sub_eq_zero.1 h

theorem modEq_iff_zmod (N : ℕ) (x y : ℤ) :
    x ≡ y [ZMOD 2 ^ N - 1] ↔ (x : ZMod (2 ^ N - 1)) = y := by
  rw [ZMod.intCast_eq_intCast_iff, Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl

/-- STATUS: For any `N` and any number `L` of limbs at bits `⌈N i / L⌉`, the cyclic product with the
factor 2 exactly where `f i + f j ≥ L` is the product modulo `2^N - 1`. -/
theorem mixVal_mixMul (a b : ℕ → ℤ) :
    mixVal N L (mixMul N L a b) ≡ mixVal N L a * mixVal N L b [ZMOD 2 ^ N - 1] := by
  rw [modEq_iff_zmod]
  simp only [mixVal, valAt_eq]
  push_cast
  refine mixMul_weights (fun i => 2 ^ mixPos N L i) a b fun i hi j _ => ?_
  rw [← pow_add, (mix_add (by omega) i j).1, pow_add, pow_add, pow_mul, two_pow_zmod, mixWrap]
  split_ifs <;> simp [mul_comm]

/-- Where `2^N = 1` and `m L ≡ 1 (mod N)`, `t = 2^m` has `t^L = 2` and `t^(f i) = 2^(e i)`. -/
theorem root_of_two {R : Type*} [CommRing R] (h2 : (2 : R) ^ N = 1) (hL : 0 < L) {m : ℕ}
    (hm : m * L ≡ 1 [MOD N]) :
    ((2 : R) ^ m) ^ L = 2 ∧ ∀ i, ((2 : R) ^ m) ^ mixIdx N L i = 2 ^ mixPos N L i := by
  have hp : ∀ x y : ℕ, x ≡ y [MOD N] → (2 : R) ^ x = 2 ^ y := fun x y h => by
    rw [← Nat.div_add_mod x N, ← Nat.div_add_mod y N, pow_add, pow_add, pow_mul, pow_mul, h2,
      one_pow, one_pow, show x % N = y % N from h]
  refine ⟨by rw [← pow_mul, hp _ _ hm, pow_one], fun i => ?_⟩
  rw [← pow_mul]
  apply hp
  have h1 : m * mixIdx N L i ≡ m * (L * mixPos N L i) [MOD N] := by
    rw [mixPos_spec hL]
    exact (Nat.ModEq.mul_left m (by simp [Nat.ModEq])).symm
  refine h1.trans ?_
  rw [← mul_assoc]
  simpa using hm.mul_right (mixPos N L i)

/-- If `N` and `L` are coprime, the exponents `f 0 .. f (L - 1)` are distinct. -/
theorem mixIdx_injOn (hc : N.Coprime L) {i j : ℕ} (hi : i < L) (hj : j < L)
    (h : mixIdx N L i = mixIdx N L j) : i = j := by
  have hL : 0 < L := by omega
  have h1 : N * i + mixIdx N L j ≡ N * j + mixIdx N L j [MOD L] := by
    rw [← mixPos_spec hL j, ← h, ← mixPos_spec hL i]; simp [Nat.ModEq]
  have h2 := Nat.ModEq.cancel_left_of_coprime hc.symm (Nat.ModEq.add_right_cancel' _ h1)
  exact Nat.ModEq.eq_of_lt_of_lt h2 hi hj

/-- The exponents as a permutation of `0 .. L - 1`. -/
noncomputable def mixPerm (hc : N.Coprime L) : Fin L ≃ Fin L :=
  Equiv.ofBijective (fun i => ⟨mixIdx N L i, mixIdx_lt i.pos i⟩)
    (Finite.injective_iff_bijective.1 fun i j h =>
      Fin.ext (mixIdx_injOn hc i.2 j.2 (congrArg Fin.val h)))

/-- STATUS: For coprime `N` and `L`, with the limbs stored in the order of the exponents `f i`, the mixed-radix product is the
plain product in `ℤ[t]/(t^L - 2)`. -/
theorem wrapMul_eq_mixMul (hc : N.Coprime L) {a b a' b' : ℕ → ℤ}
    (ha : ∀ i < L, a' (mixIdx N L i) = a i) (hb : ∀ i < L, b' (mixIdx N L i) = b i)
    {k : ℕ} (hk : k < L) : wrapMul 2 L a' b' (mixIdx N L k) = mixMul N L a b k := by
  have hL : 0 < L := by omega
  rw [wrapMul, mixMul, sumTo_eq, sumTo_eq, sum_range, sum_range, ← (mixPerm hc).sum_comp]
  refine Fintype.sum_congr _ _ fun i => ?_
  have e : ((mixPerm hc i : Fin L) : ℕ) = mixIdx N L i := rfl
  have h := (mix_add (N := N) hL i ((k + L - i) % L)).2
  have l1 := mixIdx_lt (N := N) hL i
  have l2 := mixIdx_lt (N := N) hL ((k + L - i) % L)
  rw [sub_add_mod i.2 hk] at h
  rw [e, ha i i.2, ← hb _ (Nat.mod_lt (k + L - i) hL), mixWrap]
  have l3 := mixIdx_lt (N := N) hL k
  by_cases hw : L ≤ mixIdx N L i + mixIdx N L ((k + L - i) % L)
  · rw [ite_eq_left hw] at h ⊢
    rw [ite_eq_right (by omega), show mixIdx N L k + L - mixIdx N L i = mixIdx N L ((k + L - i) % L) by omega]
  · rw [ite_eq_right hw] at h ⊢
    rw [ite_eq_left (by omega), show mixIdx N L k - mixIdx N L i = mixIdx N L ((k + L - i) % L) by omega,
      one_mul]

/-- A vector of `L` limbs as a function on all indices. -/
def ext0 (a : Fin L → ℤ) (i : ℕ) : ℤ := if h : i < L then a ⟨i, h⟩ else 0

/-- STATUS: If `N` and `L` are coprime (521 is prime), the limb vectors at bits `⌈N i / L⌉` with the
product `mixMul` are the ring `ℤ[t]/(t^L - 2)`, and the value of a vector modulo `2^N - 1` is a
ring homomorphism from it. -/
theorem mixed_radix_ring (hL : 0 < L) (hc : N.Coprime L) :
    ∃ (φ : (Fin L → ℤ) ≃+ AdjoinRoot (X ^ L - C 2 : ℤ[X]))
      (π : AdjoinRoot (X ^ L - C 2 : ℤ[X]) →+* ZMod (2 ^ N - 1)),
      (∀ a, φ a = ∑ i : Fin L, (a i : AdjoinRoot _) * AdjoinRoot.root _ ^ mixIdx N L i) ∧
      (∀ a b, φ (fun k => mixMul N L (ext0 a) (ext0 b) k) = φ a * φ b) ∧
      (∀ a, π (φ a) = mixVal N L (ext0 a)) := by
  have hmon : (X ^ L - C 2 : ℤ[X]).Monic := monic_X_pow_sub_C 2 hL.ne'
  have hdeg : (X ^ L - C 2 : ℤ[X]).natDegree = L := natDegree_X_pow_sub_C
  let pb := AdjoinRoot.powerBasis' hmon
  let B : Module.Basis (Fin L) ℤ (AdjoinRoot (X ^ L - C 2 : ℤ[X])) :=
    (pb.basis.reindex (finCongr hdeg)).reindex (mixPerm hc).symm
  have hB : ∀ i, B i = AdjoinRoot.root _ ^ mixIdx N L i := fun i => by
    simp only [B, Module.Basis.reindex_apply, Equiv.symm_symm, pb.basis_eq_pow]; rfl
  have hroot : AdjoinRoot.root (X ^ L - C 2 : ℤ[X]) ^ L = 2 := by
    have := AdjoinRoot.eval₂_root (X ^ L - C 2 : ℤ[X])
    simpa [sub_eq_zero] using this
  obtain ⟨m, hm⟩ : ∃ m, m * L ≡ 1 [MOD N] := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨1, by simpa [Nat.ModEq] using hc⟩
    · have := Nat.ModEq.pow_totient hc.symm
      refine ⟨L ^ (N.totient - 1), ?_⟩
      rwa [← pow_succ, Nat.sub_add_cancel (Nat.totient_pos.2 hN)]
  obtain ⟨h1, h2⟩ := root_of_two (two_pow_zmod N) hL hm
  have hφ : ∀ a : Fin L → ℤ, B.equivFun.symm a
      = ∑ i : Fin L, (a i : AdjoinRoot _) * AdjoinRoot.root _ ^ mixIdx N L i := fun a => by
    simp only [Module.Basis.equivFun_symm_apply, hB, zsmul_eq_mul]
  refine ⟨B.equivFun.symm.toAddEquiv,
    AdjoinRoot.lift (Int.castRingHom _) (2 ^ m) (by simp [h1]), hφ, fun a b => ?_, fun a => ?_⟩
  · have := mixMul_ring (N := N) hroot (ext0 a) (ext0 b)
    simp only [sum_range] at this
    simp only [LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply, hφ, this]
    simp [ext0]
  · simp only [LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply, hφ, map_sum, map_mul,
      map_pow, AdjoinRoot.lift_root, h2, map_intCast, mixVal, valAt_eq, sum_range]
    simp [ext0]

/-! ## The instances for `2^521 - 1` -/

/-- STATUS: Nine limbs for `2^521 - 1` stand at `58 i` (the top one has 57 bits), eighteen at `29 i`;
their exponents are in order, `f i = i`. -/
theorem mix521_9_18 :
    (∀ i < 9, mixPos 521 9 i = 58 * i ∧ mixIdx 521 9 i = i) ∧ mixWidth 521 9 8 = 57 ∧
    (∀ i < 18, mixPos 521 18 i = 29 * i ∧ mixIdx 521 18 i = i) ∧ mixWidth 521 18 17 = 28 := by
  decide

/-- STATUS: Eleven limbs for `2^521 - 1` have 47 or 48 bits and `f i = 7 i mod 11`; twelve have 43 or
44 bits and `f i = 7 i mod 12`; 379 and 304 are the inverses of 11 and 12 modulo 521, so `t` is `2^379` and
`2^304` (`root_379_304`). -/
theorem mix521_11_12 :
    (List.range 11).map (mixWidth 521 11) = [48, 47, 48, 47, 47, 48, 47, 47, 48, 47, 47] ∧
    (∀ i < 11, mixIdx 521 11 i = 7 * i % 11) ∧
    (List.range 12).map (mixWidth 521 12) = [44, 43, 44, 43, 44, 43, 43, 44, 43, 44, 43, 43] ∧
    (∀ i < 12, mixIdx 521 12 i = 7 * i % 12) ∧
    379 * 11 ≡ 1 [MOD 521] ∧ 304 * 12 ≡ 1 [MOD 521] := by
  decide

/-- The statement is not empty: a product modulo `2^7 - 1` in three limbs of 3, 2 and 2 bits. -/
example : mixVal 7 3 (mixMul 7 3 (ofList [5, 3, 2]) (ofList [7, 1, 3])) % 127
    = (5 + 3 * 8 + 2 * 32) * (7 + 1 * 8 + 3 * 32) % 127 := by decide

end NistP.Limbs
