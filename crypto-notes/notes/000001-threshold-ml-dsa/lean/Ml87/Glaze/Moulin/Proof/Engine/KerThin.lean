import Ml87.Glaze.Moulin.Proof.Engine.FactsPrime
import Ml87.Glaze.Moulin.Proof.Engine.KerRing
-- A copy of `Moulin.Proof.Engine.KerThin`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Ker
open Classical Finset Module

theorem Z_pow_add_mul (a b : ℕ) : Z ^ (a + 32768 * b) = Z ^ a := by
  rw [pow_add, pow_mul, Z_pow_32768, one_pow, mul_one]
def turn : O →+* O := AdjoinRoot.lift (Int.castRingHom O) (Z ^ 2049) (by
  have h (n : ℕ) (y : O) : (cyc n).eval₂ (Int.castRingHom O) y = y ^ n + 1 := by simp [cyc]
  rw [h, pow_right_comm, Z_pow_16384, Odd.neg_one_pow (show Odd 2049 from ⟨1024, rfl⟩), neg_add_cancel])
theorem turn_Z : turn Z = Z ^ 2049 := AdjoinRoot.lift_root _
theorem turn_In {y : O} (hy : In 16 y) : turn y = y := by
  rw [← (hy : strand 16 0 y = y), strand, poly, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_pow, turn_Z, ← pow_mul, show 2049 * (16 * i) = 16 * i + 32768 * i by ring, Z_pow_add_mul]
theorem turn_mem_sup (I : Ideal O) {p k : ℕ} (hp : p.Prime) (hk : p ^ k % 32768 = 2049) {x : O} (hx : x ∈ I) :
    turn x ∈ I ⊔ Ideal.span {(p : O)} := by
  set J := I ⊔ Ideal.span {(p : O)}
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  rcases subsingleton_or_nontrivial (O ⧸ J) with _ | _
  · exact Subsingleton.elim _ _
  have : CharP (O ⧸ J) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have : ExpChar (O ⧸ J) p := .prime hp
  have e : (Ideal.Quotient.mk J).comp turn = (iterateFrobenius (O ⧸ J) p k).comp (Ideal.Quotient.mk J) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext_int _ _) ?_
    change Ideal.Quotient.mk J (turn Z) = iterateFrobenius (O ⧸ J) p k (Ideal.Quotient.mk J Z)
    rw [iterateFrobenius_def, ← map_pow, turn_Z, ← Nat.mod_add_div (p ^ k) 32768, hk, Z_pow_add_mul]
  have h0 : Ideal.Quotient.mk J x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left hx)
  simpa only [RingHom.comp_apply, h0, map_zero] using RingHom.congr_fun e x
theorem mem_of_coprime (I : Ideal O) {a b : ℕ} (h : a.Coprime b) {y : O} (ha : a * y ∈ I) (hb : b * y ∈ I) : y ∈ I := by
  obtain ⟨u, v, e⟩ := h.cast (R := O)
  have : y = u * (a * y) + v * (b * y) := by linear_combination (-y) * e
  exact this ▸ I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)
theorem mul_mem_of_sup (I : Ideal O) {a b y : O} (h : a * b ∈ I) (hy : y ∈ I ⊔ Ideal.span {a}) : b * y ∈ I := by
  obtain ⟨i, hi, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  have : b * (i + c * a) = b * i + c * (a * b) := by ring
  exact this ▸ I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_left _ h)
theorem turn_mem (I : Ideal O) (hQ : (Q0 : O) ∈ I) {x : O} (hx : x ∈ I) : turn x ∈ I := by
  rw [Nat.cast_mul] at hQ
  exact mem_of_coprime I ((Nat.coprime_primes prime_π1 prime_π2).2 (by decide))
    (mul_mem_of_sup I (mul_comm (π1 : O) _ ▸ hQ) (turn_mem_sup I (k := 384) prime_π2 (by decide +kernel) hx))
    (mul_mem_of_sup I hQ (turn_mem_sup I (k := 1920) prime_π1 (by decide +kernel) hx))
theorem turn_iterate (r i : ℕ) {y : O} (hy : In 16 y) : turn^[r] (Z ^ i * y) = (Z ^ 2048) ^ (i * r) * (Z ^ i * y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, map_mul, map_pow, turn_In (In_Z_pow (by decide) (by decide)),
      turn_In hy, map_pow, turn_Z, show 2049 = 2048 + 1 from rfl, pow_succ Z 2048, mul_pow, Nat.mul_succ, pow_add]
    generalize Z ^ 2048 = ζ
    ring
theorem sum_pow (e : ℕ) : ∑ r ∈ range 16, ((Z ^ 2048) ^ e) ^ r = if 16 ∣ e then 16 else 0 := by
  have h8 : (Z ^ 2048) ^ 2 ^ 3 = -1 := by rw [← pow_mul]; exact Z_pow_16384
  have h16 : (Z ^ 2048) ^ 2 ^ (3 + 1) = 1 := by rw [← pow_mul]; exact Z_pow_32768
  have h1 : (-1 : O) ≠ 1 := fun h => by simpa [co_neg, co_one] using congrArg (co · 0) h
  have ho : orderOf (Z ^ 2048) = 16 := orderOf_eq_prime_pow (p := 2) (h8 ▸ h1) h16
  generalize Z ^ 2048 = ζ at ho
  have hiff : 16 ∣ e ↔ ζ ^ e = 1 := ho ▸ orderOf_dvd_iff_pow_eq_one
  split_ifs with h
  · simp [hiff.1 h]
  · have := isDomain_O
    refine (mul_eq_zero.1 ((geom_sum_mul _ _).trans ?_)).resolve_right (sub_ne_zero.2 (mt hiff.2 h))
    rw [pow_right_comm, ← ho, pow_orderOf_eq_one, one_pow, sub_self]
theorem strand_mem (I : Ideal O) (hQ : (Q0 : O) ∈ I) {x : O} (hx : x ∈ I) {j : ℕ} (hj : j < 16) : strand 16 j x ∈ I := by
  have hd : 16 ∣ 16384 := by decide
  have hr (r : ℕ) : turn^[r] x ∈ I := by
    induction r with
    | zero => exact hx
    | succ r ih => rw [Function.iterate_succ_apply']; exact turn_mem I hQ ih
  have hs (r : ℕ) : turn^[r] x = ∑ i ∈ range 16, (Z ^ 2048) ^ (i * r) * (Z ^ i * strand 16 i x) := by
    conv_lhs => rw [← sum_strand hd x, ← RingHom.coe_pow, map_sum, RingHom.coe_pow]
    exact sum_congr rfl fun i _ => turn_iterate r i (In_strand hd i x)
  have key : ∑ r ∈ range 16, (Z ^ 2048) ^ ((16 - j) * r) * turn^[r] x = (16 : ℕ) * (Z ^ j * strand 16 j x) := by
    have inner (i : ℕ) (w : O) : ∑ r ∈ range 16, (Z ^ 2048) ^ ((16 - j) * r) * ((Z ^ 2048) ^ (i * r) * w) =
        (if 16 ∣ 16 - j + i then 16 else 0) * w := by
      rw [← sum_pow, sum_mul]
      exact sum_congr rfl fun r _ => by rw [← mul_assoc, ← pow_add, ← add_mul, pow_mul (Z ^ 2048)]
    simp only [hs, mul_sum]
    rw [sum_comm, sum_eq_single_of_mem j (mem_range.2 hj) fun i hi hij => ?_, inner, if_pos (by omega), Nat.cast_ofNat]
    rw [inner, if_neg (by have := mem_range.1 hi; omega), zero_mul]
  have h16 : (16 : ℕ) * (Z ^ j * strand 16 j x) ∈ I := key ▸ I.sum_mem fun r _ => I.mul_mem_left _ (hr r)
  have hZ := I.mul_mem_left (Z ^ (32768 - j)) (mem_of_coprime I (b := Q0) (by norm_num) h16 (I.mul_mem_right _ hQ))
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), Z_pow_32768, one_mul] at hZ
theorem sqLen_le (hd : 16 ∣ 16384) {x : sub hd} {m : ℕ} (h : Box (basis hd) m x) :
    sqLen (basis hd) x ≤ ((32 * m : ℕ) : ℤ) ^ 2 := by
  refine (sum_le_card_nsmul _ _ ((m : ℤ) ^ 2) fun i _ => ?_).trans_eq ?_
  · rw [← Int.natAbs_sq]; exact pow_le_pow_left₀ (Int.natCast_nonneg _) (Int.ofNat_le.2 (h i)) 2
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
theorem thin_sixteen (hd : 16 ∣ 16384) (N : ℕ) : Thin (basis hd) N 32 :=
  fun _ _ x hx h0 _ hm => ⟨x, hx, h0, sqLen_le hd hm⟩
theorem thin_one (hd : 1 ∣ 16384) : Thin (basis hd) Q0 32 := by
  intro I hQ x hx h0 m hm
  have h16 : 16 ∣ 16384 := by decide
  let e : O →+* sub hd := (RingHom.id O).codRestrict _ fun y => (In_iff hd).2 fun i hi => absurd (one_dvd i) hi
  have he (y : O) : (e y : O) = y := rfl
  have hx' : (x : O) ∈ I.comap e := by rwa [Ideal.mem_comap, show e x = x from Subtype.ext (he _)]
  obtain ⟨j, hj, hne⟩ : ∃ j < 16, strand 16 j (x : O) ≠ 0 := by
    by_contra! h
    refine h0 (Subtype.ext ?_)
    rw [← sum_strand h16 x]
    exact sum_eq_zero fun j hj => by rw [h j (mem_range.1 hj), mul_zero]
  refine ⟨e (strand 16 j x), strand_mem (I.comap e) (by rwa [Ideal.mem_comap, map_natCast]) hx' hj,
    fun h => hne (by rw [← he (strand 16 j x), h, Subring.coe_zero]), ?_⟩
  rw [sqLen_eq, he]
  have hl (y : O) (hy : In 16 y) (hs : size y ≤ m) : lenSq y ≤ ((32 * m : ℕ) : ℤ) ^ 2 :=
    (sqLen_eq h16 ⟨y, hy⟩).ge.trans (sqLen_le h16 ((box_iff h16 ⟨y, hy⟩).2 hs))
  refine hl _ (In_strand h16 j x) (size_le_iff.2 fun i => ?_)
  rw [co_strand h16]
  split_ifs
  · exact size_le_iff.1 ((box_iff hd x).1 hm) _
  · exact Nat.zero_le _
end Moulin.Engine.Ker
