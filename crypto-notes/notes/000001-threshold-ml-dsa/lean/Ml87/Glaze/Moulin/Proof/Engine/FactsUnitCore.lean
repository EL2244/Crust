import Ml87.Glaze.Moulin.Proof.Engine.FactsDeg
-- A copy of `Moulin.Proof.Engine.FactsUnitCore`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Facts.Short
open Classical Finset Polynomial
variable {K : Type} {n : ℕ}

theorem hom_apply [NeZero n] [CommRing K] (f : R n →+* K) (x : R n) :
    f x = ∑ i ∈ range n, (c x i : K) * f (rt n) ^ i := by
  conv_lhs => rw [← ofCo_c x]
  simp only [ofCo, map_sum, map_pow, zsmul_eq_mul, map_mul, map_intCast]

def evalAt [CommRing K] (n : ℕ) (β : K) (h : β ^ n = -1) : R n →+* K :=
  AdjoinRoot.lift (Int.castRingHom K) β (by simp [cyc, eval₂_add, h])
theorem evalAt_rt [CommRing K] (β : K) (h : β ^ n = -1) : evalAt n β h (rt n) = β := AdjoinRoot.lift_root _

theorem isDomain_eight : IsDomain (R 8) := by
  have h : cyc 8 = cyclotomic (2 ^ (3 + 1)) ℤ := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [cyc, sum_range_succ, add_comm]
  exact AdjoinRoot.isDomain_of_prime (h ▸ (cyclotomic.irreducible (by norm_num)).prime)

theorem eq_zero_of_eval_eight [Field K] {p : ℕ} [CharP K p] (hp : 10321920 < p) {ς : K} (hς : ς ^ 8 = -1) (u : R 8)
    (hs : sizeN u ≤ 2) (h0 : evalAt 8 ς hς u = 0) : u = 0 := by
  by_contra hu
  let M : Matrix (Fin 8) (Fin 8) ℤ := fun i j => c (rt 8 ^ (j : ℕ) * u) i
  have hdet : M.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hz : (∑ j : Fin 8, v j • rt 8 ^ (j : ℕ)) * u = 0 := by
      refine ext fun i hi => ?_
      have := congrFun hMv ⟨i, hi⟩
      rw [c_zero, sum_mul, c_sum]
      simp only [smul_mul_assoc, c_smul]
      simpa only [Matrix.mulVec, dotProduct, M, mul_comm, Pi.zero_apply] using this
    have := isDomain_eight
    refine hv (funext fun j => ?_)
    have h := congrArg (fun x => c x j) ((mul_eq_zero.mp hz).resolve_right hu)
    simp only [c_sum, c_smul, c_zero, c_rt_pow (Fin.isLt _), Fin.val_inj, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_univ, if_true] at h
    exact h
  have hle : |M.det| ≤ 10321920 := by
    have h := Matrix.det_le (A := M) (abv := AbsoluteValue.abs) (x := 2) fun i j => by
      have h := (natAbs_le_sizeN (rt 8 ^ (j : ℕ) * u) i).trans ((sizeN_rt_pow_mul j u).le.trans hs)
      show |c (rt 8 ^ (j : ℕ) * u) i| ≤ 2
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h
    simpa [Nat.factorial] using h
  have hK : ((M.det : ℤ) : K) = 0 := by
    have h := RingHom.map_det (Int.castRingHom K) M
    rw [eq_intCast] at h
    rw [h, ← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun i => ς ^ (i : ℕ), fun h => by simpa using congrFun h 0, funext fun j => ?_⟩
    have h := hom_apply (evalAt 8 ς hς) (rt 8 ^ (j : ℕ) * u)
    rw [map_mul, h0, mul_zero, evalAt_rt, sum_range] at h
    exact (sum_congr rfl fun i _ => mul_comm _ _).trans h.symm
  have h := Int.le_of_dvd (abs_pos.mpr hdet) ((dvd_abs _ _).mpr ((CharP.intCast_eq_zero_iff K p _).mp hK))
  omega

theorem sum_range_mul {A : Type} [AddCommMonoid A] (a b : ℕ) (f : ℕ → A) :
    ∑ i ∈ range (a * b), f i = ∑ m ∈ range a, ∑ e ∈ range b, f (a * e + m) := by
  induction b with
  | zero => simp
  | succ b ih => simp only [Nat.mul_succ, sum_range_add, ih, sum_range_succ, sum_add_distrib]

theorem eq_zero_of_hom [Field K] {p : ℕ} [CharP K p] (hp : p.Prime) (h17 : p % 32 = 17) (hbig : 10321920 < p)
    (f : R 128 →+* K) (y : R 128) (hs : sizeN y ≤ 2) (h0 : f y = 0) : y = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨o, rfl⟩ : ∃ o, p = 16 * (2 * o + 1) + 1 := ⟨p / 32, by omega⟩
  obtain ⟨α, hα⟩ : ∃ α, α = f (rt 128) := ⟨_, rfl⟩
  have hς : (α ^ 16) ^ 8 = -1 := by rw [← pow_mul, hα, ← map_pow, rt_pow_n, map_neg, map_one]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (α ^ 16) ^ (2 * o + 1) := ⟨_, rfl⟩
  have h8 : μ ^ 8 = -1 := by rw [hμ, ← pow_mul, mul_comm, pow_mul, hς, Odd.neg_one_pow ⟨o, rfl⟩]
  have h16 : μ ^ 16 = 1 := by rw [show 16 = 8 * 2 from rfl, pow_mul, h8, neg_one_sq]
  have hne : μ ^ 8 ≠ 1 := fun h => by
    have h2 : ((2 : ℕ) : K) = 0 := by push_cast; linear_combination h8 - h
    have := Nat.le_of_dvd two_pos ((CharP.cast_eq_zero_iff K _ _).mp h2)
    omega
  have hord : orderOf μ = 16 := orderOf_eq_prime_pow (p := 2) (n := 3) hne h16
  have maps (t : ℕ) : ∃ g : R 128 →+* K, g y = 0 ∧ g (rt 128) = α * μ ^ t := by
    induction t with
    | zero => exact ⟨f, h0, by rw [pow_zero, mul_one, hα]⟩
    | succ t ih =>
      obtain ⟨g, hg, hr⟩ := ih
      refine ⟨(frobenius K (16 * (2 * o + 1) + 1)).comp g, by rw [RingHom.comp_apply, hg, map_zero], ?_⟩
      rw [RingHom.comp_apply, hr, frobenius_def, mul_pow, pow_succ α, pow_mul α, ← hμ, ← pow_mul μ, mul_comm t,
        pow_mul μ, pow_succ μ, pow_mul μ, h16, one_pow, one_mul]
      ring
  let part (m : ℕ) : R 8 := ofCo 8 fun e => c y (16 * e + m)
  have hpart (m e : ℕ) (he : e < 8) : c (part m) e = c y (16 * e + m) := by rw [c_ofCo, if_pos he]
  have hsum : (fun m : Fin 16 => α ^ (m : ℕ) * evalAt 8 _ hς (part m)) = 0 := by
    refine Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (f := fun t : Fin 16 => μ ^ (t : ℕ))
      (fun a b h => Fin.ext (pow_injOn_Iio_orderOf (a.isLt.trans_eq hord.symm) (b.isLt.trans_eq hord.symm) h)) fun t => ?_
    obtain ⟨g, hg, hr⟩ := maps t
    rw [hom_apply, hr] at hg
    rw [← hg, (sum_range_mul 16 8 fun i => (c y i : K) * (α * μ ^ (t : ℕ)) ^ i :), sum_range]
    refine sum_congr rfl fun m _ => ?_
    rw [hom_apply, evalAt_rt, mul_sum, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have h1 : (μ ^ (t : ℕ)) ^ (16 * e) = 1 := by
      rw [← pow_mul, show (t : ℕ) * (16 * e) = 16 * (t * e) by ring, pow_mul, h16, one_pow]
    rw [hpart _ _ (mem_range.mp he), mul_pow, pow_add, pow_add, h1, pow_mul]
    ring
  have hα0 : α ≠ 0 := fun h => by simp [h] at hς
  refine ext fun i hi => ?_
  have hm := congrFun hsum ⟨i % 16, Nat.mod_lt _ (by norm_num)⟩
  have hz := eq_zero_of_eval_eight hbig hς (part (i % 16)) (sizeN_le_iff.mpr fun e => by
    rw [c_ofCo]
    split_ifs
    · exact (natAbs_le_sizeN _ _).trans hs
    · simp) ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hα0))
  have h := hpart (i % 16) (i / 16) (by omega)
  rw [hz, c_zero, Nat.div_add_mod] at h
  rw [c_zero, ← h]

theorem unit_core {p : ℕ} (hp : p.Prime) (h17 : p % 32 = 17) (hbig : 10321920 < p) (y : R 128) (hs : sizeN y ≤ 2)
    (h0 : y ≠ 0) : ∃ u : R 128, (p : R 128) ∣ y * u - 1 := by
  by_contra hno
  have hI : Ideal.span {y, (p : R 128)} ≠ ⊤ := fun h => by
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (h ▸ Submodule.mem_top : (1 : R 128) ∈ Ideal.span {y, (p : R 128)})
    exact hno ⟨a, -b, by linear_combination hab⟩
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hI
  let _ : Field (R 128 ⧸ M) := Ideal.Quotient.field M
  have hz (x : R 128) (hx : x ∈ ({y, (p : R 128)} : Set (R 128))) : Ideal.Quotient.mk M x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span hx))
  have hpK : (p : R 128 ⧸ M) = 0 := by rw [← map_natCast (Ideal.Quotient.mk M)]; exact hz _ (by simp)
  have : CharP (R 128 ⧸ M) p := (CharP.charP_iff_prime_eq_zero hp).mpr hpK
  exact h0 (eq_zero_of_hom hp h17 hbig (Ideal.Quotient.mk M) y hs (hz _ (by simp)))
end Moulin.Engine.Facts.Short
