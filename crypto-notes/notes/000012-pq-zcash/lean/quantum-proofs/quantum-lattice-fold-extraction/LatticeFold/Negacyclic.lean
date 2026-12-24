import LatticeFold.Roots
/-! The ring ℤ[X]/(X^d + 1) for d a power of two, and its two slots modulo a prime that is 5 modulo 8. -/
open Finset Real Polynomial
noncomputable section
namespace LatticeFold
open Classical

theorem map_mk {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (f : K[X]) (g : L[X]) (d : g ∣ f.map φ) (x : K[X]) :
    AdjoinRoot.map φ f g d (AdjoinRoot.mk f x) = AdjoinRoot.mk g (x.map φ) :=
  RingHom.congr_fun (f := (AdjoinRoot.map φ f g d).comp (AdjoinRoot.mk f)) (g := (AdjoinRoot.mk g).comp (mapRingHom φ))
    (by ext <;> simp) x
/-- K[X]/(X^(2h) + 1). -/
abbrev Neg (K : Type) [CommRing K] (h : ℕ) := AdjoinRoot (X ^ (2 * h) + 1 : K[X])
theorem neg_monic (K : Type) [CommRing K] {h : ℕ} (h0 : 0 < h) : (X ^ (2 * h) + 1 : K[X]).Monic :=
  monic_X_pow_add_C 1 (by omega)
theorem neg_cyc (K : Type) [CommRing K] (a : ℕ) : cyclotomic (2 ^ (a + 2)) K = X ^ (2 * 2 ^ a) + 1 := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]; simp [sum_range_succ, pow_succ', add_comm]
/-- The basis of powers of X. -/
def negBasis {h : ℕ} (h0 : 0 < h) : Module.Basis (Fin (2 * h)) ℤ (Neg ℤ h) :=
  (AdjoinRoot.powerBasis' (neg_monic ℤ h0)).basis.reindex (finCongr (natDegree_X_pow_add_C (r := 1)))
theorem negBasis_eq {h : ℕ} (h0 : 0 < h) (i : Fin (2 * h)) : negBasis h0 i = AdjoinRoot.root _ ^ (i : ℕ) := by
  simp [negBasis]; rfl
/-- The roots of X^(2h) + 1 in the upper half-plane. -/
def om (h k : ℕ) : ℂ := Complex.exp (((2 * k + 1) * (π / (2 * h)) : ℝ) * Complex.I)
theorem om_prim (a k : ℕ) : IsPrimitiveRoot (om (2 ^ a) k) (2 ^ (a + 2)) := by
  convert Complex.isPrimitiveRoot_exp_of_coprime (2 * k + 1) (2 ^ (a + 2)) (by positivity)
    (Nat.Coprime.pow_right _ (Odd.coprime_two_right ⟨k, rfl⟩)) using 1
  rw [om]; congr 1; push_cast; field_simp; ring
theorem om_root (a k : ℕ) : eval₂ (Int.castRingHom ℂ) (om (2 ^ a) k) (X ^ (2 * 2 ^ a) + 1) = 0 := by
  rw [← neg_cyc, cyclotomic_eq_minpoly (om_prim a k) (by positivity)]
  exact minpoly.aeval ℤ _
theorem om_gram {h : ℕ} (h0 : 0 < h) (i j : Fin (2 * h)) :
    ∑ k : Fin h, (om h k ^ (i : ℕ) * (starRingEnd ℂ) (om h k ^ (j : ℕ))).re = if i = j then (h : ℝ) else 0 := by
  have hp : (0 : ℝ) < h := by exact_mod_cast h0
  set x : ℝ := ((i : ℝ) - j) * (π / (2 * h)) with hx
  have e : ∀ k : ℕ, (om h k ^ (i : ℕ) * (starRingEnd ℂ) (om h k ^ (j : ℕ))).re = cos ((2 * k + 1) * x) := fun k => by
    rw [om, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_add,
      ← Complex.exp_ofReal_mul_I_re]
    congr 2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, hx]; push_cast; ring
  simp only [e]
  split_ifs with c
  · simp [hx, c]
  · have t : ∀ n : ℕ, 2 * sin x * ∑ k ∈ range n, cos ((2 * k + 1) * x) = sin (2 * n * x) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, mul_add, ih, show 2 * ((n + 1 : ℕ) : ℝ) * x = (2 * n + 1) * x + x by push_cast; ring,
          show 2 * (n : ℝ) * x = (2 * n + 1) * x - x by ring, sin_add, sin_sub]; ring
    have t := t h
    rw [show 2 * (h : ℝ) * x = (((i : ℤ) - j : ℤ) : ℝ) * π by rw [hx]; push_cast; field_simp, sin_int_mul_pi] at t
    rw [Fin.sum_univ_eq_sum_range (fun k => cos ((2 * k + 1) * x))]
    refine (mul_eq_zero.1 t).resolve_left (mul_ne_zero two_ne_zero fun z => ?_)
    have a : (i : ℝ) < 2 * h := by exact_mod_cast i.2
    have b : (j : ℝ) < 2 * h := by exact_mod_cast j.2
    have q : π = 2 * h * (π / (2 * h)) := by field_simp
    have q0 : 0 < π / (2 * h) := by positivity
    have i0 : (0 : ℝ) ≤ i := by positivity
    have j0 : (0 : ℝ) ≤ j := by positivity
    rw [sin_eq_zero_iff_of_lt_of_lt (by rw [hx]; nlinarith) (by rw [hx]; nlinarith), hx] at z
    exact c (Fin.ext (by exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right q0.ne')))

/-- ℤ[X]/(X^d + 1) with d = 2^(a+1), given the split of its quotient by p into f fields of size Q. -/
def negacyclic (p a f Q : ℕ) (p0 : 0 < p) (F : Fin f → Type) [∀ s, Field (F s)] [∀ s, Fintype (F s)]
    (card : ∀ s, Fintype.card (F s) = Q) (e : Neg (ZMod p) (2 ^ a) ≃+* ∀ s, F s) :
    Cyc (Neg ℤ (2 ^ a)) (Neg (ZMod p) (2 ^ a)) p (2 ^ a) f Q where
  h0 := by positivity
  p0 := p0
  b := negBasis (by positivity)
  ζ k := AdjoinRoot.lift _ _ (om_root a k)
  parseval x := by
    have := of_gram _ (om_gram (h := 2 ^ a) (by positivity)) fun i => ((negBasis (by positivity)).repr x i : ℝ)
    rw [eq_div_iff (by positivity), mul_comm, ← this]
    refine sum_congr rfl fun k _ => ?_
    conv_rhs => rw [← (negBasis (h := 2 ^ a) (by positivity)).sum_repr x]
    simp [negBasis_eq]
  unit k i := by rw [negBasis_eq, map_pow, AdjoinRoot.lift_root, norm_pow, om, Complex.norm_exp_ofReal_mul_I, one_pow]
  nz k x z := by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.mk_eq_zero, ← neg_cyc, cyclotomic_eq_minpoly (om_prim a k) (by positivity)]
    exact minpoly.isIntegrallyClosed_dvd ((om_prim a k).isIntegral (by positivity)) z
  red := AdjoinRoot.map (Int.castRingHom (ZMod p)) _ _ (by simp)
  surj y := by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    obtain ⟨g, rfl⟩ := map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) g
    exact ⟨AdjoinRoot.mk _ g, map_mk ..⟩
  ker x := by
    constructor
    · obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [map_mk, AdjoinRoot.mk_eq_zero]
      rintro ⟨w, e⟩
      obtain ⟨w, rfl⟩ := map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) w
      obtain ⟨y, hy⟩ : C (p : ℤ) ∣ g - (X ^ (2 * 2 ^ a) + 1) * w := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have : (g - (X ^ (2 * 2 ^ a) + 1) * w).map (Int.castRingHom (ZMod p)) = 0 := by simp [e]
        exact (coeff_map _ i).symm.trans (congrArg (coeff · i) this)
      refine ⟨AdjoinRoot.mk _ y, ?_⟩
      rw [sub_eq_iff_eq_add.1 hy, map_add, map_mul, map_mul, AdjoinRoot.mk_self]; simp
    · rintro ⟨y, rfl⟩
      rw [map_mul, map_natCast, ← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero, zero_mul]
  F := F
  card := card
  e := e

section two
variable {p : ℕ} [hp : Fact p.Prime] (a : ℕ) (r : ZMod p)
/-- The two factors X^h ∓ r of X^(2h) + 1, where r² = −1. -/
def fac (s : Fin 2) : (ZMod p)[X] := X ^ 2 ^ a - C (![r, -r] s)
variable {r}
theorem fac_mul (hr : r ^ 2 = -1) : fac a r 0 * fac a r 1 = X ^ (2 * 2 ^ a) + 1 := by
  have : (C r) ^ 2 = -1 := by rw [← C_pow, hr]; simp
  simp only [fac, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg]
  linear_combination -this
theorem fac_dvd (hr : r ^ 2 = -1) (s : Fin 2) : fac a r s ∣ X ^ (2 * 2 ^ a) + 1 := by
  rw [← fac_mul a hr]; fin_cases s; exacts [dvd_mul_right _ _, dvd_mul_left _ _]
theorem fac_irr (h8 : p % 8 = 5) (hr : r ^ 2 = -1) (s : Fin 2) : Irreducible (fac a r s) := by
  have nd : ¬ p ∣ 2 ^ (a + 2) := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow d); omega
  refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree nd (by rw [neg_cyc]; exact fac_dvd a hr s) ?_
  rw [fac, natDegree_X_pow_sub_C, ← orderOf_units, ZMod.coe_unitOfCoprime,
    ← ZMod.orderOf_one_add_four_mul (2 * (p / 8 : ℕ) + 1) ⟨_, rfl⟩ a]
  congr 1
  have : (p : ℤ) = 1 + 4 * (2 * (p / 8 : ℕ) + 1) := by omega
  exact_mod_cast congrArg (Int.cast (R := ZMod (2 ^ (a + 2)))) this.symm
theorem card_adjoin {g : (ZMod p)[X]} (g0 : g ≠ 0) : Nat.card (AdjoinRoot g) = p ^ g.natDegree := by
  haveI := (AdjoinRoot.powerBasis g0).finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), (AdjoinRoot.powerBasis g0).finrank, Nat.card_zmod]; rfl
theorem card_fac (h8 : p % 8 = 5) (hr : r ^ 2 = -1) (s : Fin 2) : Nat.card (AdjoinRoot (fac a r s)) = p ^ 2 ^ a := by
  rw [card_adjoin (fac_irr a h8 hr s).ne_zero, fac, natDegree_X_pow_sub_C]
/-- Reduction modulo the two factors. -/
def toSlots (hr : r ^ 2 = -1) : Neg (ZMod p) (2 ^ a) →+* ∀ s, AdjoinRoot (fac a r s) :=
  RingHom.pi fun s => AdjoinRoot.map (RingHom.id _) _ _ (by rw [Polynomial.map_id]; exact fac_dvd a hr s)
theorem toSlots_mk (hr : r ^ 2 = -1) (g s) : toSlots a hr (AdjoinRoot.mk _ g) s = AdjoinRoot.mk _ g := by
  rw [toSlots, RingHom.pi_apply, map_mk, Polynomial.map_id]
theorem toSlots_bij (h8 : p % 8 = 5) (hr : r ^ 2 = -1) : Function.Bijective (toSlots a hr) := by
  have p0 := hp.out.pos
  haveI : ∀ s, Finite (AdjoinRoot (fac a r s)) := fun s =>
    Nat.finite_of_card_ne_zero ((card_fac a h8 hr s).trans_ne (by positivity))
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨(injective_iff_map_eq_zero _).2 fun x z => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    have d : ∀ s, fac a r s ∣ g := fun s => AdjoinRoot.mk_eq_zero.1 ((toSlots_mk a hr g s).symm.trans (congrFun z s))
    rw [AdjoinRoot.mk_eq_zero, ← fac_mul a hr]
    have t : (2 : ZMod p) ≠ 0 := fun e => by
      have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 e); omega
    refine IsCoprime.mul_dvd ⟨C (2⁻¹ * r), -C (2⁻¹ * r), ?_⟩ (d 0) (d 1)
    have : C (2⁻¹ * r) * (-2 * C r) = (1 : (ZMod p)[X]) := by
      rw [show (-2 : (ZMod p)[X]) = C (-2) by rw [map_neg]; rfl, ← C_mul, ← C_mul, ← C_1]; congr 1
      field_simp; linear_combination -hr
    simp only [fac, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg]
    linear_combination this
  · rw [Nat.card_pi, card_adjoin (neg_monic _ (by positivity)).ne_zero, ← C_1, natDegree_X_pow_add_C]
    simp only [card_fac a h8 hr, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- The ring with its two slots, for p = 5 modulo 8. -/
def twoSlots (h8 : p % 8 = 5) (hr : r ^ 2 = -1) : Cyc (Neg ℤ (2 ^ a)) (Neg (ZMod p) (2 ^ a)) p (2 ^ a) 2 (p ^ 2 ^ a) :=
  haveI : ∀ s, Fact (Irreducible (fac a r s)) := fun s => ⟨fac_irr a h8 hr s⟩
  haveI : ∀ s, Finite (AdjoinRoot (fac a r s)) := fun s =>
    Nat.finite_of_card_ne_zero ((card_fac a h8 hr s).trans_ne (pow_pos hp.out.pos _).ne')
  letI : ∀ s, Fintype (AdjoinRoot (fac a r s)) := fun _ => Fintype.ofFinite _
  negacyclic p a 2 _ hp.out.pos (fun s => AdjoinRoot (fac a r s))
    (fun s => Nat.card_eq_fintype_card.symm.trans (card_fac a h8 hr s)) (RingEquiv.ofBijective _ (toSlots_bij a h8 hr))

/-- If u = vr modulo p, then u ± vX^h are representatives of the two ideals, of squared norm u² + v². -/
theorem twoSlots_short (h8 : p % 8 = 5) (hr : r ^ 2 = -1) {u v : ℤ} (v0 : v ≠ 0) (huv : (u : ZMod p) = v * r) {lam : ℝ}
    (hl : (u : ℝ) ^ 2 + v ^ 2 ≤ lam ^ 2) : (twoSlots a h8 hr).Short lam := fun s => by
  set c := twoSlots a h8 hr
  have h0 : 0 < 2 ^ a := by positivity
  let i0 : Fin (2 * 2 ^ a) := ⟨0, by omega⟩
  let i1 : Fin (2 * 2 ^ a) := ⟨2 ^ a, by omega⟩
  have ne : i0 ≠ i1 := fun e => h0.ne (congrArg Fin.val e)
  have k : ∀ w : ℤ, c.sq (u • c.b i0 + w • c.b i1) = u ^ 2 + w ^ 2 := fun w => by
    have : ∀ l, (c.b.repr (u • c.b i0 + w • c.b i1) l : ℝ) ^ 2
        = (if i0 = l then (u : ℝ) ^ 2 else 0) + if i1 = l then (w : ℝ) ^ 2 else 0 := fun l => by
      rw [map_add, map_zsmul, map_zsmul, c.b.repr_self, c.b.repr_self]
      by_cases a : i0 = l <;> by_cases b : i1 = l <;> simp_all [Finsupp.single_apply]
    simp only [Cyc.sq, this, sum_add_distrib]; simp
  have w2 : ((![v, -v] s : ℤ) : ℝ) ^ 2 = v ^ 2 := by fin_cases s <;> simp
  refine ⟨u • c.b i0 + ![v, -v] s • c.b i1, fun z => ?_, ⟨c.e (c.red (u • c.b i0 + ![v, -v] s • c.b i1)) s, ?_⟩, ?_⟩
  · have := k (![v, -v] s)
    rw [z, w2] at this
    have a : (0 : ℝ) < v ^ 2 := by positivity
    simp only [Cyc.sq, map_zero, Finsupp.zero_apply, Int.cast_zero] at this
    simp at this; nlinarith [sq_nonneg (u : ℝ)]
  · refine c.e.eq_symm_apply.2 (funext fun s' => ?_)
    by_cases e : s' = s
    · rw [e, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne e]
      have b : u • c.b i0 + ![v, -v] s • c.b i1 = AdjoinRoot.mk _ (C u + C (![v, -v] s) * X ^ 2 ^ a) := by
        show u • negBasis h0 i0 + ![v, -v] s • negBasis h0 i1 = _
        simp [negBasis_eq, i0, i1]
      rw [b]
      refine (congrArg (toSlots a hr · s') (map_mk _ _ _ (by simp) _)).trans ((toSlots_mk ..).trans (AdjoinRoot.mk_eq_zero.2 ?_))
      refine ⟨C ((![v, -v] s : ℤ) : ZMod p), ?_⟩
      have : (u : (ZMod p)[X]) = v * C r := by rw [← map_intCast (C (R := ZMod p)), huv, map_mul, map_intCast]
      fin_cases s <;> fin_cases s' <;> first | exact absurd rfl e | (simp [fac, this]; ring)
  · rw [k, w2]; exact hl
end two
end LatticeFold
