import Mathlib
import RowCount
import LatticeCommitment.ModuleUnits
/-! The ring R = ℤ[X]/(X^d+1) and its ideals modulo a prime q ≡ 5 mod 8 (Lemma A2(d), (e)). -/
open Finset Module Polynomial

namespace RingModQ
open OneWordPerRow SlopeRowCount
variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] (P : Neg d K)

omit [NeZero d] in
theorem X_pow_d : XR P ^ d = -1 := Subtype.ext (by simpa [XR] using P.hX)

/-- the integer coefficients of an element of R -/
noncomputable def bZ : Basis (Fin d) ℤ P.R :=
  Basis.mk (v := fun i => XR P ^ (i : ℕ))
    (Fintype.linearIndependent_iff.2 fun n hn i => by
      have e := SlopeRowCount.coe_sum P n
      simp only [← zsmul_eq_mul] at e
      rw [hn] at e
      exact_mod_cast Fintype.linearIndependent_iff.1 P.b.linearIndependent _ e.symm i)
    (fun x _ => by
      choose n hn using int_coeff P x x.2
      have hx : x = ∑ i, (n i : P.R) * XR P ^ (i:ℕ) := Subtype.ext (by
        rw [SlopeRowCount.coe_sum]; simp only [← hn, Basis.sum_repr])
      rw [hx]
      exact Submodule.sum_mem _ fun i _ => by
        rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem bZ_apply (i : Fin d) : bZ P i = XR P ^ (i : ℕ) := by simp [bZ]

theorem bZ_cast (x : P.R) (i : Fin d) : ((bZ P).repr x i : ℝ) = P.b.repr x i := by
  have e := SlopeRowCount.coe_sum P ((bZ P).repr x)
  simp only [← zsmul_eq_mul, ← bZ_apply, Basis.sum_repr] at e
  rw [e, Basis.repr_sum_self]

theorem ev_surj (x : P.R) : ∃ p : ℤ[X], aeval (XR P) p = x ∧ ∀ j, p.coeff j =
    if h : j < d then (bZ P).repr x ⟨j, h⟩ else 0 := by
  refine ⟨∑ i : Fin d, monomial i ((bZ P).repr x i), ?_, fun j => ?_⟩
  · conv_rhs => rw [← (bZ P).sum_repr x]
    simp [bZ_apply, aeval_monomial]
  · rw [finsetSum_coeff]
    split_ifs with h
    · rw [sum_eq_single ⟨j, h⟩]
      · simp
      · intro b _ hb
        rw [coeff_monomial, if_neg fun e => hb (Fin.ext e)]
      · simp
    · exact sum_eq_zero fun b _ => by rw [coeff_monomial, if_neg fun e : (b : ℕ) = j => h (e ▸ b.2)]

omit [NeZero d] in
theorem pow_red {T : Type*} [CommRing T] (x : T) (hx : x ^ d = -1) (n : ℕ) :
    x ^ n = (-1 : ℤ) ^ (n / d) • x ^ (n % d) := by
  conv_lhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, hx]
  simp

/-- the ring map R → S that sends X to a root y of X^d+1 -/
noncomputable def lift {S : Type*} [CommRing S] (y : S) (hy : y ^ d = -1) : P.R →+* S :=
  let L : P.R →ₗ[ℤ] S := (bZ P).constr ℤ fun i => y ^ (i : ℕ)
  have hL : ∀ n : ℕ, L (XR P ^ n) = y ^ n := fun n => by
    rw [pow_red _ (X_pow_d P), pow_red y hy, map_zsmul]
    exact congrArg _ (by
      have := (bZ P).constr_basis ℤ (fun i => y ^ (i : ℕ)) ⟨n % d, Nat.mod_lt _ (NeZero.pos d)⟩
      rwa [bZ_apply] at this)
  { toFun := L
    map_zero' := map_zero L
    map_add' := map_add L
    map_one' := by simpa using hL 0
    map_mul' := fun a b => by
      rw [← (bZ P).sum_repr a, ← (bZ P).sum_repr b]
      simp only [sum_mul_sum, map_sum, smul_mul_smul_comm, map_zsmul, bZ_apply, ← pow_add, hL] }

theorem lift_X_pow {S : Type*} [CommRing S] (y : S) (hy : y ^ d = -1) (i : Fin d) :
    lift P y hy (XR P ^ (i : ℕ)) = y ^ (i : ℕ) := by
  rw [← bZ_apply]; exact (bZ P).constr_basis ℤ _ i

theorem lift_X {S : Type*} [CommRing S] (y : S) (hy : y ^ d = -1) : lift P y hy (XR P) = y := by
  rcases Nat.lt_or_ge 1 d with h | h
  · simpa using lift_X_pow P y hy ⟨1, h⟩
  · obtain rfl : d = 1 := le_antisymm h (NeZero.pos d)
    have := X_pow_d P
    rw [pow_one] at this
    rw [this, map_neg, map_one, ← hy, pow_one]

theorem lift_aeval {S : Type*} [CommRing S] (y : S) (hy : y ^ d = -1) (p : ℤ[X]) :
    lift P y hy (aeval (XR P) p) = aeval y p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | monomial n a => simp [aeval_monomial, lift_X]

/-- φ is the quotient map R → R/gR = F -/
structure IsQuot {F : Type*} [Field F] (g : P.R) (φ : P.R →+* F) : Prop where
  surj : Function.Surjective φ
  ker : ∀ x, φ x = 0 ↔ g ∣ x

omit [NeZero d] in
/-- the order N of F is the index of gR -/
theorem IsQuot.card {F : Type*} [Field F] {g : P.R} {φ : P.R →+* F} (h : IsQuot P g φ) :
    Nat.card (P.R ⧸ Ideal.span {g}) = Nat.card F :=
  Nat.card_congr ((Ideal.quotEquivOfEq (by ext x; simp [Ideal.mem_span_singleton, h.ker])).trans
    (RingHom.quotientKerEquivOfSurjective h.surj)).toEquiv

omit [NeZero d] in
/-- g is a unit modulo q if q is not zero in F -/
theorem IsQuot.unit {F : Type*} [Field F] {g : P.R} {φ : P.R →+* F} (h : IsQuot P g φ) (q : ℕ)
    (hq : (q : F) ≠ 0) : IsUnit (Ideal.Quotient.mk _ g : Rq P q) := by
  obtain ⟨t, ht⟩ := h.surj (q : F)⁻¹
  obtain ⟨s, hs⟩ := (h.ker (1 - q * t)).1 (by simp [ht, hq])
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ s) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton, ← hs]
  exact ⟨-t, by ring⟩

variable (q : ℕ) [Fact q.Prime]

theorem cyc_monic : (X ^ d + 1 : (ZMod q)[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : ZMod q) (NeZero.ne d)

/-- R/q is 𝔽_q[X]/(X^d+1). -/
theorem exists_theta : ∃ θ : (ZMod q)[X] →+* Rq P q, Function.Surjective θ ∧
    (∀ p, θ p = 0 ↔ X ^ d + 1 ∣ p) ∧
    ∀ p : ℤ[X], θ (p.map (Int.castRingHom _)) = Ideal.Quotient.mk _ (aeval (XR P) p) := by
  have hq : ((q : ℕ) : Rq P q) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  let c : ZMod q →+* Rq P q := ZMod.castHom (ringChar.dvd hq) _
  let θ := eval₂RingHom c (Ideal.Quotient.mk _ (XR P))
  have h3 : ∀ p : ℤ[X], θ (p.map (Int.castRingHom _)) = Ideal.Quotient.mk _ (aeval (XR P) p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.map_add, map_add, ha, hb, map_add, map_add]
    | monomial n a => simp [θ, aeval_monomial]
  have hm := cyc_monic (d := d) q
  have h0 : θ (X ^ d + 1) = 0 := by
    simp only [θ, map_add, map_pow, map_one, coe_eval₂RingHom, eval₂_X]
    rw [← map_pow, X_pow_d]; simp
  refine ⟨θ, fun y => ?_, fun p => ⟨fun h => ?_, fun ⟨r, h⟩ => by rw [h, map_mul, h0, zero_mul]⟩, h3⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, rfl, -⟩ := ev_surj P x
    exact ⟨_, h3 p⟩
  · have hr : (AdjoinRoot.root (X ^ d + 1 : (ZMod q)[X])) ^ d = -1 := by
      have := AdjoinRoot.mk_self (f := (X ^ d + 1 : (ZMod q)[X]))
      rw [map_add, map_pow, map_one, AdjoinRoot.mk_X] at this
      exact eq_neg_of_add_eq_zero_left this
    obtain ⟨p, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod q)) (ZMod.ringHom_surjective _) p
    rw [h3, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    obtain ⟨r, hr'⟩ := h
    have := congrArg (lift P _ hr) hr'
    rw [lift_aeval, map_mul, map_natCast, ← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero,
      zero_mul] at this
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, ← this]
    exact aeval_map_algebraMap (ZMod q) _ p

variable (hq : q % 8 = 5) (k : ℕ) (hd : d = 2 ^ (k + 1))

omit [NeZero d] in
include hq hd in
theorem split : ∃ r : ZMod q, r ^ 2 = -1 ∧ ∀ s : ZMod q, s ^ 2 = -1 →
    Irreducible (X ^ (d / 2) - C s : (ZMod q)[X]) ∧
    (X ^ d + 1 : (ZMod q)[X]) = (X ^ (d / 2) - C s) * (X ^ (d / 2) - C (-s)) := by
  obtain ⟨i, hi⟩ : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
  have h2 : d / 2 = 2 ^ k := by rw [hd, pow_succ]; simp
  refine ⟨i, hi2, fun s hs => ⟨?_, ?_⟩⟩
  · rw [h2]
    exact FiniteLaw.irred_two_pow k (ZMod q) i s hi2 fun b hb =>
      FiniteLaw.not_fourth_root hq b (by rw [← hs, ← hb]; ring)
  · have : (C s : (ZMod q)[X]) ^ 2 = -1 := by rw [← C_pow, hs]; simp
    rw [h2, hd, pow_succ, pow_mul, C_neg]
    linear_combination this

omit [NeZero d] in
theorem ideals_core {Q : Type*} [CommRing Q] (θ : (ZMod q)[X] →+* Q) (sj : Function.Surjective θ)
    (kr : ∀ p, θ p = 0 ↔ X ^ d + 1 ∣ p) (r : ZMod q)
    (i1 : Irreducible (X ^ (d / 2) - C r : (ZMod q)[X])) (i2 : Irreducible (X ^ (d / 2) - C (-r) : (ZMod q)[X]))
    (f1 : (X ^ d + 1 : (ZMod q)[X]) = (X ^ (d / 2) - C r) * (X ^ (d / 2) - C (-r)))
    (J : Ideal Q) (hJ : J ≠ ⊥) : Nat.card (Q ⧸ J) ^ 2 ≤ q ^ d ∧ (J = ⊤ ∨ ∃ s, (s = r ∨ s = -r) ∧
      ∀ p, θ p ∈ J → X ^ (d / 2) - C s ∣ p) := by
  obtain ⟨h, hh⟩ := (IsPrincipalIdealRing.principal (J.comap θ)).principal
  have mem : ∀ p, θ p ∈ J ↔ h ∣ p := fun p => by
    rw [← Ideal.mem_comap, hh]; exact Ideal.mem_span_singleton
  have h1 : h ∣ X ^ d + 1 := (mem _).1 (by rw [(kr _).2 dvd_rfl]; exact J.zero_mem)
  have h2 : ¬ X ^ d + 1 ∣ h := fun c => hJ (eq_bot_iff.2 fun y hy => by
    obtain ⟨p, rfl⟩ := sj y
    exact (kr p).2 (c.trans ((mem p).1 hy)))
  have h0 : h ≠ 0 := fun c => h2 (c ▸ dvd_zero _)
  have cs : IsUnit h ∨ ∃ s, (s = r ∨ s = -r) ∧ Associated (X ^ (d / 2) - C s) h := by
    rw [f1] at h1 h2
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h1
    rcases (i1.dvd_iff.1 ha) with u | u <;> rcases (i2.dvd_iff.1 hb) with w | w
    · exact .inl (u.mul w)
    · exact .inr ⟨_, .inr rfl, w.trans (associated_unit_mul_right _ _ u)⟩
    · exact .inr ⟨_, .inl rfl, u.trans (associated_mul_unit_right _ _ w)⟩
    · exact absurd (u.mul_mul w).dvd h2
  have deg : 2 * h.natDegree ≤ d := by
    rcases cs with u | ⟨s, -, a⟩
    · rw [natDegree_eq_zero_of_isUnit u]; omega
    · rw [← natDegree_eq_of_degree_eq (degree_eq_degree_of_associated a), natDegree_X_pow_sub_C]; omega
  constructor
  · have e : AdjoinRoot h ≃+* Q ⧸ J :=
      (Ideal.quotEquivOfEq (by ext p; simp [Ideal.mem_span_singleton, ← mem, Ideal.Quotient.eq_zero_iff_mem])).trans
        (RingHom.quotientKerEquivOfSurjective (f := (Ideal.Quotient.mk J).comp θ)
          (Ideal.Quotient.mk_surjective.comp sj))
    let pb := AdjoinRoot.powerBasis h0
    rw [← Nat.card_congr e.toEquiv, Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (Fact.out : q.Prime).pos deg
  · rcases cs with u | ⟨s, hs, a⟩
    · exact .inl ((Ideal.eq_top_iff_one _).2 (by simpa using (mem 1).2 u.dvd))
    · exact .inr ⟨s, hs, fun p hp => a.dvd.trans ((mem _).1 hp)⟩

include hd in
theorem prime_long (s : ZMod q) (hs : s ^ 2 = -1) (x : P.R)
    (hx : ∀ p : ℤ[X], aeval (XR P) p = x → X ^ (d / 2) - C s ∣ p.map (Int.castRingHom (ZMod q)))
    (hn : P.nrm x < Real.sqrt q) : x = 0 := by
  obtain ⟨p, hp, hc⟩ := ev_surj P x
  have hx := hx p hp
  have h2 : d = 2 * (d / 2) := by rw [hd, pow_succ]; omega
  have d0 := NeZero.pos d
  generalize d / 2 = n at *
  have sq : ∑ i, (bZ P).repr x i ^ 2 < (q : ℤ) := by
    have := (Real.sqrt_lt_sqrt_iff (by positivity)).1 hn
    simp only [← bZ_cast] at this
    exact_mod_cast this
  have key : ∀ j (hj : j < n), (bZ P).repr x ⟨j, by omega⟩ = 0 ∧ (bZ P).repr x ⟨j + n, by omega⟩ = 0 := by
    intro j hj
    have h1 := FiniteLaw.coeff_rel s _ (fun j hj => by
      rw [coeff_map, hc, dif_neg (by omega), map_zero]) (by omega) hx hj
    simp only [coeff_map, eq_intCast, hc, dif_pos (show j < d by omega), dif_pos (show j + n < d by omega)] at h1
    have le : (bZ P).repr x ⟨j, by omega⟩ ^ 2 + (bZ P).repr x ⟨j + n, by omega⟩ ^ 2 ≤ ∑ i, (bZ P).repr x i ^ 2 := by
      rw [← sum_pair (f := fun i => (bZ P).repr x i ^ 2) (by simp; omega)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    generalize (bZ P).repr x ⟨j, _⟩ = a at *
    generalize (bZ P).repr x ⟨j + n, _⟩ = b at *
    have h2 : ((a ^ 2 + b ^ 2 : ℤ) : ZMod q) = 0 := by
      push_cast
      linear_combination ((a : ZMod q) - s * b) * h1 + (b : ZMod q) ^ 2 * hs
    have h3 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by positivity) (le.trans_lt sq)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2)
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  apply (bZ P).repr.injective
  ext ⟨j, hj⟩
  rcases lt_or_ge j n with h | h
  · simpa using (key j h).1
  · have := (key (j - n) (by omega)).2
    simpa [Nat.sub_add_cancel h] using this

include hq hd in
/-- Lemma A2(d) and the ideals of A2(e). For d a power of two and a prime q ≡ 5 mod 8 there are two ideals
of R whose nonzero elements have norm at least √q. Every nonzero ideal J of R/q has index at most q^(d/2),
and is everything or lies in one of the two. -/
theorem ideals : ∃ 𝔭 : Bool → Ideal P.R, (∀ b, ∀ x ∈ 𝔭 b, P.nrm x < Real.sqrt q → x = 0) ∧
    ∀ J : Ideal (Rq P q), J ≠ ⊥ → Nat.card (Rq P q ⧸ J) ^ 2 ≤ q ^ d ∧
      (J = ⊤ ∨ ∃ b, ∀ x : P.R, Ideal.Quotient.mk _ x ∈ J → x ∈ 𝔭 b) := by
  obtain ⟨θ, sj, kr, ev⟩ := exists_theta P q
  obtain ⟨r, hr, sp⟩ := split q hq k hd
  let s : Bool → ZMod q := fun b => if b then r else -r
  have hs : ∀ b, s b ^ 2 = -1 := by rintro (_ | _) <;> simp [s, hr]
  refine ⟨fun b => (Ideal.span {θ (X ^ (d / 2) - C (s b))}).comap (Ideal.Quotient.mk _), ?_, fun J hJ => ?_⟩
  · intro b x hx
    refine prime_long P q k hd (s b) (hs b) x fun p hp => ?_
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hx)
    obtain ⟨t, rfl⟩ := sj t
    rw [← hp, ← ev, ← map_mul, ← sub_eq_zero, ← map_sub, kr, (sp _ (hs b)).2] at ht
    simpa using dvd_add ((dvd_mul_right _ _).trans ht) (dvd_mul_right _ t)
  · obtain ⟨a, c⟩ := ideals_core q θ sj kr r (sp r hr).1 (sp _ (hs false)).1 (sp r hr).2 J hJ
    refine ⟨a, c.imp_right fun ⟨t, ht, c⟩ => ?_⟩
    obtain ⟨b, rfl⟩ : ∃ b, t = s b := ht.elim (fun e => ⟨true, e⟩) fun e => ⟨false, e⟩
    refine ⟨b, fun x hx => ?_⟩
    obtain ⟨p, hp⟩ := sj (Ideal.Quotient.mk _ x)
    exact Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 (hp ▸ map_dvd θ (c p (hp ▸ hx))))

#print axioms lift_X
#print axioms IsQuot.card
#print axioms IsQuot.unit
#print axioms ideals
end RingModQ
