import Common.MLDSA
/-! # The ring S[X]/(X^256 + 1) and its products

Each vector of 256 values stands for an element of `S[X]/(X^256 + 1)`. The map `Negacyclic.ev` sends it there. It is injective, since
the powers of the root form a basis, and it turns `ringMul` into a product. So `scale` and `Mat.app` are linear and commute. -/
noncomputable section
namespace Common
open Classical Finset Polynomial Function
variable {S : Type} [CommRing S] {n : ℕ}

namespace Negacyclic
/-- The quotient ring S[X]/(X^256 + 1). -/
abbrev Rg (S : Type) [CommRing S] := AdjoinRoot ((Polynomial.X ^ 256 + Polynomial.C (1 : S) : S[X]))

theorem monic256 : ((Polynomial.X ^ 256 + Polynomial.C (1 : S) : S[X])).Monic := monic_X_pow_add_C 1 (by norm_num)

/-- The root of X^256 + 1 in the quotient ring. -/
def ρ : Rg S := AdjoinRoot.root _

theorem ρ_pow : (ρ : Rg S) ^ 256 = -1 := by
  have h := AdjoinRoot.eval₂_root ((Polynomial.X ^ 256 + Polynomial.C (1 : S) : S[X]))
  simp only [eval₂_add, eval₂_X_pow, map_one, eval₂_one] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The element of the quotient ring with the coefficients f. -/
def ev (f : Fin 256 → S) : Rg S := ∑ k, AdjoinRoot.of _ (f k) * ρ ^ (k : ℕ)

/-- The polynomial with the coefficients f. -/
def poly (f : Fin 256 → S) : S[X] := ∑ k : Fin 256, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)

theorem ev_eq_mk (f : Fin 256 → S) : ev f = AdjoinRoot.mk _ (poly f) := by
  simp only [ev, poly, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, ρ]

theorem poly_sub (f g : Fin 256 → S) : poly (f - g) = poly f - poly g := by
  simp only [poly, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib]

theorem coeff_poly (f : Fin 256 → S) (k : Fin 256) : (poly f).coeff k = f k := by
  simp only [poly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [sum_eq_single k (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h.symm)), mul_zero]) (by simp)]
  simp

set_option maxRecDepth 100000 in
theorem poly_eq_zero [Nontrivial S] (p : S[X]) (hp : p.degree < ((256 : ℕ) : WithBot ℕ))
    (h : (Polynomial.X ^ 256 + Polynomial.C (1 : S) : S[X]) ∣ p) : p = 0 := by
  have hm := monic256 (S := S)
  have h1 : (Polynomial.X ^ 256 + Polynomial.C (1 : S) : S[X]).degree = ((256 : ℕ) : WithBot ℕ) :=
    degree_X_pow_add_C (by norm_num) 1
  have h2 : p.degree < (Polynomial.X ^ 256 + Polynomial.C (1 : S) : S[X]).degree := by rw [h1]; exact hp
  by_contra h0
  exact Polynomial.Monic.not_dvd_of_degree_lt (p := (Polynomial.X ^ 256 + Polynomial.C (1 : S) : S[X])) hm h0 h2 h

theorem ev_injective : Injective (ev (S := S)) := by
  intro f g h
  rcases subsingleton_or_nontrivial S with hS | hS
  · funext k; exact Subsingleton.elim _ _
  rw [ev_eq_mk, ev_eq_mk, ← sub_eq_zero, ← map_sub, ← poly_sub, AdjoinRoot.mk_eq_zero] at h
  have h0 : poly (f - g) = 0 := poly_eq_zero _ (degree_sum_fin_lt _) h
  funext k
  have := coeff_poly (f - g) k
  rw [h0, coeff_zero] at this
  exact sub_eq_zero.1 this.symm

/-- Element j of a vector of ring elements. -/
def elt (v : Vec n S) (j : Fin n) : Fin 256 → S := fun e => v (finProdFinEquiv (j, e))

theorem divNat_pair (j : Fin n) (e : Fin 256) : (finProdFinEquiv (j, e)).divNat = j :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, e))
theorem modNat_pair (j : Fin n) (e : Fin 256) : (finProdFinEquiv (j, e)).modNat = e :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, e))
theorem pair_div_mod (i : Fin (n * 256)) : finProdFinEquiv (i.divNat, i.modNat) = i :=
  finProdFinEquiv.apply_symm_apply i

theorem shift_pow {R : Type} [CommRing R] {x : R} (hx : x ^ 256 = -1) (y : R) (m e : Fin 256) :
    (if e ≤ m + e then y else -y) * x ^ ((m + e : Fin 256) : ℕ) = y * x ^ (m : ℕ) * x ^ (e : ℕ) := by
  have hm := m.isLt
  have he := e.isLt
  rw [mul_assoc, ← pow_add]
  by_cases h : (m : ℕ) + e < 256
  · have h1 : ((m + e : Fin 256) : ℕ) = m + e := by rw [Fin.val_add]; omega
    rw [if_pos (by rw [Fin.le_def]; omega), h1]
  · have h1 : ((m + e : Fin 256) : ℕ) + 256 = m + e := by rw [Fin.val_add]; omega
    rw [if_neg (by rw [Fin.le_def]; omega), ← h1, pow_add, hx]
    ring

/-- ev turns the ring product into a product. -/
theorem ev_ringMul (a : Fin 256 → S) (v : Vec n S) (j : Fin n) :
    ev (fun k => ringMul a v j k) = ev a * ev (elt v j) := by
  simp only [ev, ringMul, map_sum, map_mul, sum_mul, apply_ite (AdjoinRoot.of _), map_neg]
  rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun m e : Fin 256 =>
    AdjoinRoot.of _ (a m) * ρ ^ (m : ℕ) * (AdjoinRoot.of _ (elt v j e) * ρ ^ (e : ℕ)))]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, elt]
  have := shift_pow (ρ_pow (S := S)) (AdjoinRoot.of _ (a m)) m e
  rw [show ∀ x y z : Rg S, x * y * z = x * z * y from fun _ _ _ => by ring, this]
  ring

theorem elt_scale (c : Fin 256 → ℤ) (v : Vec n S) (j : Fin n) :
    elt (scale c v) j = fun k => ringMul (fun k => (c k : S)) v j k := by
  funext k; simp only [elt, scale, divNat_pair, modNat_pair]

theorem ev_scale (c : Fin 256 → ℤ) (v : Vec n S) (j : Fin n) :
    ev (elt (scale c v) j) = ev (fun k => (c k : S)) * ev (elt v j) := by
  rw [elt_scale, ev_ringMul]

theorem ext_ev {v w : Vec n S} (h : ∀ j, ev (elt v j) = ev (elt w j)) : v = w := by
  funext c
  have := congrFun (ev_injective (h c.divNat)) c.modNat
  simpa only [elt, pair_div_mod] using this

theorem elt_app (A : Mat) (v : Vec 5 Fq) (r : Fin 6) : elt (A.app v) r = fun k => ∑ j, ringMul (A r j) v j k := by
  funext k; simp only [elt, Mat.app, divNat_pair, modNat_pair]

theorem ev_sum {ι : Type} (s : Finset ι) (f : ι → Fin 256 → S) :
    ev (fun k => ∑ j ∈ s, f j k) = ∑ j ∈ s, ev (f j) := by
  simp only [ev, map_sum, sum_mul]
  exact sum_comm

theorem ev_add (f g : Fin 256 → S) : ev (f + g) = ev f + ev g := by
  simp only [ev, Pi.add_apply, map_add, add_mul, sum_add_distrib]
theorem ev_zero : ev (0 : Fin 256 → S) = 0 := by simp [ev]
set_option maxRecDepth 100000 in
/-- Each element of the quotient ring has coefficients. -/
theorem ev_surjective [Nontrivial S] : Surjective (ev (S := S)) := fun x => by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have hm := monic256 (S := S)
  have hd : (p %ₘ (Polynomial.X ^ 256 + Polynomial.C (1 : S))).degree < (256 : ℕ) := by
    have := degree_modByMonic_lt p hm
    rwa [degree_X_pow_add_C (by norm_num)] at this
  refine ⟨fun k => (p %ₘ (Polynomial.X ^ 256 + Polynomial.C (1 : S))).coeff k, ?_⟩
  have e : poly (fun k : Fin 256 => (p %ₘ (Polynomial.X ^ 256 + Polynomial.C (1 : S))).coeff k) =
      p %ₘ (Polynomial.X ^ 256 + Polynomial.C (1 : S)) := by
    simp only [poly, C_mul_X_pow_eq_monomial]
    exact (sum_fin (fun i a => monomial i a) (fun _ => map_zero _) hd).trans (sum_monomial_eq _)
  rw [ev_eq_mk, e, AdjoinRoot.mk_eq_mk]
  exact ⟨-(p /ₘ (Polynomial.X ^ 256 + Polynomial.C (1 : S))), by
    have := modByMonic_add_div p (Polynomial.X ^ 256 + Polynomial.C (1 : S)); linear_combination this⟩
end Negacyclic
open Negacyclic

/-! ## Linearity of the ring product -/
theorem ringMul_add (a : Fin 256 → S) (u v : Vec n S) (j : Fin n) (k : Fin 256) :
    ringMul a (u + v) j k = ringMul a u j k + ringMul a v j k := by
  simp only [ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem add_ringMul (a b : Fin 256 → S) (v : Vec n S) (j : Fin n) (k : Fin 256) :
    ringMul (a + b) v j k = ringMul a v j k + ringMul b v j k := by
  simp only [ringMul, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp only [Pi.add_apply] <;> ring
theorem ringMul_smul (a : Fin 256 → S) (x : S) (v : Vec n S) (j : Fin n) (k : Fin 256) :
    ringMul a (x • v) j k = x * ringMul a v j k := by
  simp only [ringMul, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun e _ => by ring
theorem cast_ringMul {F : Type} [CommRing F] (a : Fin 256 → ℤ) (v : Vec n ℤ) (j : Fin n) (k : Fin 256) :
    ((ringMul a v j k : ℤ) : F) = ringMul (fun k => (a k : F)) (fun i => (v i : F)) j k := by
  simp only [ringMul, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_neg]

/-! ## The product with one ring element -/
theorem scale_comm (c c' : Fin 256 → ℤ) (v : Vec n S) : scale c (scale c' v) = scale c' (scale c v) :=
  ext_ev fun j => by simp only [ev_scale]; ring

theorem scale_add (c : Fin 256 → ℤ) (v v' : Vec n S) : scale c (v + v') = scale c v + scale c v' := by
  funext i; simp only [scale, ringMul, Pi.add_apply, mul_add, sum_add_distrib]

theorem modq_scale (c : Fin 256 → ℤ) (v : Vec n ℤ) : modq (scale c v) = scale c (modq v) := by
  funext i
  simp only [modq, scale, ringMul, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := Fq)), Int.cast_neg, Int.cast_id]

theorem scale_sub {S : Type} [CommRing S] (c : Fin 256 → ℤ) (u v : Vec n S) :
    scale c (u - v) = scale c u - scale c v := by
  funext i; simp only [scale, ringMul, Pi.sub_apply, mul_sub, sum_sub_distrib]
theorem scale_zero (c : Fin 256 → ℤ) : scale c (0 : Vec n S) = 0 := by
  funext i; simp [scale, ringMul]
theorem zero_scale (v : Vec n S) : scale 0 v = 0 := by
  funext i; simp [scale, ringMul]
theorem scale_neg (c : Fin 256 → ℤ) (v : Vec n S) : scale c (-v) = -scale c v := by
  simpa [scale_zero] using scale_sub c 0 v
theorem scale_smul (c : Fin 256 → ℤ) (x : S) (v : Vec n S) : scale c (x • v) = x • scale c v :=
  funext fun _ => ringMul_smul ..
theorem scale_sum {ι : Type} (s : Finset ι) (c : Fin 256 → ℤ) (v : ι → Vec n S) :
    scale c (∑ j ∈ s, v j) = ∑ j ∈ s, scale c (v j) := by
  funext i
  simp only [scale, ringMul, Finset.sum_apply, mul_sum]
  exact sum_comm
theorem add_scale (c c' : Fin 256 → ℤ) (v : Vec n S) : scale (c + c') v = scale c v + scale c' v := by
  funext i
  simp only [scale, Pi.add_apply, Int.cast_add]
  exact add_ringMul (fun k => (c k : S)) (fun k => (c' k : S)) ..
theorem neg_scale (c : Fin 256 → ℤ) (v : Vec n S) : scale (-c) v = -scale c v :=
  eq_neg_of_add_eq_zero_left (by rw [← add_scale, neg_add_cancel, zero_scale])
theorem sub_scale (c c' : Fin 256 → ℤ) (v : Vec n S) : scale (c - c') v = scale c v - scale c' v := by
  rw [sub_eq_add_neg, add_scale, neg_scale, sub_eq_add_neg]
/-- The constant polynomial 1 acts as the identity. -/
theorem one_scale (v : Vec n S) : scale (Pi.single 0 1) v = v := ext_ev fun j => by
  rw [ev_scale]
  have : ev (fun k => ((Pi.single (M := fun _ => ℤ) (0 : Fin 256) 1 k : ℤ) : S)) = 1 := by
    rw [ev, sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]; simp
  rw [this, one_mul]
/-- The product with `c` as a linear map. -/
def scaleLin (S : Type) [CommRing S] (n : ℕ) (c : Fin 256 → ℤ) : Vec n S →ₗ[S] Vec n S :=
  ⟨⟨scale c, scale_add c⟩, scale_smul c⟩
/-- A ring map commutes with the product. -/
theorem map_scale {S' : Type} [CommRing S'] (φ : S →+* S') (c : Fin 256 → ℤ) (v : Vec n S) (i : Fin (n * 256)) :
    φ (scale c v i) = scale c (fun i => φ (v i)) i := by
  simp only [scale, ringMul, map_sum, map_mul, apply_ite φ, map_neg, map_intCast]
theorem cast_scale {F : Type} [CommRing F] (c : Fin 256 → ℤ) (v : Vec n ℤ) (i : Fin (n * 256)) :
    ((scale c v i : ℤ) : F) = scale c (fun i => (v i : F)) i := map_scale (Int.castRingHom F) c v i

/-! ## The matrix -/
theorem app_add (A : Mat) (u v : Vec 5 Fq) : A.app (u + v) = A.app u + A.app v := by
  funext i; simp only [Mat.app, ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem app_sub (A : Mat) (x y : Vec 5 Fq) : A.app (x - y) = A.app x - A.app y := by
  funext c; simp [Mat.app, ringMul, mul_sub, sum_sub_distrib]
theorem app_zero (A : Mat) : A.app 0 = 0 := by
  funext c; simp [Mat.app, ringMul]
theorem app_neg (A : Mat) (x : Vec 5 Fq) : A.app (-x) = -A.app x := by simpa [app_zero] using app_sub A 0 x
theorem app_smul (A : Mat) (x : Fq) (v : Vec 5 Fq) : A.app (x • v) = x • A.app v := by
  funext c; simp only [Mat.app, ringMul_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
/-- The product with `A` as a linear map. -/
def Mat.lin (A : Mat) : Vec 5 Fq →ₗ[Fq] Vec 6 Fq := ⟨⟨A.app, app_add A⟩, app_smul A⟩
theorem app_sum {ι : Type} (s : Finset ι) (A : Mat) (z : ι → Vec 5 Fq) : A.app (∑ j ∈ s, z j) = ∑ j ∈ s, A.app (z j) :=
  map_sum A.lin z s
theorem app_scale (A : Mat) (c : Fin 256 → ℤ) (v : Vec 5 Fq) : A.app (scale c v) = scale c (A.app v) := by
  refine ext_ev fun r => ?_
  rw [elt_app, ev_sum, ev_scale, elt_app, ev_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ev_ringMul, ev_ringMul, ev_scale]; ring

/-- A times the vector (1, 0, 0, 0, 0) is the first column of A. -/
theorem app_one (A : Mat) : A.app (Pi.single 0 1) = fun c => A c.divNat 0 c.modNat := by
  funext c
  have h0 : (0 : Fin (5 * 256)) = finProdFinEquiv ((0 : Fin 5), (0 : Fin 256)) := rfl
  simp only [Mat.app, ringMul, h0, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one,
    mul_zero, ite_and]
  simp

/-! ## Reduction modulo q, and the image of a pair -/
theorem modq_add (u v : Vec n ℤ) : modq (u + v) = modq u + modq v := by
  funext i; simp [modq]
theorem modq_sub (u v : Vec n ℤ) : modq (u - v) = modq u - modq v := by
  funext i; simp [modq]
theorem modq_neg (u : Vec n ℤ) : modq (-u) = -modq u := by
  funext i; simp [modq]
theorem modq_zero : modq (0 : Vec n ℤ) = 0 := by
  funext i; simp [modq]
theorem modq_smul (x : ℤ) (u : Vec n ℤ) : modq (x • u) = (x : Fq) • modq u := by
  funext i; simp [modq]
theorem modq_sum {ι : Type} (s : Finset ι) (z : ι → Vec n ℤ) : modq (∑ j ∈ s, z j) = ∑ j ∈ s, modq (z j) := by
  funext i; simp [modq]
theorem modq_centred (v : Vec n Fq) : modq (centred v) = v := by
  funext i; simp [modq, centred, ZMod.coe_valMinAbs]
theorem image_add (A : Mat) (x y : Pair) : image A (x + y) = image A x + image A y := by
  simp only [image, Prod.fst_add, Prod.snd_add, modq_add, app_add]; abel
theorem image_sub (A : Mat) (x y : Pair) : image A (x - y) = image A x - image A y := by
  simp only [image, Prod.fst_sub, Prod.snd_sub, modq_sub, app_sub]; abel
theorem image_zero (A : Mat) : image A 0 = 0 := by simp [image, modq_zero, app_zero]
theorem image_neg (A : Mat) (x : Pair) : image A (-x) = -image A x := by simpa [image_zero] using image_sub A 0 x
theorem image_sum {ι : Type} (s : Finset ι) (A : Mat) (x : ι → Pair) :
    image A (∑ j ∈ s, x j) = ∑ j ∈ s, image A (x j) :=
  map_sum (AddMonoidHom.mk' (image A) (image_add A)) x s
/-- `A (c s₁) + c s₂ = c (A s₁ + s₂)`. -/
theorem image_scale (A : Mat) (c : Fin 256 → ℤ) (s : Pair) :
    image A (scale c s.1, scale c s.2) = scale c (image A s) := by
  simp only [image, modq_scale, app_scale, scale_add]
/-- The response `y + c s` has the image `w + c t`. -/
theorem image_response (A : Mat) (c : Fin 256 → ℤ) (y s : Pair) :
    image A (y.1 + scale c s.1, y.2 + scale c s.2) = image A y + scale c (image A s) := by
  rw [← image_scale, ← image_add]; rfl
theorem image_surjective (A : Mat) : Surjective (image A) := fun t => ⟨(0, centred t), by simp [image, modq_centred, modq_zero, app_zero]⟩
end Common
