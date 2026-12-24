import Refine.GlazeDealer.Statement
import Fips204.Proof.Transform
import Fips204.Proof.Correct
/-! # An honest run answers under the key -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq modq ringProduct matrixVector untransform approximation)
open Refine.Mldsa (par intProduct)

/-- The value at root i. -/
def at' (i : Fin 256) : (Fin 256 → Fq) →ₗ[Fq] Fq where
  toFun f := Fips204.Ntt.ntt f i
  map_add' a b := by simp only [Fips204.Ntt.ntt, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := Fips204.Ntt.ntt_smul c a i
def whole (x : R) : Fin 256 → Fq := fun k => ((x[k] : ℤ) : Fq)
theorem at_ext {a b : Rq} (h : ∀ i, at' i a.get = at' i b.get) : a = b :=
  Fips204.get_ext (Fips204.Ntt.ntt_injective (funext h))
theorem toRq_get (x : R) : (toRq x).get = whole x := funext fun k => by simp [toRq, whole, Vector.get_eq_getElem]
theorem at_product (i) (a b : Rq) : at' i (ringProduct a b).get = at' i a.get * at' i b.get := by
  rw [Fips204.ringProduct_get]; exact congrFun (Fips204.ntt_mul1 _ _) i
attribute [irreducible] at'
theorem at_int (i) (a b : R) : at' i (whole (intProduct a b)) = at' i (whole a) * at' i (whole b) := by
  rw [← toRq_get a, ← toRq_get b, ← at_product]
  refine congrArg (at' i) (funext fun k => ?_)
  simp [whole, intProduct, ringProduct, toRq, Vector.get_eq_getElem, apply_ite (Int.cast (R := Fq))]
theorem at_matrix {k l : ℕ} (i) (A : Vector (Vector Rq l) k) (v : Vector Rq l) (r : Fin k) :
    at' i (matrixVector A v)[r].get = ∑ j : Fin l, at' i A[r][j].get * at' i v[j].get := by
  simp only [← at_product, ← map_sum]
  refine congrArg (at' i) (funext fun c => ?_)
  simp [matrixVector, Vector.get_eq_getElem]
theorem add_get {n : ℕ} (v w : Vector Rq n) (r : Fin n) : (Fips204.add v w)[r].get = v[r].get + w[r].get :=
  funext fun c => by simp [Fips204.add, Vector.get_eq_getElem]
theorem sub_get {n : ℕ} (v w : Vector Rq n) (r : Fin n) : (Fips204.sub v w)[r].get = v[r].get - w[r].get :=
  funext fun c => by simp [Fips204.sub, Vector.get_eq_getElem]
theorem at_image {k l : ℕ} (i) (A : Vector (Vector Rq l) k) (x : ℕ → R) (r : Fin k) :
    at' i (image A x)[r].get = ∑ j : Fin l, at' i (untransform A)[r][j].get * at' i (whole (x j)) + at' i (whole (x (l + r))) := by
  rw [image, add_get, map_add, at_matrix]
  simp only [modq, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn, toRq_get]
theorem at_list {α : Type} (i) (L : List α) (f : α → Fin 256 → Fq) :
    at' i (fun k => (L.map (f · k)).sum) = (L.map fun a => at' i (f a)).sum := by
  induction L with
  | nil => exact map_zero _
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ← ih, ← map_add]; rfl
theorem at_total (i) (D : ℤ) (u : Option (List R)) (X : List (List R)) (j : ℕ) : at' i (whole (total D u X j)) =
    (X.map fun x => at' i (whole x[j]!)).sum - D * u.elim 0 fun u => at' i (whole u[j]!) := by
  rw [← at_list]
  cases u with
  | none => simp only [Option.elim, mul_zero, sub_zero]; refine congrArg (at' i) (funext fun k => ?_); simp [whole, total, Function.comp_def]
  | some u =>
    simp only [Option.elim]
    rw [← smul_eq_mul, ← map_smul, ← map_sub]; refine congrArg (at' i) (funext fun k => ?_); simp [whole, total, Function.comp_def]

theorem algebra {l : ℕ} {a U Y S u : Fin l → Fq} {c D Y' S' u' t1 t0 : Fq} (hD : D ≠ 0)
    (h : ∑ j, a j * (S j - D * u j) + (S' - D * u') = D * (2 ^ 13 * t1 + t0)) :
    ∑ j, a j * (U j + (Y j + S j * c * D⁻¹ - u j * c)) - c * (2 ^ 13 * t1) =
      ∑ j, a j * (U j + Y j) + (0 + Y') - (Y' + S' * c * D⁻¹ - u' * c) + c * t0 := by
  have inv : D * D⁻¹ = 1 := mul_inv_cancel₀ hD
  have split : ∑ j, a j * (U j + (Y j + S j * c * D⁻¹ - u j * c)) = ∑ j, a j * (U j + Y j) + c * D⁻¹ * ∑ j, a j * (S j - D * u j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination (a j * u j * c) * inv
  linear_combination split + c * D⁻¹ * h + (c * (2 ^ 13 * t1 + t0) + c * u') * inv

/-- A z - c t1 2^13 in terms of true values, for keys κ on the scale D whose shares add up. -/
theorem true_image (P : Fips204.Params) (A : Vector (Vector Rq P.l) P.k) (t1 : Vector R P.k) (t0 : List R) (D : ℤ) (hD : (D : Fq) ≠ 0)
    (u : Option (List R)) (set : List ℕ) (κ : ℕ → Key) (hκ : ∀ i ∈ set, (κ i).scale = D)
    (h : AddsUp A t1 t0 D u (set.map fun i => (κ i).share)) (y : ℕ → List R) (U : ℕ → ℕ → ℤ) (c c' : R) (e : toRq c' = toRq c) :
    let sum (j : ℕ) : Rq := .ofFn fun x => (set.map fun i => Pool.bare (κ i) c (y i) (j * 256 + x.val)).sum -
      (u.elim 0 fun u => (intProduct u[j]! c)[x] : ℤ)
    approximation P A (Fips204.centre (.ofFn fun j => .ofFn fun x => (U j x : Fq) + (sum j)[x])) c' t1 =
      Fips204.add (Fips204.sub (image A fun j => .ofFn fun x => (if j < P.l then U j x else 0) + (set.map fun i => ((y i)[j]!)[x]).sum)
        (.ofFn fun i => sum (P.l + i))) (.ofFn fun i => ringProduct (toRq c) (toRq t0[i.val]!)) := by
  intro sum
  refine Vector.ext fun r hr => at_ext fun i => ?_
  let r : Fin P.k := ⟨r, hr⟩
  have es (j : ℕ) : at' i (sum j).get = (set.map fun m => at' i (whole (y m)[j]!)).sum +
      (set.map fun m => at' i (whole (κ m).share[j]!)).sum * at' i (whole c) * (D : Fq)⁻¹ -
      (u.elim 0 fun u => at' i (whole u[j]!)) * at' i (whole c) := by
    have a : (set.map fun m => at' i (whole (y m)[j]!)).sum + (set.map fun m => at' i (whole (κ m).share[j]!)).sum * at' i (whole c) *
        (D : Fq)⁻¹ = at' i fun x => (set.map fun m => Pool.bare (κ m) c (y m) (j * 256 + x.val)).sum := by
      rw [at_list, ← List.sum_map_mul_right, ← List.sum_map_mul_right, ← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
      rw [← at_int, mul_comm _ (D : Fq)⁻¹, ← smul_eq_mul, ← map_smul, ← map_add]
      refine congrArg (at' i) (funext fun x => ?_)
      have d : (j * 256 + x.val) / 256 = j := by omega
      have m' : (j * 256 + x.val) % 256 = x.val := by omega
      simp [Pool.bare, d, m', hκ m hm, whole, mul_comm]
    rw [a]
    cases u with
    | none => simp only [Option.elim, zero_mul, sub_zero]; refine congrArg (at' i) (funext fun x => ?_); simp [sum, Vector.get_eq_getElem]
    | some u => simp only [Option.elim]; rw [← at_int, ← map_sub]; refine congrArg (at' i) (funext fun x => ?_); simp [sum, whole, Vector.get_eq_getElem]
  have ey (j : ℕ) (V : ℕ → ℤ) : at' i (whole (.ofFn fun x => V x + (set.map fun m => ((y m)[j]!)[x]).sum)) =
      at' i (fun x => (V x : Fq)) + (set.map fun m => at' i (whole (y m)[j]!)).sum := by
    rw [← at_list, ← map_add]; refine congrArg (at' i) (funext fun x => ?_); simp [whole, Function.comp_def]
  have ez (j : Fin P.l) : at' i (Vector.ofFn fun x : Fin 256 => (U j x : Fq) + (sum j)[x]).get =
      at' i (fun x => (U j x : Fq)) + at' i (sum j).get := by
    rw [← map_add]; refine congrArg (at' i) (funext fun x => ?_); simp [Vector.get_eq_getElem]
  have adds := congrArg (fun v : Vector Rq P.k => at' i v[r].get) h
  have et : at' i (modq (Vector.ofFn fun a : Fin P.k => Vector.ofFn fun x : Fin 256 => D * (2 ^ 13 * t1[a][x] + (t0[a.val]!)[x])))[r].get =
      D * (2 ^ 13 * at' i (whole t1[r]) + at' i (whole t0[r.val]!)) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_add, ← map_smul]; refine congrArg (at' i) (funext fun x => ?_)
    simp [modq, toRq, whole, Vector.get_eq_getElem]
  have e1 : at' i ((modq (t1.map (·.map (· * 2 ^ Fips204.d)))).map (ringProduct (toRq c')))[r].get =
      at' i (whole c) * (2 ^ 13 * at' i (whole t1[r])) := by
    simp only [Fin.getElem_fin, Vector.getElem_map, at_product, e, toRq_get, modq]
    rw [← smul_eq_mul (2 ^ 13 : Fq), ← map_smul]
    refine congrArg (_ * ·) (congrArg (at' i) (funext fun x => ?_))
    simp [whole, Fips204.d, mul_comm]
  simp only [at_image, at_total, et, List.map_map, Function.comp_def] at adds
  change at' i (approximation ..)[r].get = at' i (Fips204.add ..)[r].get
  rw [approximation, Fips204.modq_centre, sub_get, map_sub, at_matrix, e1, add_get, map_add, sub_get, map_sub, at_image]
  have e0 (j : ℕ) := ey j fun _ => 0
  simp only [Fin.getElem_fin] at ez ey e0 adds
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, ez, ey, e0, es, at_product, toRq_get, Fin.is_lt, if_true,
    Nat.not_lt.2 (Nat.le_add_right _ _), if_false, Int.cast_zero, show at' i (fun _ => 0) = 0 from map_zero _]
  exact algebra hD adds

theorem ip_default : ip (default : Ints) = (default : R) := Vector.ext fun x hx => by
  have a : (default : Ints).val = List.replicate 256 default := Std.Array.repeat_val ..
  have b : (default : R) = Vector.replicate 256 0 := rfl
  rw [b, ip, Vector.getElem_ofFn, Vector.getElem_replicate, a, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hx]
  rfl
theorem signs : Signs := by
  intro _ g A K O S played Γ P ne ready es ek adds all
  obtain ⟨drawn, h1, -, h3⟩ := adds all
  refine ⟨drawn, h1, ?_⟩
  intro pick named ct e y u sum z w v w1 h
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil K ne
  have scale {k} (hk : k ∈ K) : (keyOf k).scale = Γ.scale := (ready.keys k hk).2.2.2.1
  have fits := (ready.keys k hk).2.2.1 { O with H := cshake } rfl
  have hD : ((Γ.scale : ℤ) : Fq) ≠ 0 := by
    rw [← scale hk, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun d => absurd (Int.le_of_dvd fits.2.2.2.2.2.2.2.2.1 d) (not_le.2 fits.2.2.2.2.2.2.2.2.2.1)
  have key := true_image P A (Fips204.pkDecode P Γ.pk).2 (g.public.t0.val.map ip) Γ.scale hD u S.set S.key
    (fun i hi => by rw [es] at hi; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi; rw [ek k hk, scale hk])
    (by rw [es, List.map_map]; convert ready.adds using 1; exact List.map_congr_left fun k hk => by simp [ek k hk])
    y pick.shift pick.c (Refine.Mldsa.centre1 (toRq (Refine.Mldsa.ballLoop real Refine.Mldsa.used P.tau ct).1)) (Eq.trans (Vector.ext fun x hx => by
      simp only [toRq, Refine.Mldsa.centre1, Vector.getElem_map, Fips204.cast_modpm]) e)
  have ez : z = .ofFn fun j => .ofFn fun x => (pick.shift j x : Fq) +
      (S.set.map fun i => Pool.bare (S.key i) pick.c (drawn i)[S.k]!.2.y (j.val * 256 + x.val)).sum -
      (u.elim 0 fun u : List R => (intProduct u[j.val]! pick.c)[x] : ℤ) :=
    congrArg Vector.ofFn (funext fun j => congrArg Vector.ofFn (funext fun x => by
      simp only [sum, y, Fin.getElem_fin, Vector.getElem_ofFn, add_sub_assoc]))
  have ev : approximation P A (Fips204.centre z) _ _ = v := key.trans (congrArg (Fips204.add _) (congrArg Vector.ofFn (funext fun i => by
    have : (g.public.t0.val.map ip)[i.val]! = ip g.public.t0.val[i.val]! := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map]
      cases g.public.t0.val[i.val]? with
      | none => exact ip_default.symm
      | some a => rfl
    rw [this])))
  rw [h3 pick named P A Γ.pk u rfl, Refine.Mldsa.assembleOn, ← ez, ev]
theorem unsummed : Unsummed := by
  intro k l A t1 t0 n h i c
  have z (j) : total 1 none (.replicate n []) j = .replicate _ 0 := Vector.ext fun x hx => by
    simp [total, show (default : R)[x] = 0 from by simp [default]]
  have := congrArg (fun v : Vector Rq k => v[i][c]) h
  simpa [image, z, Fips204.add, matrixVector, ringProduct, modq, toRq, eq_comm] using this

end Refine.Glaze.Dealer
