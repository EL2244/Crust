import Graupel.Proof.RowsOne
import Graupel.Proof.TwoRowsLock
import Graupel.Statement.Reductions.Rows
open Graupel.Proof
/-! # Graupel: the rows under the opening key are 48 samples of ring-LWE, rearranged -/
noncomputable section
namespace Graupel
open Classical Finset Function Common
open Common (mean ext_mean mean_map mean_bind mean_bind' mean_pure' mean_unif_congr mean_unif_prod each_apply)
open Graupel.Proof.Rows (elt_parts elt_add elt_surjective cut_elt_iff map_equiv)
open Graupel.LockRing (centred)
open Graupel.Proof.Two.Rows (centred_cut8 cut8_onto switch_kind)
open Graupel.Proof.Bind (red_add)
open Graupel.Proof.Weights (each_push)
variable {α β : Type}

/-! ## Distributions -/
theorem map_unif_onto {A B : Type} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B] (f : A →+ B) (hf : Surjective f) :
    (unif A).map f = unif B := by
  have same (b : B) : (unif A).map f b = (unif A).map f 0 := by
    obtain ⟨a, rfl⟩ := hf b
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply]
    rw [← (Equiv.addRight a).tsum_eq]
    refine tsum_congr fun x => if_congr ?_ rfl rfl
    simp [eq_comm]
  ext b
  have one := ((unif A).map f).tsum_coe
  rw [tsum_fintype, sum_congr rfl fun x _ => same x, sum_const, nsmul_eq_mul, card_univ, mul_comm] at one
  rw [same, PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left one
/-- Two independent draws. -/
def both (p : PMF α) (p' : PMF β) : PMF (α × β) := p.bind fun a => p'.map (a, ·)
theorem both_apply (p : PMF α) (p' : PMF β) (z : α × β) : both p p' z = p z.1 * p' z.2 := by
  rw [both, PMF.bind_apply, tsum_eq_single z.1, PMF.map_apply, tsum_eq_single z.2, if_pos rfl]
  · exact fun b hb => if_neg fun e => hb (congrArg Prod.snd e).symm
  · intro a ha
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
    exact fun b => if_neg fun e => ha (congrArg Prod.fst e).symm
/-- An onto additive map that respects the secret and the noise takes rows to rows. -/
theorem samples_map {T T' : Rows} (f : T.R →+ T'.R) (onto : Surjective f) {x : T.Sec} {x' : T'.Sec}
    (mul : ∀ a, f (a * T.into x) = f a * T'.into x') (noise : T.noise.map f = T'.noise) (b : Bool) (m : T'.R) :
    (Rows.samples T b x 0).map (fun y => (f y.1, f y.2 + m)) = Rows.samples T' b x' m := by
  have u := map_unif_onto f onto
  refine ext_mean fun g => ?_
  cases b
  · simp only [Rows.samples, Bool.false_eq_true, if_false, mean_map, mean_unif_prod]
    rw [← u, mean_map]
    refine congrArg _ (funext fun a => ?_)
    rw [u, ← mean_unif_congr (Equiv.addRight m), ← u, mean_map]
    rfl
  · simp only [Rows.samples, Rows.body, if_true, mean_map, mean_bind, ← u, ← noise, add_zero, map_add, map_neg, mul]

/-! ## 48 values in four blocks -/
def blocksOf (m : ℕ) (y : Fin 48 → α) : (Fin m → Fin 4 → α) × α × (Fin 3 → α) × (Fin 20 → α) :=
  (fun i a => y (.ofNat 48 (4 * i + a)), y (.ofNat 48 24), fun j => y (.ofNat 48 (25 + j)), fun r => y (.ofNat 48 (28 + r)))
def blocksEquiv : (Fin 48 → α) ≃ (Fin 6 → Fin 4 → α) × α × (Fin 3 → α) × (Fin 20 → α) where
  toFun := blocksOf 6
  invFun z n := if h : n.val < 24 then z.1 ⟨n / 4, by omega⟩ ⟨n % 4, by omega⟩ else if h' : n.val = 24 then z.2.1 else
    if h'' : n.val < 28 then z.2.2.1 ⟨n - 25, by omega⟩ else z.2.2.2 ⟨n - 28, by omega⟩
  left_inv y := funext fun n => by fin_cases n <;> rfl
  right_inv z := Prod.ext (funext fun i => funext fun a => by fin_cases i <;> fin_cases a <;> rfl) (Prod.ext rfl
    (Prod.ext (funext fun j => by fin_cases j <;> rfl) (funext fun r => by fin_cases r <;> rfl)))
theorem blocks_onto {m : ℕ} (hm : m = 6) : Surjective (blocksOf (α := α) m) := hm ▸ blocksEquiv.surjective
theorem each_blocks {m : ℕ} (hm : m = 6) (p : PMF α) : (each 48 fun _ => p).map (blocksOf m) =
    both (each m fun _ => each 4 fun _ => p) (both p (both (each 3 fun _ => p) (each 20 fun _ => p))) := by
  subst hm
  ext z
  obtain ⟨y, rfl⟩ := blocksEquiv.surjective z
  refine (map_equiv _ blocksEquiv _).trans ?_
  rw [Equiv.symm_apply_apply]
  simp only [both_apply, each_apply, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_assoc, mul_one]
  rfl

/-! ## The rearrangement, on coefficients -/
attribute [local irreducible] rowsUnderOk
/-- The rows under ok with the given coefficients. -/
def ofBlocks (z : (Fin rowsUnderOk.length → Parts) × Coefficients × (Fin 3 → Coefficients) × (Fin 20 → Coefficients)) : rowsOk.R :=
  (fun i => RingSk.reduce _ (RingSk.element (z.1 i)), ringElement z.2.1, fun j => ringElement (z.2.2.1 j), fun r => LockRing.element (z.2.2.2 r))
theorem six_rows : rowsUnderOk.length = 6 := Two.Rows.counts_held.2.2.2.1
theorem centred_modEq (v : Coefficients) (k) : LockRing.centred (LockRing.element v) k ≡ v k [ZMOD lockModulus] := by
  rw [centred_cut8, ← ZMod.intCast_eq_intCast_iff, ZMod.coe_valMinAbs]
theorem red_centred (v : Coefficients) : ringElement (LockRing.centred (LockRing.element v)) = ringElement v := (ringElement_eq_iff ..).2 fun k =>
  (ZMod.intCast_eq_intCast_iff ..).2 ((centred_modEq v k).of_dvd
    (Int.natCast_dvd_natCast.2 (Dvd.intro _ Two.Rows.gadget_held.1.1.symm)))
theorem arrange_cut8 (v : Fin 48 → Coefficients) : arrangeOk (fun n => LockRing.element (v n)) = ofBlocks (blocksOf _ v) := by
  refine Prod.ext (funext fun i => (cut_elt_iff ..).2 fun a k => ?_) (Prod.ext (red_centred _)
    (Prod.ext (funext fun j => red_centred _) rfl))
  rw [show rowsUnderOk[i].Q = lockModulus from Two.Rows.counts_held.2.2.2.2.1 _ (List.getElem_mem i.2)]
  exact centred_modEq _ k
theorem cut8_add (v w : Coefficients) : LockRing.element (v + w) = LockRing.element v + LockRing.element w := by rw [LockRing.element, Bind.elt_add, map_add]; rfl
theorem lifted (y : openingRows.R) : ∃ v : Fin 48 → Coefficients, y = fun n => LockRing.element (v n) :=
  ⟨fun n => LockRing.centred (y n), funext fun _ => (Two.Rows.cut8_centred _).symm⟩
def arrangeHom : openingRows.R →+ rowsOk.R := AddMonoidHom.mk' arrangeOk fun y y' => by
  obtain ⟨v, rfl⟩ := lifted y
  obtain ⟨w, rfl⟩ := lifted y'
  rw [show (fun n => LockRing.element (v n)) + (fun n => LockRing.element (w n)) = fun n => LockRing.element ((v + w) n) from funext fun n => (cut8_add ..).symm,
    arrange_cut8, arrange_cut8, arrange_cut8]
  refine Prod.ext (funext fun i => ?_) (Prod.ext (red_add ..)
    (Prod.ext (funext fun j => red_add ..) (funext fun r => cut8_add ..)))
  show RingSk.reduce _ (RingSk.element ((blocksOf _ v).1 i + (blocksOf _ w).1 i)) = RingSk.reduce _ (RingSk.element ((blocksOf _ v).1 i)) + RingSk.reduce _ (RingSk.element ((blocksOf _ w).1 i))
  rw [elt_add, map_add]
theorem arrangeHom_apply (y : openingRows.R) : arrangeHom y = arrangeOk y := rfl
theorem arrange_onto : Surjective arrangeHom := fun z => by
  have onto (Q : ℕ) (y : RingSk.Mod Q) : ∃ v, RingSk.reduce Q (RingSk.element v) = y := (Ideal.Quotient.mk_surjective.comp elt_surjective) y
  choose a ha using fun i => onto _ (z.1 i)
  obtain ⟨b, hb⟩ := ringElement_surjective z.2.1
  choose c hc using fun j => ringElement_surjective (z.2.2.1 j)
  choose e he using fun r => cut8_onto (z.2.2.2 r)
  obtain ⟨v, hv⟩ := blocks_onto six_rows (a, b, c, e)
  refine ⟨fun n => LockRing.element (v n), ?_⟩
  rw [arrangeHom_apply, arrange_cut8, hv]
  exact Prod.ext (funext ha) (Prod.ext hb (Prod.ext (funext hc) (funext he)))
theorem arrange_mul (y : openingRows.R) (ok : Coefficients) :
    arrangeOk (y * openingRows.into ok) = arrangeOk y * rowsOk.into ok := by
  obtain ⟨v, rfl⟩ := lifted y
  choose w hw using fun n => RingOk.element_bijective.2 (RingOk.element (v n) * RingOk.element ok)
  have c8 (n) : LockRing.element (w n) = LockRing.element (v n) * LockRing.element ok := by rw [LockRing.element, hw, map_mul]; rfl
  have r6 (n) : ringElement (w n) = ringElement (v n) * ringElement ok := by rw [ringElement, hw, map_mul]; rfl
  rw [show (fun n => LockRing.element (v n)) * openingRows.into ok = fun n => LockRing.element (w n) from funext fun n => (c8 n).symm,
    arrange_cut8, arrange_cut8]
  refine Prod.ext (funext fun i => Eq.trans (congrArg (RingSk.reduce _) ?_) (map_mul (RingSk.reduce _) ..)) (Prod.ext (r6 _)
    (Prod.ext (funext fun j => r6 _) (funext fun r => c8 _)))
  simp only [elt_parts, blocksOf, hw, map_mul, sum_mul, mul_assoc]
theorem arrange_noise : openingRows.noise.map arrangeOk = rowsOk.noise := by
  have kind (i : Fin rowsUnderOk.length) : rowsUnderOk[i].error = partsOf (gauss 4.53) := by rw [Row.error, switch_kind]
  show (each 48 fun _ => (coefficientsOf (gauss 4.53)).map LockRing.element).map arrangeOk = _
  rw [each_push, PMF.map_comp, show arrangeOk ∘ _ = ofBlocks ∘ blocksOf _ from funext arrange_cut8, ← PMF.map_comp,
    each_blocks six_rows]
  refine ext_mean fun g => ?_
  simp only [both, mean_map, mean_bind, mean_bind', mean_pure', rowErrors, okErrors, kind, each_push]
  rfl

/-- The samples, rearranged and with the payload added, are the rows under ok. -/
theorem arrange_samples (b : Bool) (ok : Coefficients) (m : rowsOk.R) :
    (Rows.samples openingRows b ok 0).map (fun y => (arrangeOk y.1, arrangeOk y.2 + m)) = Rows.samples rowsOk b ok m :=
  samples_map (T := openingRows) (T' := rowsOk) arrangeHom arrange_onto (arrange_mul · ok) arrange_noise b m
end Graupel
