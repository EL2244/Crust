import Gyre.Async.Proof.Model.PlanGood
import Gyre.Async.Proof.Signing.LuckCore
import Gyre.Async.Statement.Game.Signing
/-! # The field of a session

This module works with the field that a session fixes through the degree of its committee. It defines the map onto
this field, the predicate that a value lies in it, and the shares of bad answers. -/
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Game
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Base.Luck Classical
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] {e : ℕ}

theorem onto_coe (x : field L e) : onto L e x = x :=
  LinearMap.congr_fun ((field L e).val.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)).choose_spec x
theorem onto_of_mem {x : L} (h : x ∈ field L e) : (onto L e x : L) = x := congrArg Subtype.val (onto_coe ⟨x, h⟩)
def down (e : ℕ) (a : V L) : V (field L e) := fun c => onto L e (a c)
theorem inField_mem {X : Type} (sid : X → Sid ℕ (V L)) (τ : X → V L) (x : X) (c) :
    inField sid τ x c ∈ field L (degree (sid x).committee) := (onto L _ (τ x c)).2
theorem inField_congr {X : Type} (sid : X → Sid ℕ (V L)) {τ τ' : X → V L} {x : X} (h : τ' x = τ x) :
    inField sid τ' x = inField sid τ x := by unfold inField; rw [h]
theorem inField_idem {X : Type} (sid : X → Sid ℕ (V L)) (τ : X → V L) : inField sid (inField sid τ) = inField sid τ :=
  funext fun x => funext fun c => onto_of_mem (inField_mem sid τ x c)
/-- Each answer of the table lies in the field of its session. For every input `x` and every coordinate `c`, the value `τ
x c` lies in `field L (degree (sid x).committee)`. This is the field that the degree of the committee of session `sid
x` fixes. -/
def Lies {X : Type} (sid : X → Sid ℕ (V L)) (τ : X → V L) : Prop := ∀ x c, τ x c ∈ field L (degree (sid x).committee)
theorem lies_inField {X : Type} (sid : X → Sid ℕ (V L)) (τ : X → V L) : Lies sid (inField sid τ) := inField_mem sid τ
theorem Lies.nth_mem {X : Type} {sid : X → Sid ℕ (V L)} {τ : X → V L} (h : Lies sid τ) (x : X) (b : ℕ) :
    nth (τ x) b ∈ field L (degree (sid x).committee) := by
  unfold nth; split
  exacts [h .., zero_mem _]
theorem Lies.fixed {X : Type} {sid : X → Sid ℕ (V L)} {τ : X → V L} (h : Lies sid τ) : inField sid τ = τ :=
  funext fun x => funext fun c => onto_of_mem (h x c)
def inE (L : Type) [Field L] [Algebra Fq L] (e : ℕ) : Subalgebra Fq (V L) :=
  (field L e).toSubalgebra.map (IsScalarTower.toAlgHom Fq L (V L))
theorem diag_inE {a : L} (h : a ∈ field L e) : algebraMap L (V L) a ∈ inE L e := ⟨a, h, rfl⟩
theorem scalar_inE {y : V L} (h : y ∈ Set.range (algebraMap Fq (V L))) : y ∈ inE L e := by
  obtain ⟨a, rfl⟩ := h; exact algebraMap_mem _ a
theorem degree_cases (r : Committee ℕ) : degree r = 12 ∨ degree r = 16 := by unfold degree; split <;> simp
theorem degree_le (r : Committee ℕ) : 12 ≤ degree r ∧ degree r ≤ 16 := by rcases degree_cases r with h | h <;> omega
def Setup.Dims (p : Setup L) : Prop := ∀ r, (p.X (degree r)).dim = degree r
theorem inE_span (p : Setup L) (he : (p.X e).dim = e) {y : V L} (h : y ∈ inE L e) : y ∈ Plan.spanOf Fq (p.ways.basis e) e := by
  obtain ⟨a, ha, rfl⟩ := h
  have hx : a = ∑ i, (((p.X e).basis.repr ⟨a, ha⟩ i • (p.X e).basis i : field L e) : L) := by
    rw [← AddSubmonoidClass.coe_finsetSum, (p.X e).basis.sum_repr]
  show algebraMap L (V L) a ∈ _
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have : algebraMap L (V L) (((p.X e).basis.repr ⟨a, ha⟩ i • (p.X e).basis i : field L e) : L) =
      (p.X e).basis.repr ⟨a, ha⟩ i • p.ways.basis e i := by
    rw [PowerBasis.coe_basis]; rfl
  rw [this]
  have hi : (i : ℕ) < e := by have := i.2; omega
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
theorem coords_basis (p : Setup L) (he : (p.X e).dim = e) : Plan.Coords Fq (p.ways.basis e) e := by
  refine ⟨LinearMap.pi fun i' => if h : i' < (p.X e).dim then
    (p.X e).basis.coord ⟨i', h⟩ ∘ₗ onto L e ∘ₗ (LinearMap.proj 0 : V L →ₗ[Fq] L) else 0, fun i hi i' hi' => ?_⟩
  rw [← he] at hi hi'
  simp only [LinearMap.pi_apply, dif_pos hi', LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval]
  have : onto L e ((p.ways.basis e i : V L) 0) = (p.X e).basis ⟨i, hi⟩ := by
    rw [PowerBasis.coe_basis]; exact onto_coe ((p.X e).gen ^ i)
  rw [this, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp [Fin.ext_iff]
variable [Fintype L]
instance : Fintype (field L e) := Fintype.ofFinite _
theorem card_field (p : Setup L) (he : (p.X e).dim = e) : Fintype.card (field L e) = q ^ e := by
  rw [Module.card_eq_pow_finrank (K := Fq), ZMod.card, (p.X e).finrank, he]
theorem card_preimage {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G'] (f : G →+ G')
    (hf : Function.Surjective f) (S : G' → Prop) :
    (Finset.univ.filter fun a => S (f a)).card * Fintype.card G' = (Finset.univ.filter S).card * Fintype.card G := by
  have one (b : G') : (Finset.univ.filter fun a => f a = b).card = (Finset.univ.filter fun a => f a = 0).card := by
    obtain ⟨x, rfl⟩ := hf b
    refine Finset.card_bij (fun a _ => a - x) (fun a h => by simp_all) (fun a _ a' _ h => sub_left_injective h)
      fun a h => ⟨a + x, by simp_all, by simp⟩
  have all (T : G' → Prop) : (Finset.univ.filter fun a => T (f a)).card =
      (Finset.univ.filter T).card * (Finset.univ.filter fun a => f a = 0).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter T) fun a h => by simpa using h,
      Finset.sum_const_nat fun b hb => ?_]
    rw [← one b]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp] at hb ⊢
    rintro rfl
    exact hb
  have h := all fun _ => True
  simp only [Finset.filter_true, Finset.card_univ] at h
  rw [all S, h]
  ring
theorem onto_surjective : Function.Surjective (onto L e) := fun x => ⟨x, onto_coe x⟩
theorem share_down (S : Set (V (field L e))) :
    (uY (V L)).toOuterMeasure {a | down e a ∈ S} = (uY (V (field L e))).toOuterMeasure S := by
  let f : V L →+ V (field L e) := ((onto L e).compLeft (Fin 3584)).toAddMonoidHom
  have h := card_preimage f (fun b => ⟨fun c => b c, funext fun c => onto_coe _⟩) (· ∈ S)
  unfold uY
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype,
    Fintype.card_subtype, ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]
  have h' := congrArg (Nat.cast : ℕ → ℝ≥0∞) h
  push_cast at h'
  rw [mul_comm, mul_comm (Fintype.card (V L) : ℝ≥0∞)]
  convert h' using 3
  rfl
end Gyre.Async.Game
