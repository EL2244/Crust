import Seed.Statement.DealingVec
import Seed.Proof.Dealing.All
/-! # Extraction of vectors: an onto linear map takes each value equally often -/
noncomputable section
namespace Seed.Dealing
open Classical Finset Polynomial
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
set_option linter.unusedSectionVars false

/-- A shift of an onto additive map of uniform draws is uniform. -/
theorem share_affine {G W : Type} [AddCommGroup G] [AddCommGroup W] [Fintype G] [Fintype W] (L : G →+ W)
    (hL : Function.Surjective L) (c : W) (E : W → Prop) : share (fun g => E (c + L g)) = share E := by
  have fib : ∀ w : W, (#{g : G | c + L g = w} : ℝ) = Fintype.card G / Fintype.card W := fun w => by
    have := share_fibre L hL (w - c)
    have h1 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have h2 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
    unfold share at this
    rw [div_eq_div_iff h1.ne' h2.ne', one_mul] at this
    have hset : (univ.filter fun g : G => c + L g = w) = univ.filter fun g => L g = w - c := by
      ext g
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h; rw [← h]; abel
      · intro h; rw [h]; abel
    rw [eq_div_iff h2.ne', ← this, hset]
  unfold share
  rw [card_eq_sum_card_fiberwise (f := fun g : G => c + L g) (t := univ.filter E) (fun g hg =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2⟩)]
  push_cast
  have : ∀ w ∈ univ.filter E, (#{g ∈ univ.filter (fun g : G => E (c + L g)) | c + L g = w} : ℝ) =
      Fintype.card G / Fintype.card W := fun w hw => by
    rw [← fib w]
    congr 2
    ext g
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ (mem_filter.1 hw).2, h⟩
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have h1 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  field_simp

/-- The honest part of the outputs for vectors, coordinate by coordinate. -/
def honestSumVec (D cor : Finset F) (m n : ℕ) : (D → Fin n → F) →+ (Fin m → Fin n → F) where
  toFun y i t := honestSum D cor m (fun j => y j t) i
  map_zero' := by
    funext i t
    show honestSum D cor m (fun _ => 0) i = 0
    rw [show (fun _ : D => (0 : F)) = 0 from rfl, map_zero]; rfl
  map_add' y y' := by
    funext i t
    show honestSum D cor m (fun j => y j t + y' j t) i =
      honestSum D cor m (fun j => y j t) i + honestSum D cor m (fun j => y' j t) i
    rw [show (fun j => y j t + y' j t) = (fun j => y j t) + (fun j => y' j t) from rfl, map_add]; rfl

theorem honestSumVec_surjective {D cor : Finset F} {m n : ℕ} (hm : m ≤ #(D \ cor)) :
    Function.Surjective (honestSumVec D cor m n) := by
  intro w
  have hL := honestSum_surjective (F := F) (D := D) (cor := cor) hm
  refine ⟨fun j t => (hL fun i => w i t).choose j, funext fun i => funext fun t => ?_⟩
  show honestSum D cor m (fun j => (hL fun i => w i t).choose j) i = w i t
  exact congrFun (hL fun i => w i t).choose_spec i

theorem extractionVec : ExtractionVec (F := F) := by
  intro f n D cor yc hcor hcard E
  let m := #D - f
  have hm : m ≤ #(D \ cor) := by rw [card_sdiff_of_subset hcor]; omega
  let c : Fin m → Fin n → F := fun i t => ∑ j : D, if (j : F) ∈ cor then (j : F) ^ i.val * yc j t else 0
  have hout : ∀ y : D → Fin n → F,
      (fun i : Fin m => ∑ j : D, (j : F) ^ i.val • (if (j : F) ∈ cor then yc j else y j)) =
        c + honestSumVec D cor m n y := fun y => by
    funext i t
    simp only [Pi.add_apply, c, honestSumVec, AddMonoidHom.coe_mk, ZeroHom.coe_mk, honestSum, LinearMap.coe_mk,
      AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> ring
  have hE : (fun y : D → Fin n → F =>
      E fun i : Fin m => ∑ j : D, (j : F) ^ i.val • (if (j : F) ∈ cor then yc j else y j)) =
      fun y => E (c + honestSumVec D cor m n y) := funext fun y => by rw [hout]
  rw [hE]
  exact share_affine _ (honestSumVec_surjective hm) c E
end Seed.Dealing
