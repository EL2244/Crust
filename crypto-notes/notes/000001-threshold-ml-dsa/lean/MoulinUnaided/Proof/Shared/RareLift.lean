import Moulin.Proof.Majority.Roster.LoneKey
import Moulin.Proof.Majority.String.FourLift
import MoulinUnaided.Proof.Shared.RarePlan
open _root_.Common Moulin.Engine MoulinUnaided.Whole.KeyStore
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg)
open _root_.Common (odds)
open Shared.Gauss.Tool.Hyb (avg_bind' avg_map avg_le_one val_le_one)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Trap Reply keyP lawM_comKey comKey comKeys mean_family_apart)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.KeyStore (Store numbers mean_store)
variable {G : Setup} {F : Face G} {α : Type} {D : Finset (Fin 256)}

theorem atPlain_le (name gate) (K : Taking F α) (ρ) (k : Supply D G) (π A E) : atPlain name gate K ρ k π A E ≤ 1 :=
  avg_le_one _ fun _ => val_le_one _ _ (fun _ _ => by split_ifs <;> simp) _ _
theorem avg_deals (μ : M (Store D G)) (g : Supply D G × Trapdoor (naming D G).N → ℝ≥0∞) : avg (deals μ) g =
    avg (distM 0 μ) fun s => avg (distM 0 crs) fun y => avg (plantLaw (naming D G).N) fun π => g ((s, Crs.withTrapdoor y π), π) := by
  simp only [deals, avg_bind', avg_map]
theorem mean_apart {N : Setup} (n : ℕ) (c : Party N) (g : ComKeys N × Trap N → ℝ≥0∞) :
    mean (distM 0 (comKeys n)) (fun k => g (k.1, Function.update k.2 c 0)) = mean (keyP (c ∈ N.C ∧ c.val < n)) fun x =>
      mean (distM 0 (comKeys n)) fun k => g (Function.update k.1 c x.1, Function.update k.2 c 0) := by
  rw [← lawM_comKey]
  simp only [comKeys, lawM_eq, lawOf_map, Moulin.Base.mean_map]
  rw [mean_family_apart _ _ (fun j => comKey (j ∈ N.C ∧ j.val < n)) c fun _ _ => rfl]
  refine congrArg _ (funext fun x => congrArg _ (funext fun v => congrArg g (Prod.ext (funext fun j => ?_) (funext fun j => ?_))))
  · exact Function.apply_update (fun _ => Prod.fst) v c x j
  · by_cases h : j = c
    · subst h; simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
theorem mean_dropped (x : Fin 256) (f : Store D G → ℝ≥0∞) : avg (distM 0 (dropped x <$> withTrapdoors D)) f =
    mean (keyP (x ∈ D ∧ x.val < 256)) fun y => avg (distM 0 (swapped D x y.1)) f := by
  simp only [swapped, lawM_map, avg_map, withTrapdoors]
  have e (g : Store D G → ℝ≥0∞) := mean_store (D := D) (comKeys 256) (fun _ => comKeys 256) g
  simp only [show ∀ (p : PMF (Store D G)) g, avg p g = mean p g from fun _ _ => rfl, e, dropped]
  generalize (each G.R fun _ => distM 0 (rows (comKeys 256))) = P
  generalize distM 0 (rows (comKeys 256)) = Q
  have := mean_apart (N := numbers D) 256 x fun a => mean P fun b => mean Q fun c => f ⟨a, b, c⟩
  convert this
attribute [local irreducible] atPlain
theorem lifts : Lifts := fun laws G F α D name gate K ρ A E x => by
  let Φ (y : ComKey) := avg (deals (swapped D x y)) fun y => atPlain name gate K ρ y.1 y.2 A E
  have one (y) : Φ y ≤ 1 := avg_le_one _ fun _ => atPlain_le ..
  have left : (avg (deals (dropped x <$> withTrapdoors D)) fun y => atPlain name gate K ρ y.1 y.2 A E) =
      mean (keyP (x ∈ D ∧ x.val < 256)) fun y => Φ y.1 := by
    rw [avg_deals, mean_dropped]
    exact congrArg _ (funext fun y => (avg_deals (swapped D x y.1) fun y => atPlain name gate K ρ y.1 y.2 A E).symm)
  have right : (avg (deals (lifted D x)) fun y => atPlain name gate K ρ y.1 y.2 A E) = mean (keyP False) fun y => Φ y.1 := by
    rw [avg_deals, lifted, lawM_bind, avg_bind', lawM_comKey]
    exact congrArg _ (funext fun y => (avg_deals (swapped D x y.1) fun y => atPlain name gate K ρ y.1 y.2 A E).symm)
  rw [left, right]
  split_ifs with h
  · rw [eq_true (⟨h, x.2⟩ : x ∈ D ∧ x.val < 256)]
    refine Fourth.lift_one _ Φ one fun y => ?_
    have := laws G F α _ D name gate K ρ A E (swapped D x) y
    rwa [odds, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] at this
  · rw [eq_false fun e : x ∈ D ∧ x.val < 256 => h e.1, zero_add]
end MoulinUnaided.Whole.CrsLayer.Fourth
