import Rime.Proof.End.Hop
import Rime.Proof.Bridges.Lattice
import Common.Ladder.Proof.LowPart
/-! # The programs of the terms NMA and MLWE65 are those of the rows -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer.Refill
open Classical Function Rime.Keygen Rime.Bound Common.Hop Rime.End Shared.Games Shared.GamesRime
open Common hiding Dig Seed
theorem given_eq {β : Type} [Fintype β] [Nonempty β] (s : β → Prop) (t : β) (ht : s t) (P : PMF β) (key : ∀ u, s u → P u = P t)
    (off : ∀ u, ¬ s u → P u = 0) : given (unif β) s = P := by
  have w : ∀ x, (unif β) x = (Fintype.card β : ENNReal)⁻¹ := fun x => by simp [unif]
  have ex : ∃ x ∈ {x : β | s x}, x ∈ (unif β).support := ⟨t, ht, by simp [unif]⟩
  have one := P.tsum_coe
  generalize P t = c at key
  generalize hp : (Fintype.card β : ENNReal)⁻¹ = p at w
  have p0 : p ≠ 0 := by rw [← hp]; simp
  have pt : p ≠ ⊤ := by rw [← hp]; simp
  have s1 : ∑' x, Set.indicator {x | s x} (unif β) x = (∑' x, Set.indicator {x | s x} (fun _ => (1 : ENNReal)) x) * p := by
    rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun x => ?_
    by_cases hx : s x <;> simp [Set.indicator, hx, w]
  have s2 : (∑' x, Set.indicator {x | s x} (fun _ => (1 : ENNReal)) x) * c = 1 := by
    rw [← ENNReal.tsum_mul_right]; refine Eq.trans (tsum_congr fun x => ?_) one
    by_cases hx : s x <;> simp [Set.indicator, hx, key, off]
  ext u
  rw [given, dif_pos ex, PMF.filter_apply, s1]
  by_cases hu : s u
  · rw [Set.indicator_of_mem (by exact hu), w, key u hu, ENNReal.mul_inv (Or.inr pt) (Or.inr p0), mul_comm _ p⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel p0 pt, one_mul]
    exact (ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact s2)).symm
  · simp [Set.indicator, hu, off]
theorem same_law (t : Vec 6 Fq) : given (unif (Vec 6 Fq)) (high · = high t) = Ladder.refill (high t) := by
  refine given_eq (high · = high t) t rfl _ (fun u hu => ?_) fun u hu => ?_
  · rw [Ladder.refill_eq, each_apply, each_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact ((Ladder.refill₁_apply _ (u i)).1 ((high_form u i).symm.trans (congrFun hu i))).trans
      ((Ladder.refill₁_apply (high t i) (t i)).1 (high_form t i).symm).symm
  · by_contra n; exact hu (Ladder.high_refill ((PMF.mem_support_iff _ _).2 n))
theorem twin (D : KeyOnly) : fillLow D = Ladder.withRefill (W := Common.World.rom) D := funext fun i => by
  unfold fillLow Ladder.withRefill; rw [same_law]; rfl
theorem stock_forge (χ : PMF Pair) (D : KeyOnly) :
    forge (fun A => (χ.map (image A)).map shownHigh) D = Common.World.rom.nma false χ 55 D := by
  have e : Common.World.rom.nma false χ 55 D = Pr (do
      let a ← sample (unif (Key × Mat)); let s ← sample χ; D (a, shownHigh (image a.2 s)) >>= accepted (a, shownHigh (image a.2 s))) :=
    Ladder.rom_pr _
  rw [e, forge_eq, pr_eq]
  simp only [PMF.bind_map, Function.comp_def, _root_.map_bind]
  rfl
theorem judged (D : KeyOnly) : mlweAt stockKey (judge shownHigh (fillLow D)) = stockMlweAdv D := by
  have a : odds (do let A ← sample (unif Mat); judge shownHigh (fillLow D) (A, image A (← sample stockKey))) =
      forge (fun A => (stockKey.map (image A)).map shownHigh) (fillLow D) := by
    rw [forge_at]; simp only [PMF.bind_map]; rfl
  have b : odds (do judge shownHigh (fillLow D) (← sample (unif _))) = forge (fun _ => (unif _).map shownHigh) (fillLow D) := by
    rw [forge_at (fun _ => unif _), ← Common.Reprogram.unif_prod fun x : Mat × Vec 6 Fq => fixed (fun _ => ()) (judge shownHigh (fillLow D) x)]; rfl
  have u : forge (fun _ => unif _) D = _ := uniformForgery_stock D
  rw [mlweAt, a, b, ← filled, u, stock_forge, twin]
  exact congrArg abs (sub_sub_cancel _ _)
end Rime.Tie.OpenTie.Outer.Refill
