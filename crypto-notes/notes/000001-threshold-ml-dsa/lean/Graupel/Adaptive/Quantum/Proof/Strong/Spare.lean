import Graupel.Adaptive.Quantum.Proof.Strong.Plan
/-! # The strong forms: gate values come from a private oracle -/
noncomputable section
namespace Graupel.Adaptive.Strong
open Classical Common Common.Hop Graupel.Falls Graupel.Proof Graupel.Falls.Wide.Steady.Spare
open Graupel.Falls.Signer (upfront)
open Graupel.Falls.Wide.Steady (Cache)
theorem spares : Spares := fun E F n N _ B _ _ _ => by
  beta_reduce
  rw [← chance_comp, ← chance_comp, chance_eq, chance_eq]
  let Γ := (Wide.Steady.eager F n N).comp (sums E n); let Γ' := (Wide.Steady.imitate F n N).comp (sums E n)
  let p (K : Cache) : Prog Wide.Steady.Spare.Rest Wide.Steady.Spare.Rest.Ans Bool := ((Game.play Γ' B).via fun z => same z <$> call (spot z)).via (Signer.fill K)
  have a := Moment.tables.1 _ _ _ _ _ Γ'.ν (laws (laws Wide.Cell.law Sums.Cell.law) fun _ => unif Key) spot same (Game.play Γ' B)
    (by rintro ((_ | _) | _) ((_ | _) | _) h <;> cases h <;> rfl) (by rintro ((_ | _) | _) <;> exact PMF.map_id _)
  have b := upfront (laws Wide.Cell.law Sums.Cell.law) ((Game.play Γ' B).via fun z => same z <$> call (spot z)) (fun _ => none) (fun _ => none)
    fun _ => rfl
  have c : lazy Γ'.ν (Game.play Γ' B) (fun _ => none) = lazy (laws Wide.Cell.law Sums.Cell.law) (sample (unif Cache) >>= p) fun _ => none := by
    refine a.symm.trans (b.trans ?_)
    simp only [Option.getD_none, lazy_sample]
    congr!
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_of_le_of_eq ?_ (congrArg (· true) c.symm))
  refine (Signer.lazy_add (d := 0) (laws Wide.Cell.law Sums.Cell.law) fun g => ?_).trans_eq (add_zero _)
  refine le_add_right ((Up.worth_on ..).symm.trans_le (((congrArg (·.worth B) (Up.fix_comp (Wide.Steady.eager F n N) (sums E n) g)).trans_le
    (worth_le F n N _ _ B)).trans_eq ?_))
  refine Eq.trans (congrArg _ (funext fun K => ?_)) (bind_true ..).symm
  let G : (z : (Gate.Edge ⊕ Wide.Cell) ⊕ Sums.Cell) → Two (Two (fun _ => Key) Wide.Cell.Ans) Sums.Cell.Ans z :=
    fun | .inl z => tab K (fun z => g (.inl z)) z | .inr z => g (.inr z)
  refine (congrArg (·.worth B) (Up.fix_comp (Wide.Steady.imitate F n N) (sums E n) G)).symm.trans ((Up.worth_on ..).trans ?_)
  show fixed G (Game.play Γ' B) true = fixed g (p K) true
  rw [show p K = _ from Common.via_via ..]
  exact congrArg (fun d : PMF Bool => d true) (Wide.Wait.fixed_route (by rintro ((_ | _) | _) <;> rfl) _).symm
end Graupel.Adaptive.Strong
