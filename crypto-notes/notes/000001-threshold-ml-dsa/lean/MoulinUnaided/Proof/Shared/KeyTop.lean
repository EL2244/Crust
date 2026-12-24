import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Majority.Roster.FourLow
import MoulinUnaided.Proof.Shared.KeySpec
import MoulinUnaided.Proof.Shared.KeySteps
import MoulinUnaided.Proof.Whole.Crs.Swap
open Common Common.Hop Moulin.Proof Moulin.Proof.Box MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.Committees MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine.Maj (veils)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (marks entire four)
open Moulin.Proof.Taken.Lone (Grows on_le broken_grows unfit_grows veils_rare)
open Common (Game Gains Sends)
open Common.Hop (Tools)
open Moulin.Proof.Box (X)
variable {G : Setup} {α ι Y : Type}

theorem tallied_fst (B : CheckKeys.Caller G ι Y α) (y) : Prod.fst <$> tallied B y = B y := by
  rw [tallied, Functor.map_map]
  generalize ((0, []) : ℕ × List ℕ) = m
  induction B y generalizing m with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b m)
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r _)
theorem tallied_reports (B : CheckKeys.Caller G ι Y α) (y) : Tally.Tallies Tally.nBind (tallied B y) (0, []) fun b m => b.2 = m.2 := by
  refine .map ?_
  generalize ((0, []) : ℕ × List ℕ) = m
  induction B y generalizing m with
  | ret b => rfl
  | draw q k ih => exact fun b => ih b m
  | ask x k ih => exact fun r => ih r _
theorem on_split {I Q σ : Type} {R : Q → Type} (first : X (I × σ)) (host : (x : Q) → σ → X (R x × σ)) (l : α × List ℕ → σ → X Bool)
    (B : I → Prog Q R (α × List ℕ)) : (Game.on Ora.law first host fun a => l (a, [])).chance (fun i => Prod.fst <$> B i) ≤
      (Game.on Ora.law first host l).chance B +
        (Game.on Ora.law first host fun b _ => pure (decide (b.2 ≠ []))).chance B := by
  have := (@fixes _ _ _ _ _ _ _ Ora.law first host l B).2.2 (play first host (fun a => l (a, [])) fun i => Prod.fst <$> B i)
    (play first host l B) (play first host (fun b _ => pure (decide (b.2 ≠ []))) B) 1 0 ENNReal.one_ne_top
    ENNReal.zero_ne_top fun O => by
      rw [one_mul, add_zero, play, play, play]
      simp only [Box.fixed_bind, bind_true, serve_map, bind_map_left]
      refine le_of_le_of_eq (Common.mean_mono _ fun y _ => le_of_le_of_eq (Common.mean_mono _ fun r _ => ?_) (Common.mean_add ..))
        (Common.mean_add ..)
      obtain ⟨⟨a, _ | ⟨c, L⟩⟩, s⟩ := r
      · exact le_self_add
      · exact le_add_left ((PMF.coe_le_one _ _).trans_eq (by simp [Box.fixed_pure, show ∀ b : Bool, (pure b : PMF Bool) = PMF.pure b from fun _ => rfl]))
  simpa only [chance_on, ENNReal.toReal_one, one_mul, ENNReal.toReal_zero, add_zero] using this
variable {last : Unit → State G → X Bool} {D : Finset (Fin 256)} {nb : ℕ}
theorem entire_le (h : Grows last) (B : Inner G Unit) :
    (entire D sidOf (fun no => (recOf no).run) (ProtocolLayer.bound true last) (rules G nb)).chance B ≤
      (entire D sidOf (fun no => (recOf no).run) (ProtocolLayer.bound true (Births.all last)) (rules G nb)).chance B := by
  open MoulinUnaided.Whole.CrsLayer in
  rw [entire_eq, entire_eq, ← Swap.tops_eq, ← Swap.tops_eq]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal ?_)
  rw [show (ProtocolLayer.bound true (Births.all last)).around = (ProtocolLayer.bound true last).around from
    funext₂ fun x _ => by cases x <;> rfl]
  exact (Taken.Lone.on_le _ _ id (fun O _ _ => h O _) _).trans_eq (congrArg _ (funext fun _ => id_map _))

end MoulinUnaided.Whole.Parts
