import Common.Hops.Proof.On
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.Game.Face
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Reasons.Proof.Adaptive.Base
import Rime.Reasons.Statement.AdaptiveClaims
import Rime.Witness.Live.SignBase
open Common.Hop Rime.Model Rime.Model.Adaptive
noncomputable section
namespace Rime.Reasons.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
open Rime.Model.Adaptive (Act)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Φ : Face (signer ρ W)} {α : Type}

theorem on_forget (st : Φ.Steady) (x : Tests) (last : α → State ρ W → Prog Φ.Z Φ.V Bool) (A : Model.Adaptive.Player Φ α) :
    (Game.on Φ.ν (opening.via Φ.text) (host Φ x) last).chance (forget A) =
      (Game.on Φ.ν (opening.via Φ.text) (Model.Adaptive.host Φ x) last).chance A := by
  have := st.1
  let h : (y : Φ.O ⊕ Adaptive.Act ρ W) → State ρ W → Prog Φ.Z Φ.V (Model.Adaptive.Replies Φ y × State ρ W) :=
    fun y s => (fun r => (dropped Φ y r.1, r.2)) <$> host Φ x y s
  have a : (Game.on Φ.ν (opening.via Φ.text) (host Φ x) last).chance (forget A) =
      (Game.on Φ.ν (opening.via Φ.text) h last).chance A := by
    rw [chance_on, chance_on]
    simp only [play, forget]
    congr 4
    funext y
    exact congrArg (· >>= _) (Small.serve_renamed id (dropped Φ) (host Φ x) (A y.1) y.2)
  have e (G y s) : fixed G (h y s) = fixed G (Model.Adaptive.host Φ x y s) := by
    choose g hg using fun z => Sim.Drawless.pure G (st.2.2 z)
    rcases y with o | y
    · exact congrArg _ (Small.map_same _)
    · rw [fixed_map, fixed_host x hg, PMF.map_comp]
      exact PMF.map_id _
  rw [a]
  refine le_antisymm (on_le Φ.ν (fun _ s t => s = t) ?_ ?_ ?_ A) (on_le Φ.ν (fun _ s t => s = t) ?_ ?_ ?_ A)
  · exact fun G F F' l => avg_le_avg fun r _ => l r.1 r.2 r.2 rfl
  · rintro G y s _ F F' rfl l; rw [e]; exact avg_le_avg fun r _ => l r.1 r.2 r.2 rfl
  · rintro G a s _ rfl; exact le_rfl
  · exact fun G F F' l => avg_le_avg fun r _ => l r.1 r.2 r.2 rfl
  · rintro G y s _ F F' rfl l; rw [e]; exact avg_le_avg fun r _ => l r.1 r.2 r.2 rfl
  · rintro G a s _ rfl; exact le_rfl
theorem tally_forget (p : Prog (Φ.O ⊕ Adaptive.Act ρ W) (Model.Adaptive.Replies Φ) α) : ∀ n : ℕ,
    (p.via fun y => (.ask y fun r => .ret (dropped Φ y r) : Prog _ (Replies Φ) _)).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) n =
    (p.serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) n).via fun y => .ask y fun r => .ret (dropped Φ y r) := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun n => congrArg _ (funext fun b => ih b n)
  | ask y k ih => exact fun n => congrArg _ (funext fun r => ih _ _)
theorem forgets : Forgets := fun ρ W Φ x c k least weak A st =>
  ⟨on_forget st x _ A, (congrArg _ (funext fun vk => tally_forget (A vk) 0)).trans (on_forget st x _ _)⟩

end Rime.Reasons.Adaptive
