import Ml87.Glaze.Moulin.Proof.Engine.BaseSame
import Ml87.Glaze.Moulin.Proof.Engine.SoundFlowMost
-- A copy of `Moulin.Proof.Engine.SoundFlowLog`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α σ : Type}

def keep (m : Sent G) (r : Got G) : Got G :=
  { r with coin := if m.echo = some .one ∨ m.echo = some .two ∨ m.echo = some .three then m.coin.getD r.coin else r.coin }
def coinsHub (h : Network G σ) : Network G σ := fun m s => (h m s).map fun r => (keep m r.1, r.2)
theorem returns_coins (h : Network G σ) : Returns (coinsHub h) := by
  intro m s r hr he
  simp only [coinsHub, PMF.support_map, Set.mem_image] at hr
  obtain ⟨r', -, rfl⟩ := hr
  cases hc : m.coin <;> simp [keep, he, hc]
theorem flows_logged_some (h : Network G σ) (y : Log G) (p : PartyProg G α) (s : σ) :
    flows false h.logged p (some y, s) = (flows false (coinsHub h) p s).map fun r => (r.1, some y, r.2) := by
  induction p generalizing s with
  | ret a => simp [flows, PMF.pure_map]
  | coin n k ih => simp only [flows, ih, PMF.map_bind]
  | ask x k ih =>
    cases x with
    | draw l => simp only [flows, ih, PMF.map_bind]
    | send m =>
      simp only [flows, Network.logged, coinsHub, PMF.bind_map, PMF.map_bind]
      congr 1; funext r
      exact ih _ _
theorem worth_logged_some (h : Network G σ) (y : Log G) (p : Steps G α) (s : σ) (g : α → Option (Log G) × σ → ℝ≥0∞) :
    worth false h.logged p (some y, s) g = worth false (coinsHub h) p s fun a s' => g a (some y, s') := by
  unfold worth; rw [flows_logged_some, Base.mean_map]
theorem flows_logged_fly (h : Network G σ) (m : Sent G) (s : σ) : flows false h.logged (Common.Coin.call (Port.send m)) (none, s) =
    (h m s).map fun r => (keep m r.1, some (r.1.body.ring, m.body.ring, r.1.rest), r.2) := by
  rw [flows_fly]; rfl
end Moulin.Engine.Sound
