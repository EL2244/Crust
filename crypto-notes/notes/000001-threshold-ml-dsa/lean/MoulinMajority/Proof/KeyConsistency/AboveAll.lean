import MoulinMajority.Proof.KeyConsistency.AboveKeepsCommutes
import MoulinMajority.Proof.KeyConsistency.AboveRevealList
import MoulinMajority.Proof.KeyConsistency.StepJoin
import MoulinMajority.Proof.KeyConsistency.StepLateRecsAll
import MoulinMajority.Proof.KeyConsistency.StepWorldReply
noncomputable section
namespace MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal

theorem famPlan_of (keeps : Keeps) (passed : AllCommitted) (planned : Planned) (kept : Kept') (parts : Parts)
    (fronts : Fronts) (firsts : Firsts) (enters : Enters) : FamPlan := fun G g ok good => by
  have lost : UpLost G g := upLost g
  have inv (x : Move G) (z : Upst G) (a : ℕ → Omega) (hz : Upst.Inv g z) (ha : ∀ m, a m ≠ 0 → RevealsAt g x z m) :
      ∀ r ∈ (upStep0 g x (z.plant a)).support, Upst.Inv g r.2 :=
    Key.inv_kept keeps planned passed parts fronts firsts kept ok x z a hz ha
  have hk : Key.KP.HkReply G g := fun z hz c r p a k hc hh => Key.SW.hk_reply hz.1 a k hc hh
  have eq : ∀ (x : Move G) z, Upst.Inv g z → ¬ Reveals g x z → ∀ (n : ℕ → Omega) (F : x.Reply × Upst G → ℝ≥0∞),
      (∀ a y, y.2.2 = true → F (a, y) = 0) → avg (upStep g x (z.plant n)) F =
        avg (upStep0 g x z) fun r => avg (unif Omega) fun ω => F (r.1, r.2.plant (update n z.makes ω)) :=
    fun x z hz hr n F hF => Key.KP.commute_first g Key.wellLate ok hk x z hz hr n F hF
  have fk : FamKeeps G g (Upst.Inv g) := fun x z hz hr => ⟨eq x z hz hr, fun r hr' =>
    ⟨inv x z 0 hz (fun m h => absurd rfl h) r (by rw [Key.plant_zero]; exact hr'),
      Key.famKeeps_pot keeps planned passed ok x z hz hr r hr'⟩⟩
  have rest : MovesRest G g := ⟨fun x z a n m hz hl h hn => Key.KP.reveal_commutes g Key.wellLate ok x z a n m hz hl h hn, inv, fun x z a m hz hl h => Key.reveal_listed ok a hz hl h,
    fun x z a m hz hl h => Key.reveal_settled ok a hz hl h⟩
  exact ⟨lost, Upst.Inv g, famInit (g := g) kept ok, famBelow (g := g), famLast (g := g) keyTested (Key.wellRecs_of passed planned enters) ok, fk,
    famReveal_rest ok good lost rest⟩
end MoulinMajority
