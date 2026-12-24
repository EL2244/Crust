import MoulinMajority.Proof.AlgFit
import MoulinHelped.Witness.Runs.KeyLate
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)

theorem lq_one_eq (j : Party G) : ∃ m k, lq g t S own (keyQ t D₀) 1 j = .send m k ∧ m.spread = false ∧
    ∀ (o : OutputShares) (i : Party G), (m.body o).entry i = if j ∈ t.parties then o .seedCoin else 0 :=
  ⟨_, _, rfl, rfl, fun _ _ => rfl⟩

theorem heard_one (j i : Party G) (hi : i ∈ t.parties) :
    (heardAt g t S own (keyQ t D₀) 1 j).2 i = own i .seedCoin := by
  have hns : ¬ lateSpread S (lq g t S own (keyQ t D₀) 1) := by
    rintro ⟨j', -, f, k, h, hs⟩
    obtain ⟨m', k', h', hs', -⟩ := lq_one_eq g t S own D₀ j'
    rw [h'] at h; obtain ⟨rfl, -⟩ := PartySteps.send.inj h
    rw [hs'] at hs; exact Bool.false_ne_true hs
  obtain ⟨m, k, hk, -, he⟩ := lq_one_eq g t S own D₀ i
  simp [heardAt, lateGot, lateView, honest, formReply, hi, hk, he, hns]

theorem fit_one_curve (hc : ∃ c : ℕ → Vals, ∀ i ∈ t.parties, own i .seedCoin = curve t.f c (G.point i)) (j : Party G) :
    ∃ c1, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 1 j).2 = some c1 := by
  obtain ⟨c, hc⟩ := hc
  exact fit_of_curve fun i hi => (heard_one g t S own D₀ j i hi).trans (hc i hi)
end MoulinHelped.Witness
