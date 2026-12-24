import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Witness.Runs.KeyLate
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (D₀ : Transcript G)

theorem walk_three_list (i : Party G) (γ0 γ1 a : Broadcast G × (Party G → Vals)) {c1 oa : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa) :
    ∃ m k, (walkLog g (keyQ t D₀ i) [γ0, γ1, a]).2 = .send m k ∧ m.spread = false ∧ ∀ (o : OutputShares) (j : Party G),
      (m.body o).entry j = if i ∈ t.parties then cat (ceilDiv 1536 (t.f + 1),
        ceilDiv 0 (t.f + 1)) (oa 0)
          (cat (2, 0) (o .testBits) (rowsOn (g (Ora.tie (D₀.reply 1).sid fun l => (c1 0 l).1)) (movedValues o))) else 0 := by
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, Option.elim, keyLate_pure]
  exact ⟨_, _, rfl, rfl, fun _ _ => rfl⟩

variable (S : Finset (Party G)) (own : Party G → OutputShares)

theorem heard_three {c1 : ℕ → Vals} {oa : Party G → ℕ → Vals}
    (h1 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 1 i).2 = some c1)
    (ha : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 2 i).2 = some (oa i)) (j i : Party G) (hi : i ∈ t.parties) :
    (heardAt g t S own (keyQ t D₀) 3 j).2 i = cat (ceilDiv 1536 (t.f + 1),
      ceilDiv 0 (t.f + 1)) (oa i 0)
        (cat (2, 0) (own i .testBits) (rowsOn (g (Ora.tie (D₀.reply 1).sid fun l => (c1 0 l).1)) (movedValues (own i)))) := by
  have hw : ∀ i', lq g t S own (keyQ t D₀) 3 i' = (walkLog g (keyQ t D₀ i') [heardAt g t S own (keyQ t D₀) 0 i',
      heardAt g t S own (keyQ t D₀) 1 i', heardAt g t S own (keyQ t D₀) 2 i']).2 := fun i' => by
    show (lateAt g t S own (keyQ t D₀) 3 i').2 = _
    rw [lateAt_walk]; rfl
  have hns : ¬ lateSpread S (lq g t S own (keyQ t D₀) 3) := by
    rintro ⟨j', -, f, k, h, hs⟩
    obtain ⟨m', k', h', hs', -⟩ := walk_three_list g t D₀ j' _ _ _ (h1 j') (ha j')
    rw [← hw] at h'; rw [h'] at h; obtain ⟨rfl, -⟩ := PartySteps.send.inj h
    rw [hs'] at hs; exact Bool.false_ne_true hs
  obtain ⟨m, k, hm, -, he⟩ := walk_three_list g t D₀ i _ _ _ (h1 i) (ha i)
  rw [← hw] at hm
  simp [heardAt, lateGot, lateView, honest, formReply, hi, hm, he, hns]
end MoulinHelped.Witness
