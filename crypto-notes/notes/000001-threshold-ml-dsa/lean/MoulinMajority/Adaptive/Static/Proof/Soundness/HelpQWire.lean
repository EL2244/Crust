-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.HelpQWire`.
import MoulinMajority.Adaptive.Static.Proof.Soundness.FamBlindQ
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpQOwn
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpWire
import MoulinMajority.Adaptive.Static.Proof.Soundness.LinkQ
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof

theorem Stop.blindFlyQ_help : Stop.BlindFlyQ := by
  intro G ρ I shift hG hρ hIt hk0 hsh hn w c r p a s k u δ hw hc hrid hdead hcome ht hK
  have hI : I.1 = a.transcript.task := Stop.task_of_rid (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hrid
  have hOk : a.transcript.task.Ok := hI ▸ hIt
  have hC : a.party ∉ G.corrupt := (Finset.mem_sdiff.1 ((hw.1.runs c a hc).task).2).2
  obtain ⟨σ, hσ, rfl⟩ := Stop.fly_stage hw.1 hc (hI ▸ hk0) ht
  have hso := Stop.stageOkQ_link hρ (hI ▸ hn) hOk (hI ▸ hk0) ht hI hcome hσ
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hw.2.2.1
  have hTb := Stop.lookup_map_eq (shift (Stop.spike (ρ I.1) 3 (0, δ))) w.tables hT
  have hr' : (MoulinMajority.Adaptive.heard a r p u).transcript.sid = some I := hrid
  rw [Stop.own_solo hr' hT I.1 (ρ I.1), Stop.own_solo (w := w.bump I (shift (Stop.spike (ρ I.1) 3 (0, δ)))) hr' hTb I.1 (ρ I.1)]
  have hb := Stop.blind_ownQ hρ hIt hk0 hn hsh (a' := MoulinMajority.Adaptive.heard a r p u) hI.symm hC hK T δ
  rw [hI] at hb ⊢
  exact Stop.sentAt_blindQ (hρ _ hOk hb.k0).sized hb _ σ hso
end MoulinMajority.Adaptive
