-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.LinkQ`.
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpLink
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpQBlind
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan}

theorem Stop.stageOkQ_link (hρ : Fitting ρ) {w : World G} {I : SessionId G}
    {a : PrepRun G} (hn : a.transcript.task.receivers = ∅) (hOk : a.transcript.task.Ok) (hk1 : a.transcript.task.slots = 0) {r : Broadcast G} {p : Private G}
    {f : PreCommit G (PrepResult G)} (ht : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr f))
    (hI : I.1 = a.transcript.task) (hcome : ¬ Stop.Comes ρ w I 3 a r p) {σ : Stage G}
    (hσ : (ρ a.transcript.task).stage a.transcript.task (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).gots = some (.inl σ)) :
    Stop.StageOkQ (ρ a.transcript.task) a.transcript.task a.party σ := by
  have hF := hρ _ hOk hk1
  rcases Stop.stage_cases hn hσ with rfl | rfl | rfl | ⟨g₁, g₂, g, γ', hd, -, ⟨c', cur, x, hre, rfl⟩ | ⟨out, seen, γ'', hre, hch⟩⟩
  · trivial
  · trivial
  · trivial
  · exact Stop.reach_within _ _ _ _ _ _ _ _ _ _ (hF.within g.1.sum g.1) hre
  · have htr : (ρ a.transcript.task).trace (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G) = some (out, seen, γ''.map (·.1)) :=
      Stop.trace_of_reach hd hre
    have hheard : Stop.heard ρ { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } = some (seen, γ''.map (·.1)) := by
      simp only [Stop.heard, hk1, if_true, htr, Option.map_some]
    obtain ⟨-, h2, -, h4, -, -, h7⟩ := Stop.check_stage hch
    have comes : a.party ∈ a.transcript.task.dealers.toFinset → False := fun hdl =>
      hcome ⟨⟨f, ht⟩, by rw [hI, Task.listers_plain hk1]; exact List.mem_toFinset.1 hdl, (seen, γ''.map (·.1)), by rw [hheard]; rfl, by simp [Stop.place]⟩
    cases σ with
    | c1 l => exact comes
    | c2 l r0 => rw [h2 l r0 rfl]; exact ⟨Stop.reads_trace_help (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hF htr,
        (Stop.trace_len (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hF htr).2⟩
    | c4 l r0 t2 r1 => rw [h4 l r0 t2 r1 rfl]; exact ⟨Stop.reads_trace_help (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hF htr,
        (Stop.trace_len (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hF htr).2⟩
    | c6 l r0 t2 r1 t4 r2 => exact comes
    | shows r3 b c cur => exact absurd rfl (h7 r3 b c cur)
    | _ => trivial
end MoulinMajority.Adaptive
