-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.HelpDone`.
import MoulinHelped.Adaptive.Static.Proof.Soundness.Chain
import MoulinHelped.Adaptive.Static.Proof.Soundness.FamCases
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
variable {G : Setup} {ρ : Task G → Plan} {w : World G}

theorem Stop.lister_of_done (hG : G.Ok) (hw : w.Sane ρ) {c : ℕ} {a : PrepRun G} {r : Broadcast G} {p : Private G}
    {κ : PrepResult G} (hc : w.runs[c]? = some a)
    (ht : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr (.done κ))) {I : SessionId G}
    (hrid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) (hk0 : I.1.slots = 0) (hnew : I.1.receivers = ∅) (v : ℕ) :
    ∃ b, w.Lister ρ I v b := by
  obtain ⟨k, l, hk, hkl⟩ := Stop.take_inr ht
  have hIt : I.1 = a.transcript.task := Stop.rid_task (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hrid
  have hn : a.transcript.task.receivers = ∅ := hIt ▸ hnew
  have hk1 : a.transcript.task.slots = 0 := hIt ▸ hk0
  obtain ⟨out, seen, γ, hd, hch⟩ := Stop.lock_of_pass hw hc hk hkl.symm hk1 hn
  have hγ : γ.length = 6 := Stop.checked_length hch
  have h3 : 3 ≤ a.transcript.past.length := Stop.three_of_heard (ρ := ρ) (a := a) (y := (seen, γ)) (by simp [Stop.heard, hd, hk1])
  have hne : a.transcript.past ≠ [] := by intro e; rw [e] at h3; simp at h3
  have hI : a.transcript.sid = some I := by
    have e := Stop.rid_append [r] hne
    simp only [List.singleton_append] at e
    rw [← e]
    exact hrid
  have hok : a.transcript.task.Ok := ((hw.runs c a hc).task).1
  have haC : a.party ∉ G.corrupt := (Finset.mem_sdiff.1 ((hw.runs c a hc).task).2).2
  have ha : a ∈ w.runs := List.mem_of_getElem? hc
  have hpl : Stop.place v ≤ 6 := by simp only [Stop.place]; split_ifs <;> omega
  obtain ⟨s, b₀, hhead, hs⟩ := Stop.head_of_wait hw hc hk
  simp only [steps] at hs
  obtain ⟨σ, hσ, hsσ⟩ := (member_fly hk1).1 ⟨k, hs⟩
  have hdn : ((ρ a.transcript.task).party a.transcript.task a.party).after (a.transcript.gots ++ [(r, l)]) = .done κ := by
    rw [PartySteps.after_append, hs]
    show (k r l).after [] = _
    rw [PartySteps.after_nil, ← hkl]
  obtain ⟨g₁, g₂, g₃, γ', out', seen', γc, hγ', hr, hc'⟩ := Stop.stage_lock_of_snoc hn hσ ((member_done hk1).1 hdn)
  have hlock : (ρ a.transcript.task).stage a.transcript.task a.transcript.gots =
      some (.inl (.lock a.transcript.task.parties ((ρ a.transcript.task).ended a.transcript.task out' g₃.1))) := by
    rw [hγ']
    rw [hγ'] at hσ
    by_cases hsq : (ρ a.transcript.task).Squared a.transcript.task g₃.1
    · simp only [Plan.stage, if_pos hn, Plan.engineStage, if_pos hsq, hr]
      exact hc'
    · simp [Plan.stage, if_pos hn, Plan.engineStage, if_neg hsq] at hσ
  rw [hlock] at hσ
  simp only [Option.some.injEq, Sum.inl.injEq] at hσ
  subst hσ
  have hse : s.step = .commit ∧ s.echo = a.transcript.task.parties ∧ s.spread = false := by rw [hsσ]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨j, hjD, hjC⟩ : ∃ j ∈ a.transcript.task.dealers.toFinset, j ∉ G.corrupt := by
    have h0 := dealers_honest hG hok
    have h2 := (width_eq hG hok).2.1
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < #(a.transcript.task.dealers.toFinset \ G.corrupt))
    exact ⟨j, (Finset.mem_sdiff.1 hj).1, (Finset.mem_sdiff.1 hj).2⟩
  have hjD' : j ∈ I.1.listers := by rw [hIt, Task.listers_plain hk1]; simpa using hjD
  by_cases hja : j = a.party
  · subst hja
    exact ⟨a, hnew, ha, hI, hjD', haC, (seen, γ), by simp [Stop.heard, hd, hk1], by simp only; omega⟩
  · obtain ⟨-, τ, hτ, e1, e2, -⟩ := Stop.take_tags ht hhead hse.2.2 j
      (by rw [hse.2.1]; exact Finset.mem_erase.2 ⟨hja, dealers_subset _ hjD⟩) hjC
    obtain ⟨b, hb, n, y, -, -, rfl⟩ := (hw.tags τ).1 hτ
    simp only at e1 e2
    have hpast : b.transcript.past = b.transcript.past.take (b.transcript.past.length - n) ++ a.transcript.past := by
      rw [← e2]
      exact (List.take_append_drop _ _).symm
    have hbt : b.transcript.task = a.transcript.task := by rw [← e2]; rfl
    have hbdg : b.transcript = ⟨a.transcript.task, b.transcript.past.take (b.transcript.past.length - n) ++ a.transcript.past⟩ := by
      rw [← hpast, ← hbt]
    obtain ⟨xs, hxs⟩ : ∃ xs, b.transcript = ⟨a.transcript.task, xs ++ a.transcript.past⟩ := ⟨_, hbdg⟩
    have hbr : b.transcript.sid = some I := by rw [hxs, Stop.rid_append _ hne, hI]
    have hbh : Stop.heard ρ b = some (seen, γ ++ xs.reverse) := by
      rw [Stop.heard, hxs]
      simp only [hk1, if_true, Stop.trace_append _ hd, Option.map_some]
    exact ⟨b, hnew, hb, hbr, e1 ▸ hjD', e1 ▸ hjC, _, hbh, by simp only [List.length_append]; omega⟩
theorem Stop.blindDone_help : ∀ (G : Setup) (ρ : Task G → Plan) (I : SessionId G) (v : ℕ) (D : MoulinMajority.Check.Kp → Table G),
    G.Ok → Fitting ρ → I.1.slots = 0 → I.1.receivers = ∅ → ∀ (w : World G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (κ : PrepResult G),
    Stop.InFamily ρ I v D w → w.runs[c]? = some a → (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I →
    ¬ w.DeadAt I → ¬ Stop.Comes ρ w I v a r p →
    a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p ≠ some (.inr (.done κ)) := by
  intro G ρ I v D hG _ hk0 hn w c r p a κ hw hc hrid _ _ ht
  obtain ⟨b, hb⟩ := Stop.lister_of_done hG hw.1 hc ht hrid hk0 hn v
  exact hw.2.2.2 b hb
end MoulinHelped.Adaptive
