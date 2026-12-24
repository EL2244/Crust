-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.Chain`.
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
import MoulinMajority.Adaptive.Static.Proof.Packed.StopPlan
import MoulinMajority.Adaptive.Static.Proof.Soundness.ChainAlg
import MoulinMajority.Adaptive.Static.Proof.Soundness.ChainBase
import MoulinMajority.Adaptive.Static.Proof.Soundness.ChainList
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} {ρ : Task G → Plan} {w : World G}

theorem Stop.rid_task {d : Transcript G} {I : SessionId G} (h : d.sid = some I) : I.1 = d.task := by
  simp only [Transcript.sid, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl
theorem Stop.chain (packed : Packed.Halt.Chain) : Stop.Chain := by
  intro G ρ w hG hρ hw ⟨c, a, k, r, l, κ, h1, hk, hκ, ⟨p, ht⟩, hn, hpass, hS⟩
  by_cases hk0 : a.transcript.task.slots = 0
  swap
  · exact packed G ρ w hG hρ hw c a k r l κ p hk0 h1 hk hκ ht hpass hS
  have hnew : a.transcript.task.receivers = ∅ := by
    by_contra h
    exact hS ⟨fun _ h' => absurd h' h, fun e => absurd hk0 e⟩
  obtain ⟨out, seen, γ, hd, hc⟩ := Stop.lock_of_pass hw h1 hk hκ hk0 hnew
  have hS' : ¬ w.Sound ρ a.transcript := fun hs => hS (Stop.sound_cons hk0 hd r hs)
  have hm := Stop.locked_mates hw h1 hk ht hκ hk0 hnew hpass
  have ha : a ∈ w.runs := List.mem_of_getElem? h1
  have hok : a.transcript.task.Ok := ((hw.runs c a h1).task).1
  have hl := Stop.listed hG hw hd hc hok hk0 hnew fun j hj => let ⟨b, hb, e, hL, _⟩ := hm j hj; ⟨b, hb, e, hL⟩
  obtain ⟨v, hv, hbad⟩ := Stop.bad_of_checked' hG hw hd hc hok hk0 hnew hl hS'
  have hne : a.transcript.past ≠ [] := by intro e; rw [e] at hn; simp at hn
  obtain ⟨I, hI, kk, hkk, hridAt⟩ := Stop.table_of_run hw h1 hne
  have hIt : I.1 = a.transcript.task := Stop.rid_task hI
  have hγ : γ.length = 6 := Stop.checked_length hc
  obtain ⟨j, hjD, hjC⟩ : ∃ j ∈ a.transcript.task.dealers.toFinset, j ∉ G.corrupt := by
    have h0 := dealers_honest hG hok
    have h2 := (width_eq hG hok).2.1
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < #(a.transcript.task.dealers.toFinset \ G.corrupt))
    exact ⟨j, (Finset.mem_sdiff.1 hj).1, (Finset.mem_sdiff.1 hj).2⟩
  have hjO : j ∈ a.transcript.task.parties \ G.corrupt := Finset.mem_sdiff.2 ⟨dealers_subset _ hjD, hjC⟩
  obtain ⟨b, hb, hbd, -, -⟩ := hm j hjO
  have hbm := mate_spec hb
  have hheard : ∀ b' : PrepRun G, b'.transcript = a.transcript → Stop.heard ρ b' = some (seen, γ) := by
    intro b' e
    simp [Stop.heard, e, hd, hk0]
  refine ⟨kk, hkk, I, hridAt, v, hv, ⟨b, ?_⟩, ?_⟩
  · refine ⟨by rw [hIt]; exact hnew, hbm.1, by rw [hbd]; exact hI, by rw [hIt, hbm.2.1, Task.listers_plain hk0]; simpa using hjD,
      by rw [hbm.2.1]; exact hjC, (seen, γ), hheard b hbd, ?_⟩
    simp only [Stop.place]
    split_ifs <;> omega
  · rintro (⟨b', hb', hr', hdead⟩ | ⟨L, hL, hnb⟩)
    · obtain ⟨hso, hsc, hmate⟩ := Stop.run_mate hw hb' hr' a.transcript hI
      rw [hnew, Finset.union_empty] at hso
      obtain ⟨b'', hb'', e'', hL'', hnamed⟩ := hm b'.party (Finset.mem_sdiff.2 ⟨hso, hsc⟩)
      have hbb : b'' = b' := by
        have : w.peerRun a.transcript b'.party = some b'' := hb''
        rw [hmate] at this
        exact (Option.some.inj this).symm
      subst hbb
      rcases hdead with ⟨-, hnl⟩ | ⟨-, i, hi, hne', hn'⟩
      · exact hnl hL''
      · rw [e''] at hi
        exact hn' (hnamed i hi hne')
    · obtain ⟨-, hLm, hLr, -, -, -⟩ := hL
      obtain ⟨hso, hsc, hmate⟩ := Stop.run_mate hw hLm hLr a.transcript hI
      rw [hnew, Finset.union_empty] at hso
      obtain ⟨b'', hb'', e'', -, -⟩ := hm L.party (Finset.mem_sdiff.2 ⟨hso, hsc⟩)
      have hbb : b'' = L := by
        have : w.peerRun a.transcript L.party = some b'' := hb''
        rw [hmate] at this
        exact (Option.some.inj this).symm
      subst hbb
      exact hnb ⟨(seen, γ), hheard _ e'', by rw [e'', if_neg (not_not.2 hk0)]; exact hbad⟩
end MoulinMajority.Adaptive
