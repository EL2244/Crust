-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.StayGrow`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Mate
import MoulinMajority.Adaptive.Static.Proof.PostBack
import MoulinMajority.Adaptive.Static.Proof.Soundness.StayWalk
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {w w' : World G}

theorem Stop.mem_tables (hw : w.Tidy ρ) {c : ℕ} {b : PrepRun G} (hc : w.runs[c]? = some b) (hne : b.transcript.past ≠ [])
    {I : SessionId G} (hr : b.transcript.sid = some I) : I ∈ w.tables.map (·.1) := by
  have hidx := ((hw.runs c b hc).mate hne).2
  simp [World.index, hr] at hidx
  obtain ⟨x, hx⟩ := hidx
  exact List.mem_map.2 ⟨(I, x), hx, rfl⟩
theorem Stop.holds_grow (hw : w.Tidy ρ) (hw' : w'.Tidy ρ) (g : w.Grows w') {d : Transcript G} {j : Party G}
    {b : PrepRun G} (hb : w.peerRun d j = some b) (h2 : 2 ≤ b.transcript.past.length)
    (h10 : b.transcript.task.slots ≠ 0 → 10 ≤ b.transcript.past.length) : w'.holds d j = w.holds d j := by
  obtain ⟨hbm, hbs, hbr, hbe⟩ := mate_spec hb
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hbm
  obtain ⟨b', hb', s1, s2, ⟨xs, hxs⟩, -, s5, s6, -, -⟩ := g.runs c b hc
  have hne : b.transcript.past ≠ [] := by intro h; simp [h] at h2
  have hdg : b'.transcript = ⟨b.transcript.task, xs ++ b.transcript.past⟩ := by
    rcases e : b'.transcript with ⟨t', p'⟩
    rw [e] at s2 hxs
    simp only at s2 hxs
    rw [s2, hxs]
  have hr' : b'.transcript.sid = b.transcript.sid := by rw [hdg]; exact Stop.rid_append xs hne
  have hm' : w'.peerRun d j = some b' := mate_eq hw' (List.mem_of_getElem? hb') (s1.trans hbs) (hr' ▸ hbr) (hr'.trans hbe)
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 hbr
  have hmem := Stop.mem_tables hw hc hne hI
  have hl : w'.tables.lookup I = w.tables.lookup I := post_lookup_suffix hw'.tables g.tables hmem
  have hh := g.handed hc hb' (by split_ifs with e; exacts [h2, h10 e])
  simp only [World.holds, hm', hb, Option.elim, World.own, hr', hI, Option.bind_some, hl, s1, s5 hne, hh, (s6 h2).2]
end MoulinMajority.Adaptive
