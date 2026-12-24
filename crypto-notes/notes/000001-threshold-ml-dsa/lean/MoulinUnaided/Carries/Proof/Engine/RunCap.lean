import Moulin.Proof.Engine.RunCap
import MoulinUnaided.Carries.Proof.Engine.RunCapCount
import MoulinUnaided.Carries.Proof.Engine.RunWhole
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {μ : Mode F} {w : World G}
theorem ReachC.ripe_reply (hG : G.Ok) (h : ReachC ρ s μ w) (hμ : μ.Opening ρ s) (h4 : μ.Once ρ s) {c : ℕ} {a : Run G} {k r}
    (ha : w.runs[c]? = some a) (hw : a.wait = some (some .four, k)) (hr : w.Admits c a (some .four) r) : w.Ripe a.dg := by
  have hm := List.mem_of_getElem? ha
  obtain ⟨r, ht⟩ := Option.isSome_iff_exists.1 (((h.counted hμ h4).left a hm _ k hw).1 rfl)
  refine ⟨?_, (hr.2 _ rfl).near, h.nearTagged_one hμ hm (h.four_late hμ hm hw)⟩
  rw [Task.new, ht]
  exact honest_of_quorum hG subset_rfl ((h.sane.seat a hm).1.1 r ht)
theorem ReachC.fours (hG : G.Ok) (h : ReachC ρ s μ w) (hμ : μ.Opening ρ s) (h4 : μ.Once ρ s) :
    (w.fours.map (·.1)).Nodup ∧ ∀ d ∈ w.fours.map (·.1), w.Ripe d ∧ d.near = d := by
  induction h with
  | empty => exact ⟨.nil, nofun⟩
  | @step x w w' hw hm ih =>
    have key {l : List (Digest G × Coin)} (e : w'.fours = l) (h : (l.map (·.1)).Nodup ∧ ∀ d ∈ l.map (·.1), w.Ripe d ∧ d.near = d) :
        (w'.fours.map (·.1)).Nodup ∧ ∀ d ∈ w'.fours.map (·.1), w'.Ripe d ∧ d.near = d := e ▸ ⟨h.1, fun d hd =>
      ⟨⟨(h.2 d hd).1.1, nearTagged_of_suffix hm.grows.tags (h.2 d hd).1.2.1, nearTagged_of_suffix hm.grows.tags (h.2 d hd).1.2.2⟩,
        (h.2 d hd).2⟩⟩
    have four {d g w1} (hd : w.Ripe d) (hf : w.Fourth d g w1) :
        (w1.fours.map (·.1)).Nodup ∧ ∀ d ∈ w1.fours.map (·.1), w.Ripe d ∧ d.near = d := by
      rcases hf with ⟨-, rfl⟩ | ⟨hn, rfl⟩
      · exact ih
      · exact ⟨List.nodup_cons.2 ⟨not_mem_of_lookup hn, ih.1⟩, List.forall_mem_cons.2 ⟨⟨hd.near, d.near_near⟩, ih.2⟩⟩
    have after (w1 : World G) c a y : (w1.after μ c a y).2.fours = w1.fours := by
      obtain ⟨_, _, e, -⟩ := after_wait (μ := μ) w1 c a y; rw [e]
    cases hm with
    | four h0 h1 h2 hf => exact key rfl (four ⟨h0, h1.near, h2⟩ hf)
    | start => exact key (after ..) ih
    | reply ha hk hA hf =>
      refine key (after ..) ?_
      split at hf
      next he => subst he; exact four (hw.ripe_reply hG hμ h4 ha hk hA) hf
      next => exact hf.2 ▸ ih
    | _ => exact key rfl ih
theorem ReachC.fours_lt_coin (hG : G.Ok) (h : ReachC ρ s μ w) (hμ : μ.Opening ρ s) (h4 : μ.Once ρ s) {d : Digest G}
    (h0 : (d.1.new \ G.C).Nonempty) (ht : w.NearTagged .four d) (h1 : w.NearTagged .one d.rid)
    (hn : w.fours.lookup d.near = none) : w.fours.length < G.R := by
  simpa [Nat.succ_le_iff] using ripe_le hG h.sane (h.counted hμ h4)
    (List.nodup_cons.2 ⟨not_mem_of_lookup hn, (h.fours hG hμ h4).1⟩)
    (List.forall_mem_cons.2 ⟨⟨World.Ripe.near ⟨h0, ht, h1⟩, d.near_near⟩, (h.fours hG hμ h4).2⟩)
end Moulin.Engine
