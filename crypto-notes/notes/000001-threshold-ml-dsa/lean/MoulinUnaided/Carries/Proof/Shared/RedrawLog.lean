import MoulinUnaided.Carries.Proof.Shared.RedrawLogGood
import MoulinUnaided.Carries.Proof.Shared.RedrawLogStay
import MoulinUnaided.Carries.Proof.Shared.RedrawObey
import MoulinUnaided.Carries.Proof.Shared.RunWhole
import MoulinUnaided.Proof.Shared.RedrawLog
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u : Secrets}
variable {w w' : World G} {x : Move F} {μ : Mode F}
theorem moves_modeC {b b' : Bool} (h : MovesC ρ S (modeC ρ S π i u b) x w w') : MovesC ρ S (modeC ρ S π i u b') x w w' := by
  cases h with
  | stay => exact .stay _ _
  | start h1 h2 h3 => exact MovesC.start (μ := modeC ρ S π i u b') h1 h2 h3
  | reply h1 h2 h3 h4 h5 => exact MovesC.reply (μ := modeC ρ S π i u b') h1 h2 h3 h4 h5
  | refuse h1 h2 => exact .refuse h1 h2
  | audit h1 h2 => exact .audit h1 h2
  | four h1 h2 h3 h4 => exact .four h1 h2 h3 h4
  | pass h1 h2 h3 h4 h5 => exact .pass h1 h2 h3 h4 h5
variable (h : ReachC ρ S (modeC (F := F) ρ S π i u false) w)
include h
theorem loggedC {c : ℕ} {a : Run G} (ha : w.runs[c]? = some a) : ∃ hs, Logged ρ (S a.dg.1) i u w c a hs :=
  (goodC h).log c a ha
theorem gate_seatC {d j} (ht : (w.tag .final d j).isSome) :
    ∃ b ∈ w.runs, b.party = j ∧ b.dg.held j = d.held j ∧ b.kept.isSome := by
  obtain ⟨τ, hm, h1, he, h3⟩ := World.tag_isSome.1 ht
  obtain ⟨b, hb, hs, hd, hk⟩ := ((goodC h).tags τ hm).2.2 he
  exact ⟨b, hb, hs.trans h1, hd ▸ h3, hk⟩
theorem gate_runC {d j} (ht : (w.tag .final d j).isSome) (hj : j ∈ d.1.old) :
    ∃ b ∈ w.run d j, b ∈ w.runs ∧ b.kept.isSome := by
  obtain ⟨τ, hm, rfl, he, rfl⟩ := (World.tag_isSome_old hj).1 ht
  obtain ⟨b, hb, hs, hd, hk⟩ := ((goodC h).tags τ hm).2.2 he
  have hne : τ.dg.2 ≠ [] := fun h0 => by
    have := h.kept_late (opening_modeC false) hb hk; rw [hd, h0] at this; simp at this
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
  refine ⟨b, find?_of_unique hc (decide_eq_true ⟨hs, hd⟩) fun k b' hb' hp => ?_, hb, hk⟩
  obtain ⟨hs', hd'⟩ := of_decide_eq_true hp
  exact unique_rid (d := τ.dg) h.sane hc hb' (hs'.trans hs.symm) (by rw [hd]) (by rw [hd']) hne
theorem ready_of_replyC (hG : G.Ok) {c : ℕ} {a : Run G} {k r} (ha : w.runs[c]? = some a) (hw : a.wait = some (some .four, k))
    (hr : w.Admits c a (some .four) r) : Ready w a.dg := by
  have hm := List.mem_iff_getElem?.2 ⟨c, ha⟩
  obtain ⟨hs, hl⟩ := loggedC h ha
  obtain ⟨m, he, hp, -⟩ := hl.wait _ k hw
  exact ⟨new_nonempty hG (h.sane.seat a hm).1 (hp.1.2.2.1 he.symm).1, (hr.2 _ rfl).near,
    h.nearTagged_one (opening_modeC false) hm (h.four_late (opening_modeC false) hm hw)⟩
theorem ready_of_fourC (hG : G.Ok) {d g} (hd : w.fours.lookup d = some g) : Ready w d := by
  induction h with
  | empty => cases hd
  | @step x w w' hR hm ih =>
    refine ready_stayC hm ?_
    have fourth : ∀ {d' g' w₁}, w.Fourth d' g' w₁ → Ready w d' → w₁.fours.lookup d = some g → Ready w d := by
      rintro d' g' w₁ (⟨-, rfl⟩ | ⟨-, rfl⟩) hr hl
      · exact ih hl
      · by_cases e : d = d'.near
        · exact hr.of_near (by rw [e, Digest.near_near])
        · have e' : (d == d'.near) = false := by simpa using e
          simp only [List.lookup, e'] at hl; exact ih hl
    cases hm with
    | start => rw [after_fours] at hd; exact ih hd
    | reply h1 h2 h3 h4 =>
      rw [after_fours] at hd; split at h4
      · rename_i he; subst he; exact fourth h4 (ready_of_replyC hR hG h1 h2 h3) hd
      · rw [h4.2] at hd; exact ih hd
    | four h1 h2 h3 h4 => exact fourth h4 ⟨h1, h2.near, h3⟩ hd
    | _ => exact ih hd
theorem points_stayC (hm : MovesC ρ S (modeC ρ S π i u false) x w w') {d} (hd : Ready w d) : Ready w' d ∧
    w'.points ρ (S d.1) d none = w.points ρ (S d.1) d none ∧ ∀ j ∈ d.1.new \ G.C, w'.holds d j = w.holds d j :=
  ⟨ready_stayC hm hd, points_stay₀C (goodC h) hm hd _, fun _ hj => holds_stay₀C (goodC h) hm hd hj⟩
theorem under_ridC {b : Run G} (hb : b ∈ w.runs) (hu : Under i b.dg) (h2 : 2 ≤ b.dg.2.length) :
    ∃ a ∈ w.runs[i]?, a.Leads ∧ a.dg.rid.near = b.dg.rid.near ∧ a.dg.2 ≠ [] := by
  obtain ⟨r, hr, j, hj, hn⟩ := hu
  have hne : b.dg.2 ≠ [] := fun h0 => by rw [h0] at h2; simp at h2
  have hjm := mem_sdiff.1 (Moulin.Engine.mem_of_head hj)
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1
    (h.nearTagged_one (opening_modeC false) hb h2 j (mem_sdiff.2 ⟨mem_union_left _ hjm.1, hjm.2⟩))
  obtain ⟨c, a, hc, hs, ht, -, h0, hrid, -⟩ := nearTag_run h.sane (rid_ne_nil hne) hτ
  have ht' : a.dg.1 = b.dg.1 := ht
  rw [rid_rid] at hrid
  obtain ⟨r', hl, e, -⟩ := Digest.first_of_near hrid.symm (b.dg.rid_getLast?.trans hr)
  have hc' := (h.sane.nonce c a hc r' (a.dg.rid_getLast?.symm.trans hl)).1
  rw [hs, e, hn] at hc'; cases hc'
  exact ⟨a, hc, by unfold Run.Leads; rw [ht', hs]; exact hj, hrid, h0⟩
end MoulinUnaided.Engine.Shared.Redraw
