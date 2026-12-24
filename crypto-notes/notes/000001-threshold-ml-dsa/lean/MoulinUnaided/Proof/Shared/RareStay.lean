import Moulin.Proof.Engine.RedrawLogStay
import MoulinUnaided.Proof.Shared.RunBase
import MoulinUnaided.Proof.Whole.Crs.ChainRuns
open Moulin.Engine MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical Finset Moulin.Engine.Redraw
open MoulinUnaided.Whole.CrsLayer.Chain (Tame)
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {μ : Mode F} {w w' : World G} {x : Move F}
theorem given_stays (hg : Tame ρ w) (hm : Engine.Shared.Moves ρ S μ x w w') {c : ℕ}
    {a b : Run G} (ha : w.runs[c]? = some a) (h2 : 2 ≤ a.dg.2.length) (hb : w'.runs[c]? = some b) : b.given = a.given := by
  cases hm with
  | stay => rw [ha] at hb; cases hb; rfl
  | start =>
    rw [after_eq, List.getElem?_set_ne (by have := (List.getElem?_eq_some_iff.1 ha).1; omega)] at hb
    simp only [World.push, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1] at hb
    rw [ha] at hb; cases hb; rfl
  | @reply _ c₀ a₀ e k r held off g w₁ y h1 h2' h3 h4 h5 =>
    have hr₁ : w₁.runs = w.runs := by split at h4; exact fourth_runs h4; rw [h4.2]
    rw [after_eq, hr₁] at hb
    by_cases hc : c = c₀
    · subst hc
      obtain rfl : a₀ = a := Option.some.inj (h1.symm.trans ha)
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1] at hb; cases hb
      rw [(runAfter_same _ _).2.2.2.2.1]
      obtain ⟨left, -, hW, -⟩ := hg.waits a₀ (List.mem_of_getElem? h1) e k h2'
      have hne : e ≠ some .one := fun h => by have := hW.one.1 h; omega
      simp [World.heard, hne]
    · rw [List.getElem?_set_ne (Ne.symm hc), ha] at hb; cases hb; rfl
  | @refuse _ c₀ a₀ _ _ _ h1 _ =>
    simp only [World.drop] at hb
    by_cases hc : c = c₀
    · subst hc; rw [h1] at ha; cases ha
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1] at hb; cases hb; rfl
    · rw [List.getElem?_set_ne (Ne.symm hc), ha] at hb; cases hb; rfl
  | @audit _ c₀ a₀ h1 _ =>
    simp only [World.drop] at hb
    by_cases hc : c = c₀
    · subst hc; rw [h1] at ha; cases ha
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1] at hb; cases hb; rfl
    · rw [List.getElem?_set_ne (Ne.symm hc), ha] at hb; cases hb; rfl
  | four _ _ _ h4 => rw [fourth_runs h4, ha] at hb; cases hb; rfl
  | pass => rw [ha] at hb; cases hb; rfl
theorem ready_long (hg : Tame ρ w) {d : Digest G} (hd : w.Ripe d) : 2 ≤ d.2.length := by
  obtain ⟨⟨j, hj⟩, h4, -⟩ := hd
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (h4 j hj)
  obtain ⟨hm, -, he, hdg⟩ := World.nearTag_some hτ
  have := hg.length τ hm (by rw [he]; nofun)
  rwa [if_neg (by rw [he]; nofun), Digest.length_of_near hdg] at this
theorem points_stay₀ (hg : Tame ρ w) (hm : Engine.Shared.Moves ρ S μ x w w')
    {d : Digest G} (hd : w.Ripe d) (s : Crs G) : w'.points ρ s d none = w.points ρ s d none := by
  have hne : d.2 ≠ [] := fun h => by have := ready_long hg hd; rw [h] at this; simp at this
  have sane' := hg.sane.moves hm.base
  have hs : ∀ j ∈ d.1.old \ G.C, w'.nearTag .one d.rid j = w.nearTag .one d.rid j := by
    intro j hj
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (hd.2.2 j (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩))
    rw [hτ, nearTag_stays hg.sane hm.base (rid_ne_nil hne) hτ]
  have hp : (w'.runs.find? fun a => decide (a.Leads ∧ a.dg.rid.near = d.rid.near)).elim 0 (·.parts ρ s) =
      (w.runs.find? fun a => decide (a.Leads ∧ a.dg.rid.near = d.rid.near)).elim 0 (·.parts ρ s) := by
    rcases hh : (honest d.1.old).head? with _ | h
    · have none_w : ∀ w₀ : World G, (w₀.runs.find? fun a => decide (a.Leads ∧ a.dg.rid.near = d.rid.near)) = none := fun w₀ => by
        rw [List.find?_eq_none]; intro a _ hpa; simp only [decide_eq_true_eq] at hpa
        obtain ⟨hl, hr⟩ := hpa
        have : a.dg.1 = d.1 := Digest.fst_of_near (d := a.dg.rid) (d' := d.rid) hr
        unfold Run.Leads at hl; rw [this, hh] at hl; cases hl
      rw [none_w w', none_w w]
    · have hhm := Moulin.Engine.mem_of_head hh
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1
        (hd.2.2 h (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hhm).1, (mem_sdiff.1 hhm).2⟩))
      obtain ⟨c₂, a₂, hc₂, hseat, htask, -, hne₂, hr₂, -⟩ := nearTag_run hg.sane (rid_ne_nil hne) hτ
      rw [rid_rid] at hr₂
      have htask' : a₂.dg.1 = d.1 := htask
      have hl₂ : a₂.Leads := by unfold Run.Leads; rw [htask', hh, hseat]
      have uniq : ∀ (w₀ : World G), w₀.Sane ρ → ∀ a₀, w₀.runs[c₂]? = some a₀ → a₀.party = h → a₀.dg.rid.near = d.rid.near →
          ∀ k b, w₀.runs[k]? = some b → decide (b.Leads ∧ b.dg.rid.near = d.rid.near) = true → k = c₂ := by
        intro w₀ hw₀ a₀ ha₀ hs₀ hr₀ k b hb hpb
        obtain ⟨hlb, hrb⟩ := of_decide_eq_true hpb
        have : b.dg.1 = d.1 := Digest.fst_of_near (d := b.dg.rid) (d' := d.rid) hrb
        unfold Run.Leads at hlb; rw [this, hh] at hlb; cases hlb
        exact unique_rid hw₀ ha₀ hb (by rw [hs₀]) hr₀ hrb hne
      obtain ⟨b₂, hb₂, hlat⟩ := (hm.base.grows).runs c₂ a₂ hc₂
      have hr₃ : b₂.dg.rid.near = d.rid.near := Run.Later.rid hlat hne₂ ▸ hr₂
      rw [find?_of_unique hc₂ (decide_eq_true ⟨hl₂, hr₂⟩) (uniq w hg.sane a₂ hc₂ hseat hr₂),
        find?_of_unique hb₂ (decide_eq_true ⟨(Run.Later.leads hlat).2 hl₂, hr₃⟩)
          (uniq w' sane' b₂ hb₂ (hlat.seat.trans hseat) hr₃)]
      exact Run.Later.parts hlat hne₂
  simp only [World.points, World.dealt, point_congr hs hp]
theorem holds_stay₀ (hg : Tame ρ w) (hm : Engine.Shared.Moves ρ S μ x w w')
    {d : Digest G} (hd : w.Ripe d) {j : Party G} (hj : j ∈ d.1.new \ G.C) : w'.holds d j = w.holds d j := by
  have hne : d.2 ≠ [] := fun h => by have := ready_long hg hd; rw [h] at this; simp at this
  have sane' := hg.sane.moves hm.base
  unfold World.holds; rw [if_pos (mem_sdiff.1 hj).1, if_pos (mem_sdiff.1 hj).1]
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (hd.2.1 j hj)
  obtain ⟨c₃, b, hc₃, hseat, -, -, hneb, hrb, hlen⟩ := nearTag_run hg.sane hne hτ
  replace hlen : 2 ≤ b.dg.2.length := le_trans (ready_long hg hd) hlen
  have uniq : ∀ (w₀ : World G), w₀.Sane ρ → ∀ a₀, w₀.runs[c₃]? = some a₀ → a₀.party = j → a₀.dg.rid.near = d.rid.near →
      ∀ k b', w₀.runs[k]? = some b' → decide (b'.party = j ∧ b'.dg.rid.near = d.rid.near) = true → k = c₃ := by
    intro w₀ hw₀ a₀ ha₀ hs₀ hr₀ k b' hb' hp
    obtain ⟨hs', hr'⟩ := of_decide_eq_true hp
    exact unique_rid hw₀ ha₀ hb' (by rw [hs', hs₀]) hr₀ hr' hne
  obtain ⟨b₂, hb₂, hlat⟩ := (hm.base.grows).runs c₃ b hc₃
  have hr₃ : b₂.dg.rid.near = d.rid.near := Run.Later.rid hlat hneb ▸ hrb
  rw [find?_of_unique hc₃ (decide_eq_true ⟨hseat, hrb⟩) (uniq w hg.sane b hc₃ hseat hrb),
    find?_of_unique hb₂ (decide_eq_true ⟨hlat.seat.trans hseat, hr₃⟩) (uniq w' sane' b₂ hb₂ (hlat.seat.trans hseat) hr₃)]
  exact given_stays hg hm hc₃ hlen hb₂
theorem points_stay (hg : Tame ρ w) (hm : Engine.Shared.Moves ρ S μ x w w') {d : Digest G} (hd : w.Ripe d) (s : Crs G) :
    w'.points ρ s d = w.points ρ s d := by
  funext o
  rcases o with _ | j
  · exact points_stay₀ hg hm hd s
  show w'.holds d j = w.holds d j
  by_cases hj : j ∈ d.1.new
  swap
  · have hne : d.2 ≠ [] := fun h => by have := ready_long hg hd; rw [h] at this; simp at this
    unfold World.holds
    rw [if_neg hj, if_neg hj]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (hd.2.2 i (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2⟩))
    rw [hτ, nearTag_stays hg.sane hm.base (rid_ne_nil hne) hτ]
  by_cases hc : j ∈ G.C
  swap
  · exact holds_stay₀ hg hm hd (mem_sdiff.2 ⟨hj, hc⟩)
  have no {v : World G} (h : v.Sane ρ) : (v.runs.find? fun a => a.party = j ∧ a.dg.rid.near = d.rid.near) = none :=
    List.find?_eq_none.2 fun a ha q => (mem_sdiff.1 (h.seat a ha).2).2 ((of_decide_eq_true q).1 ▸ hc)
  simp only [World.holds, if_pos hj, no hg.sane, no (hm.sane hg.sane)]
end MoulinUnaided.Whole.CrsLayer.Fourth
