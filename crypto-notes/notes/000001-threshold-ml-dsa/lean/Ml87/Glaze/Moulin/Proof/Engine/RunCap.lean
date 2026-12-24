import Ml87.Glaze.Moulin.Proof.Engine.RunCapCount
import Ml87.Glaze.Moulin.Proof.Engine.RunWhole
-- A copy of `Moulin.Proof.Engine.RunCap`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {μ : Mode F} {w : World G}
def World.Ripe (w : World G) (d : Digest G) : Prop := (d.1.new \ G.C).Nonempty ∧ w.NearTagged .four d ∧ w.NearTagged .one d.rid
theorem nearTag_mem {e d j} (h : (w.nearTag e d j).isSome) : ∃ τ ∈ w.tags, τ.party = j ∧ τ.echo = e ∧ τ.dg.near = d.near :=
  World.nearTag_isSome.1 h
theorem World.Ripe.near {d : Digest G} (h : w.Ripe d) : w.Ripe d.near :=
  ⟨by simpa using h.1, World.nearTagged_near.2 h.2.1, h.2.2.of_near d.near_rid_near.symm⟩
theorem honest_of_quorum (hG : G.Ok) {P : Finset (Party G)} {r} (hP : P ⊆ G.on r) (ht : G.t r ≤ #P) : (P \ G.C).Nonempty := by
  rw [sdiff_nonempty]
  exact fun h => ((card_le_card (subset_inter hP h)).trans_lt (hG.2 r).2.2.2.1).not_ge ht
theorem honest_old (hG : G.Ok) {t : Task G} (h : t.Ok) : (t.old \ G.C).Nonempty := by
  obtain ⟨k⟩ := t
  cases k with
  | make r => exact honest_of_quorum hG subset_rfl (h.1 r rfl)
  | batch P home no K => exact honest_of_quorum hG h.2.1 h.2.2.1
  | hand P home no r => exact honest_of_quorum hG h.2.1 h.2.2.1
theorem World.Ripe.run (hG : G.Ok) (hs : w.Sane ρ) (hc : w.Counted) {d} (h : w.Ripe d) :
    ∃ b ∈ w.runs, (b.Leads ∧ b.dg.1.to.isSome) ∧ b.dg.rid.near = d.rid.near := by
  obtain ⟨⟨j, hj⟩, h4, h1⟩ := h
  obtain ⟨τ, hτ, -, e1, e0⟩ := nearTag_mem (h4 j hj)
  obtain ⟨a, ha, -, e2, -⟩ := hs.tags τ hτ
  have hne : honest d.1.old ≠ [] := by
    obtain ⟨i, hi⟩ := honest_old hG (Digest.fst_of_near e0 ▸ e2 ▸ (hs.seat a ha).1)
    exact List.ne_nil_of_mem ((mem_sort _).2 hi)
  have hh := (mem_sort _).1 (List.head_mem hne)
  obtain ⟨τ', hτ', e3, -, e4⟩ := nearTag_mem (h1 _ (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hh).1, (mem_sdiff.1 hh).2⟩))
  have hd : d.2 ≠ [] := fun e => hc.late τ hτ e1 (List.eq_nil_of_length_eq_zero (by rw [Digest.length_of_near e0, e]; rfl))
  have hl : τ'.dg.2.length = 1 := by rw [Digest.length_of_near e4, Digest.rid, List.getLast?_eq_some_getLast hd]; rfl
  obtain ⟨b, hb, e5, e6, -, -, e7⟩ := hs.run_of_tag hτ' fun e => by simp [e] at hl
  have e8 : b.dg.1 = d.1 := e6.trans (Digest.fst_of_near (d' := d.rid) e4)
  refine ⟨b, hb, ⟨?_, ?_⟩, ?_⟩
  · rw [Run.Leads, e5, e3, e8]; exact List.head?_eq_some_head hne
  · have := (mem_sdiff.1 hj).1
    rw [e8]; cases ht : d.1.to <;> simp_all [Task.new]
  · obtain ⟨r, hr⟩ := List.length_eq_one_iff.1 hl
    rw [e7, ← e4]; congr 1; exact Prod.ext rfl (by simp [Digest.rid, hr])
theorem ripe_le (hG : G.Ok) (hs : w.Sane ρ) (hc : w.Counted) {l : List (Digest G)} (hl : l.Nodup)
    (h : ∀ d ∈ l, w.Ripe d ∧ d.near = d) :
    l.length ≤ G.R := by
  choose f hf using fun d : {d // d ∈ l} => (h d.1 d.2).1.run hG hs hc
  have hi : Function.Injective f := fun d d' e => by
    have hr : d.1.rid.near = d'.1.rid.near := (hf d).2.2.symm.trans (e ▸ (hf d').2.2)
    have ht : d.1.1 = d'.1.1 := Digest.fst_of_near (d := d.1.rid) (d' := d'.1.rid) hr
    obtain ⟨⟨j, hj⟩, h4, -⟩ := (h d.1 d.2).1
    obtain ⟨τ, hτ, e1, e2, e3⟩ := nearTag_mem (h4 j hj)
    obtain ⟨τ', hτ', e4, e5, e6⟩ := nearTag_mem ((h d'.1 d'.2).1.2.1 j (ht ▸ hj))
    obtain ⟨-, -, -, -, -, -, -, e7⟩ := hs.tags_near hτ hτ' (e1.trans e4.symm) (hc.late τ hτ e2)
      (by rw [Digest.rid_of_near e3, Digest.rid_of_near e6, hr])
    exact Subtype.ext (by rw [← (h d.1 d.2).2, ← (h d'.1 d'.2).2, ← e3, ← e6, hc.once τ hτ τ' hτ' e2 e5 (e1.trans e4.symm) e7])
  refine le_trans ?_ hs.cap
  rw [List.countP_eq_length_filter, ← List.length_attach (l := l), ← List.length_map f]
  refine (List.subperm_of_subset ((List.nodup_attach.2 hl).map hi) fun b hb => ?_).length_le
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hb
  exact List.mem_filter.2 ⟨(hf d).1, decide_eq_true (hf d).2.1⟩
theorem Reach.ripe_reply (hG : G.Ok) (h : Reach ρ s μ w) (hμ : μ.Opening ρ s) (h4 : μ.Once ρ s) {c : ℕ} {a : Run G} {k r}
    (ha : w.runs[c]? = some a) (hw : a.wait = some (some .four, k)) (hr : w.Admits c a (some .four) r) : w.Ripe a.dg := by
  have hm := List.mem_of_getElem? ha
  obtain ⟨r, ht⟩ := Option.isSome_iff_exists.1 (((h.counted hμ h4).left a hm _ k hw).1 rfl)
  refine ⟨?_, (hr.2 _ rfl).near, h.nearTagged_one hμ hm (h.four_late hμ hm hw)⟩
  rw [Task.new, ht]
  exact honest_of_quorum hG subset_rfl ((h.sane.seat a hm).1.1 r ht)
theorem not_mem_of_lookup {d : Digest G} (h : w.fours.lookup d = none) : d ∉ w.fours.map (·.1) := fun hm => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
  simpa using List.lookup_eq_none_iff.1 h p hp
theorem Reach.fours (hG : G.Ok) (h : Reach ρ s μ w) (hμ : μ.Opening ρ s) (h4 : μ.Once ρ s) :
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
theorem Reach.fours_lt_coin (hG : G.Ok) (h : Reach ρ s μ w) (hμ : μ.Opening ρ s) (h4 : μ.Once ρ s) {d : Digest G}
    (h0 : (d.1.new \ G.C).Nonempty) (ht : w.NearTagged .four d) (h1 : w.NearTagged .one d.rid)
    (hn : w.fours.lookup d.near = none) : w.fours.length < G.R := by
  simpa [Nat.succ_le_iff] using ripe_le hG h.sane (h.counted hμ h4)
    (List.nodup_cons.2 ⟨not_mem_of_lookup hn, (h.fours hG hμ h4).1⟩)
    (List.forall_mem_cons.2 ⟨⟨World.Ripe.near ⟨h0, ht, h1⟩, d.near_near⟩, (h.fours hG hμ h4).2⟩)
end Moulin.Engine
