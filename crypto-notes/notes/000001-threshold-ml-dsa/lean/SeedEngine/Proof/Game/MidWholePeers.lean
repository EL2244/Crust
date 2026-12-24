import SeedEngine.Proof.Game.MidWholeTools
/-! The honest preparers of a view on which Verdict is complete. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

open Wholes

theorem Inv.runHere (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hB : m.2.1.F.records h.rid = some B)
    (hT : m.1.tracks h.rid = some T) : RunOk X m pend i n h B T := by
  obtain ⟨B', T', e, e', r⟩ := hs.run i n h hh
  obtain rfl := Option.some.inj (e.symm.trans hB)
  obtain rfl := Option.some.inj (e'.symm.trans hT)
  exact r

theorem Inv.nameHere (hs : Inv X M m Γ pend) {rid : G.Dg} (hB : m.2.1.F.records rid = some B) (hT : m.1.tracks rid = some T) :
    NameOk X M m Γ rid B T := by
  obtain ⟨T', e', r⟩ := hs.name rid B hB
  obtain rfl := Option.some.inj (e'.symm.trans hT)
  exact r

theorem Inv.goodHere (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) : h.P.Good (M h.P) X := by
  obtain ⟨B', T', -, -, r⟩ := hs.run i n h hh
  exact (hX.good _ _ r.name.1).1

/-- If Verdict is complete, each honest preparer holds the view and has sent all rounds. -/
theorem Inv.all_hold (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hc : Complete m i h)
    (hj : j ∈ h.P.preparers) (hj' : j ∉ G.corrupt) :
    ∃ n' h', Γ.hist j n' = some h' ∧ h'.v = h.v ∧ h'.L.req = h.L.req ∧ h.P.last ≤ h'.sent := by
  obtain ⟨B, T, -, -, r⟩ := hs.run i n h hh
  by_cases e : j = i
  · subst e
    refine ⟨n, h, hh, rfl, rfl, ?_⟩
    have c := r.count
    have d := (hs.goodHere hX hh).shape.depth.trans (depth_le_last h.P)
    have l := hc.1
    split_ifs at c
    · omega
    · omega
  · obtain ⟨n', h', hh', -, hl, hg⟩ := (hs.told _ _).1 (hc.2 j (mem_erase.2 ⟨e, mem_sdiff.2 ⟨hj, hj'⟩⟩))
    obtain ⟨B', T', -, -, r'⟩ := hs.run j n' h' hh'
    obtain ⟨-, e1, -, e2⟩ := Leads.unique (hs.base.fit.tidy hs.base.good) r.name.1 r'.name.1 r.name.2.1 r'.name.2.1 r.leads
      r'.leads hg
    refine ⟨n', h', hh', e2.symm, e1.symm, ?_⟩
    rw [hl, Past.P, Past.P, e1]; omega

/-- An honest preparer with the request and view of the run `h`, which has sent all rounds. -/
structure Peer (X : G.Profile) (m : Mid G) (Γ : Ghost G) (pend : Option (G.H × ℕ)) (h : Past G) (B : G.Record) (T : G.Track)
    (j : G.H) : Prop where
  ex : ∃ n x priv vals car las sent got k e, h.P.last ≤ k ∧
    Γ.hist j n = some ⟨x, ⟨h.L.req, priv, vals, car, las, h.v, sent, got⟩, k, e⟩ ∧
    RunOk X m pend j n ⟨x, ⟨h.L.req, priv, vals, car, las, h.v, sent, got⟩, k, e⟩ B T

variable (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hc : Complete m i h)
  (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T)
include hX hs hh hc hB hT

theorem Inv.peer (hj : j ∈ h.P.preparers) (hj' : j ∉ G.corrupt) : Peer X m Γ pend h B T j := by
  obtain ⟨n', ⟨x, ⟨req, priv, vals, car, las, view, sent, got⟩, k, e⟩, hh', e1, e2, l⟩ := hs.all_hold hX hh hc hj hj'
  obtain rfl : view = h.v := e1
  obtain rfl : req = h.L.req := e2
  exact ⟨n', x, priv, vals, car, las, sent, got, k, e, l, hh', hs.runHere hh' hB hT⟩

/-- Each run of a preparer on the name has this view. -/
theorem Inv.view_eq (hh' : Γ.hist j n' = some h') (e : h'.rid = h.rid) (hj : j ∈ h'.P.preparers) : h'.v = h.v := by
  have r' := hs.runHere hh' (e ▸ hB) (e ▸ hT)
  have r := hs.runHere hh hB hT
  have q : h'.L.req = h.L.req := r'.record.2.1.symm.trans r.record.2.1
  obtain ⟨n₂, h₂, k, v, -, -⟩ := hs.all_hold hX hh hc (j := j) (by rw [Past.P, ← q]; exact hj) r'.honest.1
  obtain ⟨-, rfl⟩ := hs.same_run hX hh' k (by rw [e, Past.rid, Past.rid]; exact congrArg View.rid v.symm)
  exact v

/-- The main view is a first part of the view. -/
theorem Inv.main_upto : T.main = h.v.upto T.main.len ∧ T.main.len ≤ h.v.len := by
  rcases (hs.nameHere hB hT).main with e | ⟨j, n', h', hh', e, hj, k, l⟩
  · rw [e]; exact ⟨rfl, Nat.zero_le _⟩
  · rw [← hs.view_eq hX hh hc hB hT hh' e hj]; exact ⟨k, l⟩

/-- All honest preparers have sent the round of a place on the view. -/
theorem Inv.all_prepared {y : G.Spot} (hy : h.P.when y ≠ 0) {l : G.H} (hl : l ∈ h.P.preparers \ G.corrupt) :
    (m.1.sent (h.P.when y) (h.label (h.P.when y)) l).isSome := by
  have sh := (hs.goodHere hX hh).shape
  obtain ⟨n', x, priv, vals, car, las, sent, got, k, e, lk, hh', -⟩ :=
    (hs.peer hX hh hc hB hT (mem_sdiff.1 hl).1 (mem_sdiff.1 hl).2).ex
  have := when_le_last sh y
  exact (hs.sent _ _ _).2 ⟨n', _, hh', (mem_sdiff.1 hl).1, Nat.one_le_iff_ne_zero.2 hy, this.trans lk, this, rfl⟩

/-- All honest senders of a place have sent on the view. -/
theorem Inv.all_sent {y : G.Spot} (hy : h.P.when y ≠ 0) {l : G.H} (hl : l ∈ h.P.senders y \ G.corrupt) :
    (m.1.sent (h.P.when y) (h.label (h.P.when y)) l).isSome :=
  hs.all_prepared hX hh hc hB hT hy (sdiff_subset_sdiff (senders_sub (hs.goodHere hX hh).shape y) Subset.rfl hl)

/-- The list of an honest owner stands, and it is the true one. -/
theorem Inv.own_list {y : G.Spot} (hy : h.P.when y ≠ 0) (ho : h.P.owner y = some j) (hj : j ∉ G.corrupt)
    (hn : ∀ p a, y = .prog p → h.P.role p ≠ .note j a) :
    h.P.reply h.v.seen y = actual h.P (m.2.1.world h.rid B) (B.privs h.L.priv) h.v.seen (coinsOf h.P h.v.seen y) y ∧
    (h.P.Recorded y → T.record y = some (h.P.reply h.v.seen y)) := by
  have sh := (hs.goodHere hX hh).shape
  have hp := owner_preparer sh hy ho
  obtain ⟨n', x, priv, vals, car, las, sent, got, k, e, lk, hh', r⟩ := (hs.peer hX hh hc hB hT hp hj).ex
  have le (y) := when_le_last sh y
  have st (y) (hy : h.P.when y ≠ 0) (ho : h.P.owner y = some j) := r.stands y ho hy ((le y).trans hc.1.ge)
  obtain ⟨z, hz, hl⟩ := r.lists hp (h.P.when y) (Nat.one_le_iff_ne_zero.2 hy) ((le y).trans lk) (le y)
  obtain ⟨h1, h2⟩ := hl y rfl ho
  refine ⟨?_, fun hr => (h2 hr).trans (congrArg some (st y hy ho).symm)⟩
  have hn' : ∀ p j' a, y = .prog p → h.P.role p ≠ .note j' a := fun p j' a e c => by
    subst e
    simp only [Program.owner, c] at ho
    cases ho; exact hn p a rfl c
  have pv : B.privs h.L.priv j = priv := by simp only [Record.privs, r.record.2.2.1, Option.getD_some]
  refine (st y hy ho).trans (h1.trans ?_)
  rw [actual_some ho, pv, listed_no_terms hn' _ _ _ 0]
  refine ((Agree.upto h.v (h.P.when y - 1)).listed hy (by omega) _ _ _ _).trans ?_
  by_cases hq : ∃ l t, y = .part l t
  · obtain ⟨l, t, rfl⟩ := hq
    obtain rfl : l = j := Option.some.inj ho
    have hd : l ∈ h.P.dealers ∧ t.val < parts (h.P.layers l) := by
      by_contra c; exact hy (if_neg c)
    have hw : h.P.when (.part l t) = h.P.tied + 4 := if_pos hd
    obtain ⟨d, g⟩ := (step_at r.leads (r := h.P.tied + 4) (by omega) (hw ▸ (le _).trans hc.1.ge)).2 l rfl hd.1
    unfold Coined at hz
    rw [if_pos ⟨hw, hd.1⟩] at hz
    obtain ⟨d', g'⟩ := hz
    rw [hw] at g'
    have := (g'.unique g fun a ha => ?_).2
    · exact congrArg (fun z => h.P.listed _ priv h.v.seen 0 z (.part l t)) this
    · unfold Msg.part
      split_ifs with c
      · have w' : h.P.when (.part l ⟨a, c⟩) = h.P.tied + 4 := if_pos ⟨hd.1, ha⟩
        have := st (.part l ⟨a, c⟩) (by omega) rfl
        unfold Program.reply at this
        rw [w'] at this
        exact this.symm
      · rfl
  · exact listed_no_coins (fun l t e => hq ⟨l, t, e⟩) _ _ _ _ _

end SeedEngine.Proof.Game
