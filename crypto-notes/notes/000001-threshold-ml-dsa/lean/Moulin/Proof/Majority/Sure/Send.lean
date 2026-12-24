import Moulin.Proof.Chain.GateInst
import Moulin.Proof.Majority.Sure.Five
import Moulin.Proof.Majority.Sure.Mid
open Moulin Moulin.Proof Moulin.Proof.Real.Firm.Scribe MoulinUnaided.Box MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open MoulinUnaided.Join hiding serve_call
open Moulin.Proof.FirmUp (Book Plea Entry noting)
open Moulin.Proof.Real.Firm.Scribe (Sure serve_call serve_map low mid bare)
open MoulinUnaided.Box.KeepWave (led_iff)
open Moulin.Proof.Box (X)
variable {G : Setup} {D : Owed} {s : Box.State G} {a b : Request G} {c c' : ℕ} {κ K : Tally G} {l : Book} {u : Run G} {y : Tn → F}
  {ts : Tn → Option Covered} {d : Key G} {p : Long} {k : PadLayer.Kept G} {sets : List (Finset (Party G))}
  {z z' : PadLayer.Kept G × Box.State G × Book}

def sent (k : PadLayer.Kept G) (s : Box.State G) (l : Book) (c : ℕ) (u : Run G) (a : Request G) (ts : Tn → Option Covered) (y : Tn → F)
    (p : Long) : PadLayer.Kept G × Box.State G × Book := ((k.1, bump k.2 (spot u a y) a.party (p - own a ts y)), s.request c (closed y a),
  FirmUp.adds (.turn c (.four y)) (some (fifth a ts y)) s (s.request c (closed y a)) l)
theorem mid_four (W : Waits s c u a ts) (hk : k.1.getD a.run ∅ = u.parties) : mid (turn c (.four y)) (k, s, l) =
    (fun p => ((some .quiet, some p), sent k s l c u a ts y p)) <$>
      if u.parties \ G.C ⊆ insert a.party (k.2 (spot u a y)).1 then pure (own a ts y + 0 - (k.2 (spot u a y)).2)
      else sample (unif Long) := by
  have e : PadLayer.moved (G := G) (.turn c (.four y)) (s.request c (closed y a)).look.2.1 = some (a.party, a.run, .four y :: a.seen) := by
    simp only [PadLayer.moved, State.look, State.request, List.getElem?_map, List.getElem?_set_self (List.getElem?_eq_some_iff.1 W.wave).1]
    rfl
  rw [mid_eq, show PadLayer.host (turn c (.four y)) (k, s, l).1 = PadLayer.pass (turn c (.four y)) >>= fun m => PadLayer.cover (.turn c (.four y)) m k
    from rfl, Box.serve_bind, PadLayer.pass, Real.Firm.Scribe.serve_call, low_up (.turn c (.four y)) trivial, noting, W.answer, map_pure, pure_bind]
  simp only [PadLayer.cover, PadLayer.pass, Box.serve_bind, Real.Firm.Scribe.serve_call, low_look, pure_bind, Option.bind_some, e, Option.map_some]
  rw [if_pos (show PadLayer.covers (fifth a ts y) = true from rfl)]
  simp only [mask, hk, Real.Firm.Scribe.serve_map]
  split_ifs <;> rfl
theorem mid_idle (x : Item G) (h : ∀ a ∈ z.2.1.requests[c]?, ∀ u, z.2.1.turn u c a x = pure none) :
    mid (turn c x) z = pure ((none, none), z) := by
  have e : Box.answer (.turn c x) z.2.1 = pure (none, z.2.1) := by
    simp only [Box.answer, State.inRequest]
    rcases e : z.2.1.requests[c]? with _ | a
    · rfl
    simp only [Option.elim, State.inRun]
    split
    exacts [by dsimp only; rw [h a e]; rfl, rfl]
  rw [mid_eq, show PadLayer.host (turn c x) z.1 = PadLayer.pass (turn c x) >>= fun m => PadLayer.cover (.turn c x) m z.1
    from rfl, Box.serve_bind, PadLayer.pass, Real.Firm.Scribe.serve_call, low_up (.turn c x) trivial, noting, e, map_pure, pure_bind]
  cases x <;> rfl
theorem turn_done (h : a.attempts = .done) (u x) : s.turn u c a x = pure none := by
  unfold State.turn
  rw [h]
  cases x <;> rfl
theorem turn_early (h : ∀ ts, a.attempts ≠ .four ts) (u) : s.turn u c a (.four y) = pure none := by
  unfold State.turn
  cases e : a.attempts <;> first | rfl | exact (h _ e).elim
theorem Mid.held (h : Mid sets D z z') (hc : (D c).isSome) (x) : mid (turn c x) z = pure ((none, none), z) := by
  obtain ⟨κ, -, -, -, e, -⟩ := h
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hc
  refine mid_idle x fun a ha u => turn_done ?_ u x
  rw [e, Option.mem_def, patch_at, hw] at ha
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 ha
  rfl
theorem Waits.up (W : Waits s c u a ts) (hc : D c = none) : Waits (patch D s) c u a ts :=
  ⟨by rw [patch_at, W.wave, hc]; rfl, W.run, W.tries⟩
theorem Waits.seats (W : Waits s c u a ts) : (s.runs.map Run.parties).getD a.run ∅ = u.parties := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, W.run]; rfl
theorem merge_bump (v j) : ((merge κ k).1, bump (merge κ k).2 (spot u a y) j v) = merge (bump κ (spot u a y) j v) k := by
  refine Prod.ext rfl (funext fun d => ?_)
  have f : Four (spot u a y).2.2 := trivial
  by_cases e : d = spot u a y
  · subst e; simp only [merge, bump, update_self, if_pos f]
  · simp only [merge, bump, update_of_ne e]
theorem merge_low (v j) : merge κ (k.1, bump k.2 (spot u a y) j v) = merge κ k := by
  refine Prod.ext rfl (funext fun d => ?_)
  simp only [merge]
  split_ifs with f
  exacts [rfl, update_of_ne (fun e => f (by rw [e]; trivial)) ..]
theorem wipe_four (v) (s s' : Box.State G) : wipe (FirmUp.adds (.turn c (.four y)) v s s' l) = wipe l := by
  cases v
  · rfl
  simp only [FirmUp.adds]
  split
  · split
    · split_ifs
      · simp only [wipe, List.map_map]
        exact List.map_congr_left fun e _ => by dsimp only [comp]; split_ifs <;> rfl
      · rfl
    · rfl
  · rfl
theorem wipe_sent : wipe (sent k s l c u a ts y p).2.2 = wipe l := wipe_four (c := c) (y := y) (some (fifth a ts y)) s s
theorem patch_update (ha : s.requests[c]? = some a) (w) :
    patch (update D c w) s = (patch D s).request c (w.elim a fun w => closed w.1 a) := by
  refine congrArg (fun l => { s with requests := l }) (List.ext_getElem? fun n => ?_)
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  by_cases e : n = c
  · subst e; rw [List.getElem?_mapIdx, update_self, ha, List.getElem?_set_self (by simpa [patch] using lt)]; rfl
  · rw [List.getElem?_mapIdx, update_of_ne e, List.getElem?_set_ne (Ne.symm e), patch_at]
variable {l' : Book} (B : Books D κ k.2 s l') (W : Waits s c u a ts) (hc : D c = none) (hs : s.runs.map Run.parties = k.1)
  (hw : wipe l = wipe l')
include B W hc hs hw
theorem mid_hold (hl : lead u.parties = some a.party) (p) :
    Mid k.1 (update D c (some (y, p))) (sent (merge κ k) (patch D s) l c u a ts y p) (k, s, l') :=
  ⟨_, merge_bump .., rfl, hs, (patch_update W.wave (some (y, p))).symm, wipe_sent.trans hw, B.hold W hc hl p⟩
theorem mid_send (hl : lead u.parties = some a.party → u.parties \ G.C ⊆ insert a.party (k.2 (spot u a y)).1) (p) :
    Mid k.1 D (sent (merge κ k) (patch D s) l c u a ts y p) (sent k s l' c u a ts y p) :=
  ⟨_, (merge_bump ..).trans (merge_low ..).symm, rfl, hs, by simp only [sent, patch_wave, hc]; rfl,
    wipe_sent.trans (hw.trans wipe_sent.symm), B.send W hc hl _ (fifth a ts y) s⟩
theorem mid_release {p₀} (hd : D c' = some (y, p₀)) (hb : s.requests[c']? = some b) (e₁ : b.run = a.run) (e₂ : b.seen = a.seen)
    (last : u.parties \ G.C ⊆ insert a.party (κ (spot u a y)).1) :
    ¬ u.parties \ G.C ⊆ insert a.party (k.2 (spot u a y)).1 ∧ ∀ p', let t := sent k s l' c u a ts y p'
    ∃ ts', Waits t.2.1 c' u b ts' ∧ u.parties \ G.C ⊆ insert b.party (t.1.2 (spot u b y)).1 ∧
      let p'' := own b ts' y + 0 - (t.1.2 (spot u b y)).2; let p := own a ts y + 0 - (κ (spot u a y)).2
      p = p' + p'' - p₀ ∧
      Mid k.1 (update D c' none) (sent (merge κ k) (patch D s) l c u a ts y p) (sent t.1 t.2.1 t.2.2 c' u b ts' y p'') := by
  obtain ⟨u', b', ts', V, hl, hκ⟩ := B.waits hd
  cases hb.symm.trans V.wave
  cases (e₁ ▸ V.run).symm.trans W.run
  have n : c' ≠ c := fun e => by rw [e, hc] at hd; cases hd
  have e : spot u b y = spot u a y := by rw [spot, e₁, e₂]
  have ne : b.party ≠ a.party := fun q => n (W.alone (y := y) B.lone hb q e₁ (.inl e₂))
  have un : b.party ∉ (k.2 (spot u a y)).1 := by rw [B.sent (spot u a y) trivial, ← e]; exact V.unsent B.lone
  have no : ¬ u.parties \ G.C ⊆ insert a.party (k.2 (spot u a y)).1 := fun q => (mem_insert.1 (q (lead_mem hl))).elim ne un
  refine ⟨no, fun p' => ?_⟩
  have V' : Waits (s.request c (closed y a)) c' u b ts' := ⟨(List.getElem?_set_ne n.symm).trans hb, V.run, V.tries⟩
  have B' := B.send (y := y) W hc (fun q => (ne (Option.some.inj (hl.symm.trans q))).elim) (p' - own a ts y) (fifth a ts y) (s.request c (closed y a))
  rw [e] at hκ
  have all : u.parties \ G.C ⊆ insert b.party (bump k.2 (spot u a y) a.party (p' - own a ts y) (spot u b y)).1 := by
    rw [e, bump, update_self, insert_comm]; rwa [hκ] at last
  refine ⟨ts', V', all, ?_, _, (merge_bump ..).trans ((merge_low ..).symm.trans (merge_low ..).symm), rfl, hs, ?_,
    wipe_sent.trans (hw.trans (wipe_sent.trans wipe_sent).symm), B'.release V' hd all _ (fifth b ts' y) s ?_ fun d q => ?_⟩
  · simp only [sent, e, hκ, bump, update_self]; abel
  · have := patch_update (D := update D c' none) (s := s.request c (closed y a)) V'.wave (some (y, p₀))
    rw [update_idem, ← hd, update_eq_self, patch_wave, hc, hd] at this
    show (patch D s).request c (closed y a) = patch _ ((s.request c (closed y a)).request c' (closed y b))
    rw [patch_wave _ _ c', update_self]
    exact this
  · simp only [sent, e, hκ, bump, update_self, insert_comm b.party]
    refine Prod.ext rfl ?_
    dsimp only; abel
  · rw [e] at q; simp only [bump, update_of_ne q]
end MoulinUnaided.Whole.StrongWin
