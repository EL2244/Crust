import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Base
/-! # The layer over the code of h against the parties' own code: replies in key generation -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Gather
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Draw Point Padded View Reply Message Halves Public Stream honest)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Whole.Mirror (bind_same map_same)
open Graupel.Adaptive.Keygen.Plays hiding Tied Alike Keeps Lone
variable {T N : ℕ} {h : Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {U : Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded}

variable (N h) in
/-- The layer's state k and the state u of h stand for the state a of all parties. -/
structure Tied (k : Desk D) (u : Lone) (a : Desk D) : Prop where
  safe : h ∉ a.fallen
  fallen : k.fallen = a.fallen
  same : u.2.2 = a.fallen
  coins : ∀ j, j ≠ h → k.coins j = a.coins j
  order : Order N h a.run
  cover : ∃ y x, k.run = masked h a.run y a.run.keys x ∧ Cover h a.run y x
  sync : Sync h a.run u.2.1
variable (h) in
/-- The results of one call. -/
def Alike {α : Type} (n : Bool) (r : ((α × Desk D) × Lone) × Low U) (r' : (α × Bool × Desk D) × Low U) : Prop :=
  r.1.1.1 = r'.1.1 ∧ r.2 = r'.2 ∧ r.1.2.1 = n ∧ r'.1.2.1 = n ∧ Tied N h r.1.1.2 r.1.2 r'.1.2.2 ∧ U.fallen r'.2.2 = r'.1.2.2.fallen
variable (h d b o) in
/-- The end of an answer to a reply, after the step y of party i. -/
def closes (n : Bool) (a : Desk D) (i : Party) (y : Option (Message ⊕ Secrets) × Run) : Below T N F (Option Message × Bool × Desk D) :=
  let r := ((y.1.bind Sum.getLeft?).map fun m => if i = h then shifted o (y.2.round h) m else m, n, { a with run := y.2 })
  if a.run.handle.isNone ∧ y.2.handle.isSome then (fun _ => r) <$> call (Sum.inl (Sum.inl (Sum.inr (settle d.made b (a.run.view i)
    (totalOf d (a.run.view i)) (fun j => (y.2.secrets T N j (a.run.view i)).share) y.2.keys y.2.handle)))) else pure r
theorem offing_reply (i x O pad n) (a : Desk D) : offing h loads D P d b o (.inl (.reply i x O pad)) (n, a) =
    if i ∉ honest N a.fallen then pure (none, n, a) else
      (a.run.step T N a.fallen loads i x O pad).via (relay T N F P) >>= closes h d b o n a i := by
  rw [offing, acting, apply_ite (Functor.map _)]
  refine ite_congr rfl (fun _ => rfl) fun _ => (_root_.map_bind ..).trans (congrArg _ (funext fun y => ?_))
  exact (apply_ite (Functor.map _) ..).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl)
theorem closes_still {n} {a : Desk D} {i y} (e : y.2.handle = a.run.handle) : closes (T := T) (N := N) (F := F) h d b o n a i y =
    pure ((y.1.bind Sum.getLeft?).map fun m => if i = h then shifted o (y.2.round h) m else m, n, { a with run := y.2 }) :=
  if_neg (by rw [e]; cases a.run.handle <;> simp)

variable {k : Desk D} {n : Bool} {z z' : Solo} {C : Finset Party} {ω : Party → D.Ω} {s : Run} {y : Party → Point} {w pad : Moulin.F}
  {i : Party} {l : Low U} {x : Reply} {O : Finset Party} {v' : View}
theorem Tied.covered (t : Tied N h k (n, z, C) ⟨ω, s, C⟩) (cover : Cover h s y w) :
    Tied N h { k with run := masked h s y s.keys w } (n, z, C) ⟨ω, s, C⟩ :=
  ⟨t.safe, t.fallen, t.same, t.coins, t.order, ⟨y, w, rfl, cover⟩, t.sync⟩
theorem tied_fail (t : Tied N h k (n, z, C) ⟨ω, s, C⟩) (cover : Cover h s y w)
    (e : z' = z ∨ i = h ∧ s.round h ≠ 31 ∧ 22 ≤ s.round h ∧ s.round h ≤ 31 ∧ z' = { z with round := 0 }) :
    Tied N h { k with run := turned (masked h s y s.keys w) i 0 } (n, z', C) ⟨ω, turned s i 0, C⟩ := by
  have hn : (0 : ℕ) = 0 ∨ (0 : ℕ) = 32 ∧ i.val < N ∧ s.handle.isSome := .inl rfl
  refine ⟨t.safe, t.fallen, t.same, t.coins, t.order.turned hn, ⟨y, w, rfl, cover.turned hn⟩, ?_⟩
  rcases e with rfl | ⟨rfl, m, _, _, rfl⟩
  · exact t.sync.turned hn
  · have u := t.sync
    refine ⟨u.draw, u.held, u.given, u.lift, u.changed, u.sent, fun a _ => absurd (update_self ..) a, fun v e => ?_⟩
    have := (t.order.range i 31 v e).2.2
    dsimp only at this
    omega
/-- The reply to round 31, at any honest party. -/
theorem store_alike (fit : Plays.Fit T N h) (t : Tied N h k (n, z, C) ⟨ω, s, C⟩) (hi : i ∈ honest N C) (cover : Cover h s y w)
    (r : s.round i = 31) (handle keys) (fell : U.fallen l.2 = C) : Coupled (Alike h n) 1 0
    (lawWith (low U) ((fun r => ((r.1.1, { k with run := r.1.2 }), r.2)) <$> (finish T N h F (masked h s y s.keys w) i (.store handle keys) O
      (Plays.after T N C loads pad (masked h s y s.keys w) i (.store handle keys) O (s.view i))).serve (one h P d b o) (n, z, C)) l)
    (lawWith (low U) (closes h d b o n ⟨ω, s, C⟩ i (Plays.after T N C loads pad s i (.store handle keys) O (s.view i))) l) := by
  have iff := passes_iff (loads := loads) (K := s.keys) fit t.safe cover O (s.view i) (i := i) (.inr (by omega))
  by_cases p : s.Passes T N C loads i O (s.view i) (s.view i) (s.round i)
  swap
  · rw [after_fail (s := masked h s y s.keys w) (mt iff.1 p), after_fail p, closes_still rfl]
    exact Coupled.pure ⟨rfl, rfl, rfl, rfl, tied_fail t cover (.inl rfl), fell⟩
  rw [after_store (s := masked h s y s.keys w) (iff.2 p) r, after_store p r, finish]
  have small := (mem_honest.1 hi).1
  rw [r] at p
  rcases e : s.handle with _ | old
  · obtain ⟨go, table⟩ := Plays.ready fit t.safe t.order t.sync e p
    obtain ⟨r', u, sent, -⟩ := t.sync.last _ (p.1 h (lead_honest fit t.safe))
    have view : z.view = { s.view i with commits := u } := by
      unfold Solo.view; rw [show z.round = 31 from r', show z.sent 31 = _ from sent]; rfl
    let s₀ : Run := { s with handle := some handle, keys := fun q => if q.1 ∈ C ∨ q.2 ∈ C then keys q else s.keys q }
    have n₁ : s.note T N C i O (.store handle keys) = s₀ := if_neg (by rw [e]; nofun)
    have n₂ : (masked h s y s.keys w).note T N C i O (.store handle keys) = masked h s₀ y s₀.keys w :=
      if_neg (by rw [masked_handle, e]; nofun)
    have hn : (32 : ℕ) = 0 ∨ (32 : ℕ) = 32 ∧ i.val < N ∧ s₀.handle.isSome := .inr ⟨rfl, small, rfl⟩
    have shares : (fun j => coefficientElement (z.point j).1 + ((turned (masked h s₀ y s₀.keys w) i 32).secrets T N j (s.view i)).share) =
        fun j => ((turned s₀ i 32).secrets T N j (s.view i)).share := funext fun j => by
      rw [show z.point j = s.given h j by rw [Solo.point, t.sync.lift, t.sync.given]; exact add_zero _]
      exact (masked_share (N := N) s₀ y s₀.keys w fit.2.2 (cover.share j) (s.view i)).symm
    rw [n₁, n₂, if_neg (by rw [masked_handle, e]; nofun), serve_map, serve_change, if_pos go, closes,
      if_pos (by rw [show (⟨ω, s, C⟩ : Desk D).run.handle = none from e]; exact ⟨rfl, rfl⟩), Functor.map_map, Functor.map_map,
      lawWith_map, lawWith_map, masked_view, shares, view]
    refine map_same _ fun r hr => ⟨rfl, rfl, rfl, rfl, ⟨t.safe, t.fallen, t.same, t.coins, Order.turned hn ?_,
      ⟨y, w, rfl, Cover.turned hn ⟨cover.share, cover.early, cover.lists, cover.vow, cover.vowed⟩⟩, Sync.turned hn ?_⟩, ?_⟩
    · exact ⟨t.order.range, t.order.listed, t.order.closed, fun j m => ⟨(t.order.stored j m).1, rfl⟩⟩
    · have u := t.sync
      exact ⟨u.draw, u.held, u.given, u.lift, rfl, u.sent, u.round, u.last⟩
    · rw [lawWith_call, low_left] at hr
      obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact (U.keeps _ _ (fun _ e => by cases e) q hq).trans fell
  · have some : s.handle.isSome := by rw [e]; rfl
    have n₁ : s.note T N C i O (.store handle keys) = s := if_pos some
    have n₂ : (masked h s y s.keys w).note T N C i O (.store handle keys) = masked h s y s.keys w := if_pos some
    have hn : (32 : ℕ) = 0 ∨ (32 : ℕ) = 32 ∧ i.val < N ∧ s.handle.isSome := .inr ⟨rfl, small, some⟩
    rw [n₁, n₂, if_pos (show (masked h s y s.keys w).handle.isSome from some), closes_still rfl]
    exact Coupled.pure ⟨rfl, rfl, rfl, rfl, ⟨t.safe, t.fallen, t.same, t.coins, t.order.turned hn, ⟨y, w, rfl, cover.turned hn⟩,
      t.sync.turned hn⟩, fell⟩
/-- With the answers fixed below, the step of h calls nothing new. -/
theorem law_reply (sync : Sync h s z) (e : Takes (known P l) (s.view h) (s.round h) x v') (last : s.round h ≠ 31) (u : Run) :
    lawWith (low U) ((ask T N F (.reply (valued u O x))).serve (one h P d b o) (n, z, C)) l =
      let r := One.after T N h C z (valued u O x) (revalued u O (s.round h) v'); .pure ((r.1.map (shifted o r.2.round), n, r.2, C), l) := by
  have r := e.range
  have round : z.round = s.round h := sync.round (by omega) (by omega)
  have view : z.view = s.view h := by unfold Solo.view Run.view; rw [round, sync.sent _ last]
  have e' := takes_valued e u O
  rw [← view, ← round] at e'
  obtain ⟨p, hp, reads⟩ := e'.reads
  rw [serve_reply, One.step_some (round ▸ last) hp, via_map, via_views, lawWith_map, lawWith_map, law_of_reads reads, PMF.pure_map,
    PMF.pure_map, round]
theorem shifted_list (ι) (m : Message) (q) : ({ shifted o ι m with list := q } : Message) = shifted o ι { m with list := q } := by
  unfold shifted; split_ifs <;> rfl
/-- After the reply has moved the view of h, below round 31. -/
theorem own_alike (fit : Plays.Fit T N h) (t : Tied N h k (n, z, C) ⟨ω, s, C⟩) (cover : Cover h s y w)
    (fetched : s.round h = 28 → ∀ v, s.sent h 28 = some v → v.list (y h) = v.list (s.given h h))
    (e : Takes (known P l) (s.view h) (s.round h) x v') (last : s.round h ≠ 31) (fell : U.fallen l.2 = C) : Coupled (Alike h n) 1 0
    (lawWith (low U) ((fun r => ((r.1.1, { k with run := r.1.2 }), r.2)) <$> (finish T N h F (masked h s y s.keys w) h x O
      (Plays.after T N C loads pad (masked h s y s.keys w) h (undealt x) O v')).serve (one h P d b o) (n, z, C)) l)
    (lawWith (low U) (closes h d b o n ⟨ω, s, C⟩ h (Plays.after T N C loads pad s h x O v')) l) := by
  have r := e.range
  have safe : h ∉ C := t.safe
  have hh := lead_honest fit safe
  have sync : Sync h s z := t.sync
  have iff := passes_own (loads := loads) (K := s.keys) fit safe cover sync O (masked h s y s.keys w) v'
  have round : z.round = s.round h := sync.round (by omega) (by omega)
  by_cases p : (masked h s y s.keys w).Passes T N C loads h O (s.view h) v' (s.round h)
  swap
  · rw [after_fail (s := masked h s y s.keys w) p, after_fail fun q => p (iff.1 q).1, closes_still rfl]
    exact Coupled.pure ⟨rfl, rfl, rfl, rfl, tied_fail t cover (.inl rfl), fell⟩
  rw [after_send (s := masked h s y s.keys w) p last, finish, if_neg (not_not.2 rfl), serve_map, lawWith_map, lawWith_map,
    law_reply sync e last, One.after, round]
  dsimp only
  by_cases q : z.Passes T (revalued (masked h s y s.keys w) O (s.round h) v') (s.round h)
  swap
  · rw [if_neg q, PMF.pure_map, PMF.pure_map, after_fail fun p' => q (iff.1 p').2, closes_still rfl]
    exact Coupled.pure ⟨rfl, rfl, rfl, rfl, tied_fail t cover (.inr ⟨rfl, last, r.1, r.2, rfl⟩), fell⟩
  have real := iff.2 ⟨p, q⟩
  have list := list_own e O fit safe real fetched
  have still := note_handle (T := T) (N := N) (C := C) e s h O last
  rw [if_pos q, PMF.pure_map, PMF.pure_map, after_send real last, closes_still still.1]
  refine Coupled.pure ⟨congrArg some ?_, rfl, rfl, rfl, ⟨safe, t.fallen, t.same, t.coins, t.order.moved e last hh real,
    ⟨y, _, ?_, cover_own e last O t.order cover sync (masked h s y s.keys w) list⟩, sync_own e last O t.order sync cover real⟩, fell⟩
  · refine (shifted_list ..).trans (Eq.trans ?_ (if_pos rfl).symm)
    rw [moved_round_self, message_own (K := s.keys) (a := w) e O fit sync (masked h s y s.keys w) list,
      ← masked_note e last O t.order cover]
    rfl
  · show (if (Plays.moved T N _ pad (masked h s y s.keys w) h O (undealt x) v').round h = 31 then _ else _) = _
    rw [moved_round_self, masked_round, Plays.moved, masked_round, masked_note e last O t.order cover, masked_send, Plays.moved, send_keys, still.2]
    by_cases m : s.round h + 1 = 31
    · simp only [if_pos m, if_neg (show ¬ s.round h + 1 = 30 by omega), masked, update_idem, update_self, shifted,
        One.send_round, eq_false (show ¬ s.round h + 1 = 23 by omega), if_false]
    · simp only [if_neg m]
/-- After the reply has moved the view of another party, below round 31. -/
theorem other_alike (fit : Plays.Fit T N h) (t : Tied N h k (n, z, C) ⟨ω, s, C⟩) (ne : i ≠ h) (cover : Cover h s y w)
    (got : s.round i = 28 → ∀ v, s.sent h 28 = some v → v.list (y i) = v.list (s.given h i)) {tab}
    (e : Takes tab (s.view i) (s.round i) x v') (last : s.round i ≠ 31) (fell : U.fallen l.2 = C) : Coupled (Alike h n) 1 0
    (lawWith (low U) ((fun r => ((r.1.1, { k with run := r.1.2 }), r.2)) <$> (finish T N h F (masked h s y s.keys w) i x O
      (Plays.after T N C loads pad (masked h s y s.keys w) i x O v')).serve (one h P d b o) (n, z, C)) l)
    (lawWith (low U) (closes h d b o n ⟨ω, s, C⟩ i (Plays.after T N C loads pad s i x O v')) l) := by
  have safe := lead_honest fit t.safe
  have iff := passes_iff (loads := loads) (K := s.keys) fit t.safe cover O v' (i := i) (.inl ne)
  by_cases p : s.Passes T N C loads i O (s.view i) v' (s.round i)
  · have still := note_handle (T := T) (N := N) (C := C) e s i O last
    rw [after_send p last, after_send (s := masked h s y s.keys w) (iff.2 p) last, closes_still still.1, Plays.moved, Plays.moved,
      note_masked ne e last, masked_round, send_masked ne fit.2.2 (list_moved ne e safe p got), finish, if_pos ne]
    exact Coupled.pure ⟨congrArg some (if_neg ne).symm, rfl, rfl, rfl, ⟨t.safe, t.fallen, t.same, t.coins, t.order.moved e last safe p,
      ⟨y, w, by rw [send_keys, still.2], cover.moved ne e safe p got⟩, t.sync.moved ne e last t.order⟩, fell⟩
  · rw [after_fail p, after_fail (s := masked h s y s.keys w) (mt iff.1 p), closes_still rfl]
    exact Coupled.pure ⟨rfl, rfl, rfl, rfl, tied_fail t cover (.inl rfl), fell⟩
/-- **A reply** keeps the relation. -/
theorem reply_alike (fit : Plays.Fit T N h) {u : Lone} {a : Desk D} (t : Tied N h k u a) (fell : U.fallen l.2 = a.fallen) :
    Coupled (Alike h u.1) 1 0 (lawWith (low U) ((playing T N h F loads D (.reply i x O pad) k).serve (one h P d b o) u) l)
      (lawWith (low U) (offing h loads D P d b o (.inl (.reply i x O pad)) (u.1, a)) l) := by
  obtain ⟨n, z, C⟩ := u
  obtain ⟨ω, s, C'⟩ := a
  obtain ⟨coins, run, C''⟩ := k
  obtain rfl : C = C' := t.same
  obtain rfl : C'' = C := t.fallen
  obtain ⟨y₀, w, rfl, cover₀⟩ := t.cover
  rw [played_reply, offing_reply]
  dsimp only at cover₀ fell t ⊢
  by_cases hi : i ∈ honest N C''
  swap
  · rw [if_pos hi, if_pos hi]; exact Coupled.pure ⟨rfl, rfl, rfl, rfl, t, fell⟩
  obtain ⟨y, fetched, cover, got⟩ := fetch_eq (T := T) (N := N) (F := F) (P := P) (d := d) (b := b) (o := o) (K := s.keys) cover₀ t.sync i n C''
  have take : (s.view i).take (s.round i) (if i = h then undealt x else x) = (s.view i).take (s.round i) x := by
    split_ifs; exacts [take_undealt .., rfl]
  rw [if_neg (not_not.2 hi), if_neg (not_not.2 hi), fetched, pure_bind]
  dsimp only
  rcases e : (s.view i).take (s.round i) x with _ | p
  · rw [step_none O e, step_none (s := masked h s y s.keys w) O (take.trans e)]
    erw [pure_bind, pure_bind]
    rw [closes_still rfl]
    exact Coupled.pure ⟨rfl, rfl, rfl, rfl, t.covered cover, fell⟩
  rw [step_some O e, step_some (s := masked h s y s.keys w) O (take.trans e), via_map, via_map, via_views, bind_map_left, bind_map_left,
    lawWith_seq, lawWith_seq]
  refine bind_same _ fun r hr => ?_
  obtain ⟨takes, kept⟩ := takes_of_mem e hr
  by_cases last : s.round i = 31
  · obtain ⟨same, handle, keys, rfl⟩ := (last ▸ takes).last
    rw [same, show (if i = h then undealt (.store handle keys) else .store handle keys) = .store handle keys from ite_self _]
    exact store_alike fit t hi cover last handle keys (kept.trans fell)
  by_cases ne : i = h
  · subst ne
    rw [if_pos rfl]
    exact own_alike fit t cover got takes last (kept.trans fell)
  · rw [if_neg ne]
    exact other_alike fit t ne cover got takes last (kept.trans fell)
end Graupel.Adaptive.Keygen.Back.Gather
