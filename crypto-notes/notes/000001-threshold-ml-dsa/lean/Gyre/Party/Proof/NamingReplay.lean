import Gyre.Party.Proof.NamingRound
import Gyre.Party.Proof.ReplayEnd
/-! # Naming: the replay -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers} {xs xs' : ℕ → Member} {A : ℕ → Member → Prop} {r : List (ℕ × Option Bytes)}

theorem round_forms (hw : w.Fine) (h : w.Inv c xs M A) (hr : w.Round c xs r xs') :
    ((w.incoming c r).2.book.Fair w.C w.x ∧ (Waits c ∨ c.side = .attest ∨ c.side = .none ∧ c.vouched.1 + 1 = c.log.length ∧ w.incoming c r =
      (.next, { (c.sort w.O (arranged c r)).2 with held := (c.sort w.O (arranged c r)).1, side := .attest }))) ∨
    ∃ d a, c.side ≠ .attest ∧ w.incoming c r = w.dispatch d a ∧ w.Takes d M a ∧
      let s := c.sort w.O (arranged c r)
      if c.side = .again then d = { s.2.name s.2.lacking with held := [], side := .none } ∧ a = s.2.held.merge s.1 fun x y => x.1 < y.1
      else d = s.2 ∧ a = s.1 := by
  rcases round_cases hw h hr with ⟨q, -, f⟩ | ⟨h', -, q⟩ | ⟨d, a, -, q, e, t, -, -, hd⟩
  · exact .inl ⟨f, .inr (.inl q)⟩
  · refine .inl ⟨h'.fair, q.imp id (.imp id fun ⟨q, e⟩ => ⟨q, ?_, e⟩)⟩
    have n := (sorted_by (O := w.O) c (arranged c r)).noted
    have := ((h'.shape.tidy.live h'.shape.live).2.2.2.2.2.2.2 (by rw [e]; nofun)).2.2.1
    rw [e] at this
    rw [← n.length, ← show (c.sort w.O (arranged c r)).2.vouched = c.vouched by rw [n.rest]]; exact this
  · exact .inr ⟨d, a, q, e, t, hd⟩
theorem World.Tracks.other (h : w.Tracks c xs) (P) : { w with P }.Tracks c xs :=
  h.imp id (.imp id (.imp id fun ⟨l, x, m⟩ => ⟨{ l with }, { x with }, fun i hi hC =>
    ⟨{ (m i hi hC).1 with fixed := { (m i hi hC).1.fixed with } }, (m i hi hC).2⟩⟩))
theorem round_tracks (hw : w.Fine) (h : w.Inv c xs M A) (hr : w.Round c xs r xs') (t : w.Tracks c xs)
    (hs : c.mode = .dealing → (w.incoming c r).2.Straight w.O w.C) (hb : c.mode = .seeds → ∀ j ∈ w.C, ∀ b, (j, some b) ∈ r → c.Bound w.O w.C xs j b)
    (fair : (w.incoming c r).2.mode = .over ∨ (w.incoming c r).2.book.Fair w.C w.x) : w.Tracks (w.incoming c r).2 xs' := by
  have att (q : c.side = .attest) (n : ¬ Waits c) : w.incoming c r = c.attested w.O (arranged c r) := by
    unfold World.incoming Lead.incoming
    rw [if_neg fun x => n ⟨by revert x; cases c.mode <;> simp, x.2.1, by revert x; cases c.plan <;> simp [tagOf]⟩,
      if_neg (by have := h.shape.live; revert this; cases c.mode <;> simp), if_pos (by rw [q])]
    rfl
  have n := (sorted_by (O := w.O) c (arranged c r)).noted
  by_cases hl : c.locked = true
  · by_cases wt : Waits c
    · refine .inr (.inl ?_)
      unfold World.incoming Lead.incoming
      rw [if_pos ⟨by rw [wt.1], hl, by have := wt.2.2; revert this; cases c.plan <;> simp [tagOf]⟩]; exact hl
    rcases round_forms hw h hr with ⟨-, q | q | ⟨-, -, q⟩⟩ | ⟨d, a, -, e, tk, hd⟩
    · exact absurd q wt
    · rw [att q wt]
      unfold Lead.attested
      extract_lets good L y
      have : y.locked = true := (same_foldl _ (fun c x => by split_ifs; exacts [Same.rfl', ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, same_name .., same_hush ..]) ..).locked.trans hl
      split
      exacts [.inl rfl, .inr (.inl this)]
    · exact .inr (.inl (by rw [q]; exact (same_sort ..).locked.trans hl))
    · rw [e]
      refine (dispatch_locked tk ?_).imp id .inl
      dsimp only at hd
      split at hd <;> rw [hd.1] <;> exact (same_sort ..).locked.trans hl
  replace hl : c.locked = false := by simpa using hl
  rcases t with q | q | hm | ⟨l, x, m⟩
  · exact absurd q h.shape.live
  · rw [q] at hl; cases hl
  · obtain ⟨⟨-, -, -, -, v, -⟩, sd⟩ := (h.shape.tidy.live h.shape.live).2.2.2.1.1 hm
    rcases round_forms hw h hr with ⟨-, q | q | ⟨-, -, q⟩⟩ | ⟨d, a, -, e, tk, hd⟩
    · exact absurd q (not_waits hl)
    · rw [sd] at q; cases q
    · exact .inr (.inr (.inl (by rw [q]; exact (same_sort ..).mode.trans hm)))
    simp only [sd, reduceCtorEq, if_false] at hd
    have : w.dispatch d a = d.dealt w.O w.H w.E a := by
      unfold World.dispatch Party.dispatch; rw [hd.1, (same_sort ..).mode, hm]
    rw [e, this] at hs ⊢
    exact dealt_tracks hw h hr hm tk hd (hs hm)
  have hm : c.mode ≠ .dealing := fun q => by
    obtain ⟨e, he, -⟩ := l.test
    have := (List.getElem?_eq_some_iff.1 he).1
    have := ((h.shape.tidy.live h.shape.live).2.2.2.1.1 q).1.1; omega
  rcases round_forms hw h hr with ⟨-, q | q | ⟨q1, q2, q⟩⟩ | ⟨d, a, q, e, tk, hd⟩
  · exact absurd q (not_waits hl)
  · rw [att q (not_waits hl)]; exact attest_tracks hw h hr hl l x m q _
  · rw [q]; exact aside_tracks hw h hr hl l x m q1 q2 hb
  · rw [e] at fair ⊢; exact handler_tracks hw h hr hl l x m q hm tk hd fair
theorem World.Tracks.member (t : w.Tracks c xs) {i y} (h : w.Logged c → i ∈ c.members → i ∉ w.C → w.Mem c i (xs i) → c.mode ≠ .over →
    c.locked = false → w.Mem c i y ∧ (xs i).seen ≤ y.seen) : w.Tracks c (Function.update xs i y) := by
  by_cases o : c.mode = .over
  · exact .inl o
  by_cases q : c.locked = true
  · exact .inr (.inl q)
  refine t.imp id (.imp id (.imp id fun ⟨l, x, m⟩ => ⟨l, x, fun j hj hC => ?_⟩))
  by_cases e : j = i
  · subst e
    rw [Function.update_self]
    have := h l hj hC (m j hj hC).1 o (by simpa using q)
    exact ⟨this.1, (m j hj hC).2.mono this.2⟩
  · rw [Function.update_of_ne e]; exact m j hj hC
theorem meets_tracks (hw : w.Fine) (h : w.Meets c xs) : w.Tracks c xs := by
  have live {c xs} := meets_live (c := c) (xs := xs) hw.whole hw.few hw.links hw.dec
  induction h with
  | start held P book hellos c xs e =>
    obtain ⟨-, l, B, -, -, -, rfl⟩ := lead_some e
    exact .inr (.inr (.inl rfl))
  | @deliver c xs i b hm hf hC hb ih =>
    obtain ⟨P, hw', q | ⟨M, A, h⟩⟩ := live hm
    · exact .inl q
    refine ((ih.other P).member fun l hi hC m _ _ => ?_).other w.P
    by_cases s : c.side = .attest
    · obtain ⟨a1, a2, -⟩ := attests h s hb (xs i)
      exact ⟨m.congr a1 a2, a2.ge⟩
    · exact m.walk hw' l h.shape.tidy.toFirm h.shape.task hf hi hC (delivered hw' h hf hi hC s hb).2.1
  | @collect c xs r xs' hm h1 h3 h4 h5 ih =>
    obtain ⟨P, hw', q | ⟨M, A, h⟩⟩ := live hm
    · exact .inl (by unfold Lead.incoming; rw [if_neg (by rw [q]; simp), if_pos (by rw [q])]; exact q)
    obtain ⟨P', -, h'⟩ := live (.collect r xs' hm h1 h3 h4 h5)
    exact (round_tracks hw' h ⟨h1, h3⟩ (ih.other P) h4 h5 (h'.imp id fun ⟨_, _, h⟩ => h.fair)).other w.P
  | @sign c xs m p a hm ih =>
    obtain ⟨P, -, q | ⟨M, A, h⟩⟩ := live hm
    · rw [Lead.sign, q]; exact .inl q
    unfold Lead.sign
    split
    swap; · exact ih
    dsimp only
    split; · exact ih
    rename_i e1 e2 _
    have nd := h.shape.node (.inl e1)
    have g := nd.gram
    have pl := nd.plan
    rw [e2] at pl
    cases M <;> cases pl
    exact .inr (.inl g.1)
  | approve i _ _ _ ih => exact ih.member fun _ _ _ m _ _ => ⟨m.congr rfl rfl, le_rfl⟩
  | rebook _ _ _ ih =>
    exact ih.imp id (.imp id (.imp id fun ⟨l, x, m⟩ => ⟨{ l with }, { x with }, fun i hi hC => ⟨{ (m i hi hC).1 with }, (m i hi hC).2⟩⟩))
theorem replay_fair (hw : w.Fine) (hm : w.Meets c xs) (h : w.Inv c xs M A) (hr : w.Round c xs r xs')
    (hs : c.mode = .seeds) (hb : ∀ j ∈ w.C, ∀ b, (j, some b) ∈ r → c.Bound w.O w.C xs j b) : (w.incoming c r).2.book.Fair w.C w.x := by
  have hl := h.shape.free (by rw [hs]; nofun)
  rcases round_forms hw h hr with ⟨q, -⟩ | ⟨d, a, ns, e, t, hd⟩
  · exact q
  obtain q | q | q | ⟨l, x, m⟩ := meets_tracks hw hm
  · rw [hs] at q; cases q
  · rw [hl] at q; cases q
  · rw [hs] at q; cases q
  have n := (sorted_by (O := w.O) c (arranged c r)).noted
  have sn := fun i hi hC => sorted_notes hw h hr ns hl l x hi hC (m i hi hC).1 (m i hi hC).2
  obtain ⟨b1, b2⟩ := binds_sorted h (fun i hi hC => (m i hi hC).1) hb
  have l4 := x.long.2 hs
  generalize c.sort w.O (arranged c r) = y at n sn hd b1 b2
  obtain ⟨bk, he, e', sub⟩ : ∃ book held, d = { y.2 with book, held, side := .none } ∧ ∀ z ∈ a, z.1 ∈ w.C → w.Binds c z.1 z.2 := by
    dsimp only at hd
    split at hd <;> obtain ⟨rfl, rfl⟩ := hd
    · refine ⟨_, _, rfl, fun z hz => (List.mem_merge.1 hz).elim (fun q => x.held hs (by rw [‹c.side = _›]; nofun) z ?_) (b1 z)⟩
      rwa [n.rest] at q
    · exact ⟨_, _, by rw [← t.sorted.side], b1⟩
  obtain ⟨lt, p⟩ := noted_later n
  replace lt : Later c d := e' ▸ { lt with }
  replace p (k) : partsOf d k = partsOf c k := e' ▸ p k
  have md : d.mode = .seeds := by rw [e', n.rest]; exact hs
  rw [e, show w.dispatch d a = d.replay w.O w.H w.E w.Ends a by unfold World.dispatch Party.dispatch; rw [md]]
  refine replay_ends hw t md (l.same lt p) (n := fun i => (xs' i).seen) (fun i hi hC k hk z hz => ?_) fun z hz jC =>
    (sub z hz jC).later lt l4 fun i => by rw [e']; exact b2 2 i (by omega)
  obtain ⟨m1, m2⟩ := sn i (lt.members ▸ hi) hC
  exact ((m2 k hk z (by rw [e'] at hz; exact hz)).resolve_right fun q => by omega).later lt m1.seen.2 fun k _ => msg_parts (p k) lt.members i
end Gyre.Party.Naming
