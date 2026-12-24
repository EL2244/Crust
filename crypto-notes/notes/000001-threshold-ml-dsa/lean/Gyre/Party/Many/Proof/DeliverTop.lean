import Gyre.Party.Many.Proof.DeliverDet
import Gyre.Party.Many.Proof.DeliverMember
import Gyre.Party.Many.Proof.DeliverStartSign
import Gyre.Party.Many.Proof.DeliverStep
import Gyre.Party.Bridge.Proof.DeliverTop
/-! # A delivery: its frames, its share, and the coins of its signatures -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records.Typed (In num_same)
open Gyre.Party.Drawn (Wallet)
open Gyre.Party.Bridge (set_self attest_head same_of_eq onL redrawn start_head law_of_all counted counted_snd)

variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {z : Ring p (primitives p κ K)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {v : Locks p K} {c : Committee} {a : ℕ}
  {l₀ : List (Party p × Bytes)} {n : ℕ}

/-! ## Single frames -/
/-- The world after the count of messages of process `n` grows by one. -/
def World.bump (w : World p κ K) (n : ℕ) : World p κ K :=
  { w with d := { w.d with shades := w.d.shades.modify n fun y => { y with seen := y.seen + 1 } } }
section Congr
variable {x : Member} {wl : Wallet p} {t : TProc p κ K} {B : TBatch p κ K}
theorem Base.last {pub} (h : Base gt gp pub c a x t) (l : Bool) : Base gt gp pub c a { x with last := l } t := { h with }
theorem Base.seen {pub} (h : Base gt gp pub c a x t) (k : ℕ) : Base gt gp pub c a { x with seen := k } t := { h with }
theorem Dealt.last (h : Dealt gt x wl t B) (l : Bool) : Dealt gt { x with last := l } wl t B := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
theorem Dealt.seen (h : Dealt gt x wl t B) (k : ℕ) : Dealt gt { x with seen := k } wl t B := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
theorem Live.last {r : Run} {D} (h : Live gt H E x r t B D) (l : Bool) : Live gt H E { x with last := l } r t B D :=
  ⟨⟨h.1.1, h.1.2⟩, h.2, h.3, h.4, h.5⟩
theorem Live.seen {r : Run} {D} (h : Live gt H E x r t B D) (k : ℕ) : Live gt H E { x with seen := k } r t B D :=
  ⟨⟨h.1.1, h.1.2⟩, h.2, h.3, h.4, h.5⟩
theorem Phased.last {O : Oracles} (h : Phased gt H E O x wl t) (l : Bool) : Phased gt H E O { x with last := l } wl t := by
  obtain ⟨task, me, link, spareSeed, hedge, hello, s1, seen, calls, seed, batch, phase, stated, earlier, approved, stored, last, log⟩ := x
  cases phase with
  | hello s => exact h
  | dealt hd own got => obtain ⟨B, d, w, rest⟩ := h; exact ⟨B, d.last _, w, rest⟩
  | objected own got missing failed test => obtain ⟨B, hd, d, w, rest⟩ := h; exact ⟨B, hd, d.last _, w, rest⟩
  | running r => obtain ⟨B, D, d, lv⟩ := h; exact ⟨B, D, d.last _, lv.last _⟩
theorem Phased.seen {O : Oracles} (h : Phased gt H E O x wl t) (k : ℕ) : Phased gt H E O { x with seen := k } wl t := by
  obtain ⟨task, me, link, spareSeed, hedge, hello, s1, seen, calls, seed, batch, phase, stated, earlier, approved, stored, last, log⟩ := x
  cases phase with
  | hello s => exact h
  | dealt hd own got => obtain ⟨B, d, w, rest⟩ := h; exact ⟨B, d.seen _, w, rest⟩
  | objected own got missing failed test => obtain ⟨B, hd, d, w, rest⟩ := h; exact ⟨B, hd, d.seen _, w, rest⟩
  | running r => obtain ⟨B, D, d, lv⟩ := h; exact ⟨B, D, d.seen _, lv.seen _⟩
end Congr
theorem Here.last {x wl w y t} (h : Here gt gp z H E sign v c a l₀ n x wl w y t) (l : Bool) :
    Here gt gp z H E sign v c a l₀ n { x with last := l } wl w y t := by
  obtain ⟨g, r, hy, ht, ba, ph, ⟨who, same, phase⟩, ⟨past, apart, log⟩⟩ := h
  exact ⟨g, r, hy, ht, ba.last l, ph.last l, ⟨who, same, phase⟩, ⟨past, apart, log⟩⟩
theorem Here.bump {x wl w y t} (h : Here gt gp z H E sign v c a l₀ n x wl w y t) :
    Here gt gp z H E sign v c a l₀ n { x with seen := x.seen + 1 } wl (w.bump n) { y with seen := y.seen + 1 } t := by
  obtain ⟨g, r, hy, ht, ba, ph, ⟨who, same, phase⟩, ⟨past, apart, log⟩⟩ := h
  refine ⟨g, r, ?_, ht, ba.seen _, ph.seen _, ⟨who, ⟨by rw [same.1], same.2⟩, phase⟩, ⟨past, apart, log⟩⟩
  simp only [World.bump, List.getElem?_modify, hy]; rfl

theorem Effect.refl {x wl w y t} (h : Here gt gp z H E sign v c a l₀ n x wl w y t) : Effect gt gp Ends n x x t w w :=
  ⟨⟨rfl, rfl, rfl, id, y, (set_self h.shade).symm⟩, ⟨rfl, rfl, t, (set_self h.proc).symm, rfl⟩, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ e => e⟩, .inl rfl, .inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, fun _ _ _ => rfl⟩⟩

/-! ## The loop of frames -/
/-- A message of a kind that the phase does not take aborts on both sides, and changes nothing. -/
theorem handle_default {O : Oracles} {x wl w y t} {me : Option Identity} {kind : ℕ} {l : Bool} {b : Bytes}
    (h : Here gt gp z H E sign v c a l₀ n x wl w y t)
    (hx : (∃ s, x.phase = .hello s) ∧ kind ≠ 1 ∨ (∃ hd o g, x.phase = .dealt hd o g) ∧ kind ≠ 2 ∨
      (∃ o g m f tt, x.phase = .objected o g m f tt) ∧ kind ≠ 11 ∧ kind ≠ 12) :
    x.handle O H E Ends me kind b = throw .outOfTurn ∧
      Gives gt gp z H E sign (handleT κ K wd H E Ends y l kind b) w (throw .outOfTurn) w := by
  have sh := h.shaded.phase
  refine ⟨?_, ?_⟩
  · unfold Member.handle
    rcases hx with ⟨⟨s, e⟩, k⟩ | ⟨⟨hd, o, g, e⟩, k⟩ | ⟨⟨o, g, m, f, tt, e⟩, k1, k2⟩ <;> rw [e] <;> split <;> simp_all
  · unfold handleT
    rcases hx with ⟨⟨s, e⟩, k⟩ | ⟨⟨hd, o, g, e⟩, k⟩ | ⟨⟨o, g, m, f, tt, e⟩, k1, k2⟩ <;> rw [e] at sh <;> simp only at sh
    · rw [sh]; split <;> first | exact Gives.pure _ | simp_all
    · rw [sh.1]; split <;> first | exact Gives.pure _ | simp_all
    · rw [sh.1]; split <;> first | exact Gives.pure _ | simp_all

/-! ## The four forms of a frame -/
variable (κ H E Ends) in
def onT (fuel n : ℕ) (rest : Bytes) : Except Abort Bytes → Tr p κ K (Except Abort Bytes)
  | .ok reply => modify (fun s => { s with shades := s.shades.modify n fun y => { y with seen := y.seen + 1 } }) >>= fun _ =>
      framesT κ K wd H E Ends fuel n (pure reply) rest
  | .error e => pure (throw e)
theorem frame_cases {w : World p κ K} {x : Member} {y : Shade p} (hy : w.d.shades[n]? = some y) (hs : y.seen = x.seen) (fuel me last lastT)
    {b : Bytes} (hb : b.length < 2 ^ 62) :
    let L (O : Oracles) := Member.frames O H E Ends me fuel x last b
    let T (m : Tr p κ K (Except Abort Bytes)) := lawT gt gp z H E sign (framesT κ K wd H E Ends fuel n lastT b) w = lawT gt gp z H E sign m w
    ((∀ O, L O = (last, x)) ∧ T (pure lastT)) ∨ ((∀ O, L O = (throw .malformed, x)) ∧ T (pure (throw .malformed))) ∨
    (∃ m, (∀ O, L O = (x.attest O me m, x)) ∧ T (attestT κ K wd y m)) ∨ ∃ f rest, f < fuel ∧ rest.length < 2 ^ 62 ∧
      (((∀ O, L O = Member.frames O H E Ends me f x last rest) ∧ T (framesT κ K wd H E Ends f n lastT rest)) ∨
      ∃ l kind m, m.length < 2 ^ 62 ∧ (∀ O, L O = onL H E Ends O me f { x with last := l } rest (Member.handle O H E Ends { x with last := l } me kind m)) ∧
        T (handleT κ K wd H E Ends y l kind m >>= onT κ H E Ends f n rest)) := by
  intro L T
  rcases fuel with _ | f
  · exact .inl ⟨fun _ => by simp only [L, Member.frames], by simp only [T, framesT]⟩
  rcases b with _ | ⟨a, b⟩
  · exact .inl ⟨fun _ => by simp only [L, Member.frames], by simp only [T, framesT]⟩
  have get' (f : Desk p → Tr p κ K (Except Abort Bytes)) : lawT gt gp z H E sign (get >>= f) w = lawT gt gp z H E sign (f w.d) w := rfl
  simp only [L, T, Member.frames, framesT, get', hy, hs]
  split_ifs with h1 h2 h3 h4
  · exact .inr (.inl ⟨fun _ => rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨_, fun _ => rfl, rfl⟩))
  · exact .inr (.inl ⟨fun _ => rfl, rfl⟩)
  · exact .inr (.inr (.inr ⟨f, _, f.lt_succ_self, by rw [List.length_drop]; omega, .inl ⟨fun _ => rfl, rfl⟩⟩))
  · refine .inr (.inr (.inr ⟨f, (a :: b).drop (8 + number (cut (a :: b) 4 4)), f.lt_succ_self, by rw [List.length_drop]; omega,
      .inr ⟨decide ((a :: b).length = 8 + number (cut (a :: b) 4 4)), ((cut (a :: b) 8 (number (cut (a :: b) 4 4))).headD 0).val,
        (cut (a :: b) 8 (number (cut (a :: b) 4 4))).tail, ?_, fun O => ?_, ?_⟩⟩))
    · simp only [cut, List.length_tail, List.length_take, List.length_drop]; omega
    · unfold onL; split <;> rename_i e <;> simp only [e]
    · congr 2

/-! ## Steps, and runs of steps -/
theorem Here.there {x wl w y t} (h : Here gt gp z H E sign v c a l₀ n x wl w y t) : There gt gp z H E sign v c a n x wl w y t :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
variable (l₀) in
/-- The signatures of this move have distinct keys of coins, unless a twin is marked. -/
def Logged (w : World p κ K) : Prop := w.d.twin = false → ∃ l, w.b.signed = l ++ l₀ ∧ (l.map fun e => coinKey e.2).Nodup
theorem keys_apart {l : List (Party p × Bytes)} (nd : (l.map fun e => e.2.drop (e.2.length - 64)).Nodup)
    (len : ∀ e ∈ l, (e.2.drop (e.2.length - 64)).length = 64) : (l.map fun e => coinKey e.2).Nodup :=
  nodup_coinKey (fun e he => by have := len e he; rw [List.length_drop] at this; omega) nd
theorem Here.logged {x wl w y t} (h : Here gt gp z H E sign v c a l₀ n x wl w y t) : Logged l₀ w := fun q =>
  h.noted.log.imp fun _ k => ⟨k.1, keys_apart (k.2.nodup_iff.2 (h.noted.apart q)) (h.noted.length k.2)⟩
theorem There.batch {x wl w y t} (h : There gt gp z H E sign v c a n x wl w y t) : ((∃ s, x.phase = .hello s) ∧ t.batch = none) ∨
    ((∀ s, x.phase ≠ .hello s) ∧ ∃ B, t.batch = some B ∧ x.batch.sid = digestBytes B.sid) := by
  have := h.phased; unfold Phased at this
  rcases e : x.phase with s | _ | _ | r <;> simp only [e] at this
  · exact .inl ⟨⟨s, rfl⟩, this.1⟩
  · obtain ⟨B, d, -⟩ := this; exact .inr ⟨by simp, B, d.batch, d.sid⟩
  · obtain ⟨B, _, d, -⟩ := this; exact .inr ⟨by simp, B, d.batch, d.sid⟩
  · obtain ⟨B, _, d, -⟩ := this; exact .inr ⟨by simp, B, d.batch, d.sid⟩
theorem There.party {x x' wl wl' w w' y y' t t'} (h : There gt gp z H E sign v c a n x wl w y t) (h' : There gt gp z H E sign v c a n x' wl' w' y' t')
    (e : x'.me = x.me) : t'.com = t.com ∧ t'.party = t.party :=
  have com : t'.com = t.com := congrArg (·.com) (h'.base.who.eq.trans h.base.who.eq.symm)
  ⟨com, num_same h.base.ok (com ▸ h'.base.me.2.2.1) h.base.me.2.2.1 ((com ▸ h'.base.me.1.symm).trans (e.trans h.base.me.1))⟩
theorem twin_on {x x' wl wl' w w' y y' t t'} (h : There gt gp z H E sign v c a n x wl w y t) (h' : There gt gp z H E sign v c a n x' wl' w' y' t')
    (e : Effects gt gp Ends n x x' t w w') (o : Onward x x') (tw : Twin κ w.s) : Twin κ w'.s := by
  obtain ⟨t'', ht, -⟩ := e.state.2.2
  have hn := (List.getElem?_eq_some_iff.1 h.proc).1
  obtain rfl : t'' = t' := Option.some.inj ((List.getElem?_set_self hn).symm.trans (ht ▸ h'.proc))
  have k (m : ℕ) : ∀ a ∈ w.s.procs[m]?, ∃ a' ∈ w'.s.procs[m]?, a'.num a'.party = a.num a.party ∧ ∀ b ∈ a.batch, ∃ b' ∈ a'.batch, b'.sid = b.sid := fun a ha => by
    by_cases q : n = m
    · subst q; cases h.proc.symm.trans ha
      refine ⟨t'', h'.proc, h'.base.me.1.symm.trans (e.fixed.2.1.trans h.base.me.1), fun b hb => ?_⟩
      rcases h.batch with ⟨-, q⟩ | ⟨past, B, q, sid⟩
      · rw [q] at hb; cases hb
      cases q.symm.trans hb
      rcases h'.batch with ⟨⟨s, q⟩, -⟩ | ⟨-, B', q', sid'⟩
      · obtain ⟨-, s, q⟩ := o.hello s q; exact absurd q (past s)
      · exact ⟨B', q', digestBytes_inj.1 (by rw [← sid', o.batch past, sid])⟩
    · exact ⟨a, by rw [ht, Option.mem_def, List.getElem?_set_ne q]; exact ha, rfl, fun b hb => ⟨b, hb, rfl⟩⟩
  obtain ⟨m, m', ne, a, ha, a', ha', q, b, hb, b', hb', sid⟩ := tw
  obtain ⟨u, hu, f, g⟩ := k m a ha; obtain ⟨u', hu', f', g'⟩ := k m' a' ha'
  obtain ⟨d, hd, s⟩ := g b hb; obtain ⟨d', hd', s'⟩ := g' b' hb'
  exact ⟨m, m', ne, u, hu, u', hu', by rw [f, f', q], d, hd, d', hd', by rw [s, s', sid]⟩
variable (gt gp z H E Ends v n) in
/-- A run of steps inside a delivery. -/
structure Ran (X : Drawn.State p) (q : LProc p) (x : Member) (wl : Wallet p) (w : World p κ K) (y : Shade p)
    (x' : Member) (wl' : Wallet p) (w' : World p κ K) (y' : Shade p) : Prop where
  twin : w.d.twin → w'.d.twin
  twinned : Twin κ w.s → Twin κ w'.s
  beside : Beside X w → Beside X w'
  me : x'.me = x.me
  keep : w'.d.twin = false → ¬ Twin κ w'.s → Mirror H E Ends gt gp v z.toSeeds (finL κ v X n q x wl) (finD w.d q.job y) w.s w.b →
    Mirror H E Ends gt gp v z.toSeeds (finL κ v X n q x' wl') (finD w'.d q.job y') w'.s w'.b
variable {X : Drawn.State p} {q : LProc p} {id : Identity} {wl : Wallet p}
theorem Ran.refl {x w y} : Ran gt gp z H E Ends v n X q x wl w y x wl w y := ⟨fun h => h, fun h => h, fun h => h, rfl, fun _ _ m => m⟩
theorem Ran.trans {x w y x' wl' w' y' x'' wl'' w'' y''} (a : Ran gt gp z H E Ends v n X q x wl w y x' wl' w' y')
    (b : Ran gt gp z H E Ends v n X q x' wl' w' y' x'' wl'' w'' y'') : Ran gt gp z H E Ends v n X q x wl w y x'' wl'' w'' y'' :=
  ⟨fun h => b.twin (a.twin h), fun h => b.twinned (a.twinned h), fun h => b.beside (a.beside h), b.me.trans a.me, fun t u m =>
    b.keep t u (a.keep (by cases e : w'.d.twin; rfl; rw [b.twin e] at t; cases t) (fun h => u (b.twinned h)) m)⟩
theorem Ran.step (hS : Steps) (hq : X.procs[n]? = some q) {x x' wl' w w' y y' t t'} (b : Beside X w) (halts : Halts x)
    (h : There gt gp z H E sign v q.record q.slot n x wl w y t) (e : Effects gt gp Ends n x x' t w w')
    (h' : There gt gp z H E sign v q.record q.slot n x' wl' w' y' t') (o : Onward x x')
    (hw : wl' = wl ∨ ∃ s, x.phase = .hello s) : Ran gt gp z H E Ends v n X q x wl w y x' wl' w' y' :=
  ⟨e.desk.2.2.2.1, twin_on h h' e o, fun b => ⟨e.desk.2.1.trans b.1, e.desk.2.2.1.trans b.2⟩, e.fixed.2.1, fun a u m =>
    hS p κ K gt gp z H E Ends sign v X n q q.job x x' wl wl' w w' y t y' t' hq rfl b halts m h e h' o hw a u⟩
theorem Effect.effects {x x' : Member} {l t w w'} (e : Effect gt gp Ends n { x with last := l } x' t w w') : Effects gt gp Ends n x x' t w w' :=
  ⟨e.desk, e.state, e.book, ⟨e.fixed.1, e.fixed.2.1, e.fixed.2.2.1, rfl, rfl, e.fixed.2.2.2.2.2⟩, e.first, e.disk, e.opened⟩
theorem Effect.bumped {x x' : Member} {l t w w'} (e : Effect gt gp Ends n { x with last := l } x' t w w') :
    Effects gt gp Ends n x { x' with seen := x'.seen + 1 } t w (w'.bump n) := by
  obtain ⟨d1, d2, d3, d5, y', d6⟩ := e.desk
  refine ⟨⟨d1, d2, d3, d5, { y' with seen := y'.seen + 1 }, ?_⟩, e.state, e.book,
    ⟨e.fixed.1, e.fixed.2.1, e.fixed.2.2.1, rfl, rfl, e.fixed.2.2.2.2.2⟩, e.first, e.disk, e.opened⟩
  simp only [World.bump, d6]
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_modify, List.getElem?_set]
  split_ifs <;> simp_all
variable (gt gp z H E Ends sign v l₀ n X q) in
/-- The end of the frames on both sides. -/
def Ended (wl : Wallet p) (x : Member) (w : World p κ K) (y : Shade p) (L : Except Abort Bytes × Member) (a : Except Abort Bytes)
    (w' : World p κ K) : Prop :=
  w'.R = w.R ∧ (w.Fits sign → Same wl L.1 a) ∧ Logged l₀ w' ∧ ∃ y' t',
    There gt gp z H E sign v q.record q.slot n L.2 wl w' y' t' ∧ Ran gt gp z H E Ends v n X q x wl w y L.2 wl w' y'
variable (gt gp z H E Ends sign v l₀ n X q id) in
/-- The frames of a member that has dealt draw nothing. -/
def Loops (wl : Wallet p) (f : ℕ) : Prop := ∀ b x last lastT (w : World p κ K) y t,
  Here gt gp z H E sign v q.record q.slot l₀ n x wl w y t → Owns z id t → (∀ s, x.phase ≠ .hello s) → Halts x →
  Beside X w → b.length < 2 ^ 62 → (w.Fits sign → Same wl last lastT) →
  ∃ a w', Gives gt gp z H E sign (framesT κ K wd H E Ends f n lastT b) w a w' ∧ Ended gt gp z H E Ends sign v l₀ n X q wl x w y
    (Member.frames (ora κ gt gp v q.record q.slot wl sign) H E Ends (some id) f x last b) a w'
/-- After a message, the rest of the delivery. -/
theorem after_message (hS : Steps) (hq : X.procs[n]? = some q) {f rest}
    (ih : Loops gt gp z H E Ends sign v l₀ n X q id wl f) (hr : rest.length < 2 ^ 62) {x : Member} {l kind m w w' y t y' t' a left}
    (h : There gt gp z H E sign v q.record q.slot n x wl w y t) (own : Owns z id t) (halts : Halts x) (b : Beside X w)
    (hl : Member.handle (ora κ gt gp v q.record q.slot wl sign) H E Ends { x with last := l } (some id) kind m = left)
    (hR : w'.R = w.R) (same : w.Fits sign → Same wl (left.map (·.1)) a) (ok : a.isOk = left.isOk) {x'}
    (hx : x' = match left with | .ok y => y.2 | .error _ => { x with last := l }) (e : Effect gt gp Ends n { x with last := l } x' t w w')
    (h' : Here gt gp z H E sign v q.record q.slot l₀ n x' wl w' y' t') :
    ∃ a₂ w₂, Gives gt gp z H E sign (onT κ H E Ends f n rest a) w' a₂ w₂ ∧ Ended gt gp z H E Ends sign v l₀ n X q wl x w y
      (onL H E Ends (ora κ gt gp v q.record q.slot wl sign) (some id) f { x with last := l } rest left) a₂ w₂ := by
  rcases left with e₁ | ⟨reply, x₁⟩ <;> rcases a with e₂ | reply' <;> try cases ok
  · subst hx
    exact ⟨_, w', .pure _, hR, same, h'.logged, y', t', h'.there, .step hS hq b halts h e.effects h'.there
      ⟨⟨fun _ => rfl, fun s q => ⟨rfl, s, q⟩, fun _ _ _ => rfl, fun _ => rfl⟩, fun _ e => e⟩ (.inl rfl)⟩
  · subst hx
    have r := Ran.step hS hq b halts h e.bumped h'.bump.there
      ⟨⟨handle_batch hl, fun s q => absurd q (handle_past hl s), fun r q d => absurd d (handle_vote hl q), (handle_halts hl halts).2⟩,
        handle_gifted hl⟩ (.inl rfl)
    obtain ⟨a₂, w₂, g, o₁, o₂, o₃, y₂, t₂, o₄, o₅⟩ := ih rest _ (pure reply) (pure reply') _ _ _ h'.bump
      (by unfold Owns at own ⊢; rwa [(h.party h'.there e.fixed.2.1).2]) (handle_past hl)
      (handle_halts hl halts).1 (r.beside b) hr fun fit => same (hR.symm.trans fit)
    exact ⟨a₂, w₂, (Gives.modify _).bind g, o₁.trans hR, fun fit => o₂ (hR.trans fit), o₃, y₂, t₂, o₄, r.trans o₅⟩
theorem ended_attest (hAt : Attests) (hS : Steps) (hk : Sizes κ) (hq : X.procs[n]? = some q) {x w y t}
    (h : Here gt gp z H E sign v q.record q.slot l₀ n x wl w y t) (own : Owns z id t) (halts : Halts x) (bs : Beside X w) (m) :
    ∃ a w', Gives gt gp z H E sign (attestT κ K wd y m) w a w' ∧ Ended gt gp z H E Ends sign v l₀ n X q wl x w y
      (x.attest (ora κ gt gp v q.record q.slot wl sign) (some id) m, x) a w' := by
  obtain ⟨a, d', b', g, fit, hd, tw, e₁, log⟩ := hAt p κ K gt gp z H E sign _ _ _ l₀ n x wl w y t id m hk h own
  obtain ⟨sg, tw', rfl⟩ : ∃ sg tw, d' = { w.d with signed := sg, twin := tw } := ⟨_, _, hd⟩
  have h' : There gt gp z H E sign v q.record q.slot n x wl ⟨{ w.d with signed := sg, twin := tw' }, w.s, b', w.R⟩ y t :=
    ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
  have e := Effect.refl (Ends := Ends) h
  refine ⟨a, _, g, rfl, fun f => ?_, fun q => (log q).imp fun _ k => ⟨k.1, keys_apart k.2.1 k.2.2⟩, y, t, h', .step hS hq bs halts h.there
    ⟨⟨rfl, rfl, rfl, tw, e.desk.2.2.2.2⟩, e.state, e₁, e.fixed, e.first, .inl ⟨rfl, rfl, rfl⟩, e.opened⟩ h'
    ⟨⟨fun _ => rfl, fun s q => ⟨rfl, s, q⟩, fun _ _ _ => rfl, fun _ => rfl⟩, fun _ e => e⟩ (.inl rfl)⟩
  rw [fit f]; dsimp only
  exact same_of_eq fun b q => by rw [attest_head q]; decide
theorem ended_here {x w y t L a} (h : Here gt gp z H E sign v q.record q.slot l₀ n x wl w y t) (s : w.Fits sign → Same wl L a) :
    Ended gt gp z H E Ends sign v l₀ n X q wl x w y (L, x) a w := ⟨rfl, s, h.logged, y, t, h.there, .refl⟩
theorem follows_default {O : Oracles} {x w y t} {kind : ℕ} {l : Bool} {b : Bytes} (h : Here gt gp z H E sign v c a l₀ n x wl w y t)
    (hx : (∃ s, x.phase = .hello s) ∧ kind ≠ 1 ∨ (∃ hd o g, x.phase = .dealt hd o g) ∧ kind ≠ 2 ∨
      (∃ o g m f tt, x.phase = .objected o g m f tt) ∧ kind ≠ 11 ∧ kind ≠ 12) :
    Follows gt gp z H E Ends sign v c a l₀ n x wl w t (x.handle O H E Ends (some id) kind b) (handleT κ K wd H E Ends y l kind b) := by
  obtain ⟨e, g⟩ := handle_default (O := O) (Ends := Ends) (me := some id) (l := l) (b := b) h hx
  rw [e]; exact ⟨_, w, g, fun _ => .inl rfl, rfl, .refl h, y, t, h⟩
theorem loops (hT : Tests) (hAd : Answered) (hA : Answers) (hR : Runs) (hAt : Attests) (hS : Steps) (hcd : Coded wd p) (hk : Sizes κ)
    (hq : X.procs[n]? = some q) (f) : Loops gt gp z H E Ends sign v l₀ n X q id wl f := by
  induction f using Nat.strong_induction_on with | _ f ih =>
  intro b x last lastT w y t h own past halts bs hb same
  rcases frame_cases (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (Ends := Ends) (sign := sign) h.shade h.shaded.same.1 f (some id) last lastT hb with
    ⟨l, r⟩ | ⟨l, r⟩ | ⟨m, l, r⟩ | ⟨f', rest, lt, hr, ⟨l, r⟩ | ⟨l', kind, m, hm, l, r⟩⟩ <;>
    rw [show Member.frames _ H E Ends (some id) f x last b = _ from l _]
  · exact ⟨_, w, ⟨r, rfl⟩, ended_here h same⟩
  · exact ⟨_, w, ⟨r, rfl⟩, ended_here h fun _ => .inl rfl⟩
  · obtain ⟨a, w', g, e⟩ := ended_attest (Ends := Ends) hAt hS hk hq h own halts bs m
    exact ⟨a, w', ⟨r.trans g.1, g.2⟩, e⟩
  · obtain ⟨a, w', g, e⟩ := ih f' lt rest x last lastT w y t h own past halts bs hr same
    exact ⟨a, w', ⟨r.trans g.1, g.2⟩, e⟩
  have h₁ := h.last l'
  have fo : Follows gt gp z H E Ends sign v q.record q.slot l₀ n { x with last := l' } wl w t
      (Member.handle (ora κ gt gp v q.record q.slot wl sign) H E Ends { x with last := l' } (some id) kind m)
      (handleT κ K wd H E Ends y l' kind m) := by
    obtain ⟨ph, e⟩ : ∃ ph, x.phase = ph := ⟨_, rfl⟩
    rcases ph with s | ⟨hd, o, g⟩ | ⟨o, g, ms, fl, ts⟩ | r
    · exact absurd e (past s)
    · by_cases k : kind = 2
      · subst k; exact hT p κ K gt gp z H E Ends sign _ _ _ l₀ n _ wl w y t id m hcd hk h₁ own (by simp only [e]) hm
      · exact follows_default h₁ (.inr (.inl ⟨⟨_, _, _, e⟩, k⟩))
    · by_cases k : kind = 11
      · subst k; exact hA p κ K gt gp z H E Ends sign _ _ _ l₀ n _ wl w y t id m hcd hk h₁ own (by simp only [e]) hm
      by_cases k' : kind = 12
      · subst k'; exact hAd p κ K gt gp z H E Ends sign _ _ _ l₀ n _ wl w y t id m hcd hk h₁ own (by simp only [e]) hm
      · exact follows_default h₁ (.inr (.inr ⟨⟨_, _, _, _, _, e⟩, k, k'⟩))
    · exact hR kind p κ K gt gp z H E Ends sign _ _ _ l₀ n _ wl w y t id m hcd hk h₁ own (by simp only [e]) hm
  generalize hl : Member.handle _ H E Ends { x with last := l' } (some id) kind m = left at fo ⊢
  obtain ⟨a, w', g, sm, ok, e, y', t', h'⟩ := fo
  obtain ⟨a₂, w₂, g₂, en⟩ := after_message hS hq (ih f' lt) hr h.there own halts bs hl g.2 sm ok rfl e h'
  exact ⟨a₂, w₂, ⟨r.trans (g.bind g₂).1, (g.bind g₂).2⟩, en⟩

/-! ## A member that has not dealt -/
theorem Here.wallet {x w y t s} (h : Here gt gp z H E sign v c a l₀ n x wl w y t) (e : x.phase = .hello s) (wl') :
    Here gt gp z H E sign v c a l₀ n x wl' w y t :=
  ⟨h.1, h.2, h.3, h.4, h.5, by have := h.phased; unfold Phased at this ⊢; simp only [e] at this ⊢; exact this,
    ⟨h.shaded.who, h.shaded.same, by have := h.shaded.phase; simp only [e] at this ⊢; exact this⟩, h.noted⟩
theorem greets (hD : Deals) (hT : Tests) (hAd : Answered) (hA : Answers) (hR : Runs) (hAt : Attests) (hS : Steps) (hcd : Coded wd p)
    (hk : Sizes κ) (hq : X.procs[n]? = some q) {x last s y t} {w : World p κ K}
    (h : Here gt gp z H E sign v q.record q.slot l₀ n x wl w y t) (own : Owns z id t) (e : x.phase = .hello s)
    (halts : Halts x) (bs : Beside X w) (quiet : ∀ a, last = .ok a → a.head? ≠ some 6) (f) : ∀ b : Bytes, b.length < 2 ^ 62 →
    ∃ out : Draws p → Except Abort Bytes × World p κ K, lawT gt gp z H E sign (framesT κ K wd H E Ends f n last b) w =
      (unif _).map (fun k => ((((out k).1, (out k).2.d), (out k).2.s), (out k).2.b)) ∧ ∀ k, Ended gt gp z H E Ends sign v l₀ n X q (redrawn wl k) x w y
        (Member.frames (ora κ gt gp v q.record q.slot (redrawn wl k) sign) H E Ends (some id) f x last b) (out k).1 (out k).2 := by
  induction f using Nat.strong_induction_on with | _ f ih =>
  intro b hb
  have each {m : Tr p κ K (Except Abort Bytes)} {L : Draws p → Except Abort Bytes × Member}
      (r : lawT gt gp z H E sign (framesT κ K wd H E Ends f n last b) w = lawT gt gp z H E sign m w)
      (a : ∀ k, ∃ a w', Gives gt gp z H E sign m w a w' ∧ Ended gt gp z H E Ends sign v l₀ n X q (redrawn wl k) x w y (L k) a w') :
      ∃ out : Draws p → Except Abort Bytes × World p κ K, lawT gt gp z H E sign (framesT κ K wd H E Ends f n last b) w =
        (unif _).map (fun k => ((((out k).1, (out k).2.d), (out k).2.s), (out k).2.b)) ∧
        ∀ k, Ended gt gp z H E Ends sign v l₀ n X q (redrawn wl k) x w y (L k) (out k).1 (out k).2 := by
    choose a w' g en using a
    exact ⟨fun k => (a k, w' k), r.trans (law_of_all fun k => (g k).1), en⟩
  rcases frame_cases (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (Ends := Ends) (sign := sign) h.shade h.shaded.same.1 f (some id) last last hb with
    ⟨l, r⟩ | ⟨l, r⟩ | ⟨m, l, r⟩ | ⟨f', rest, lt, hr, ⟨l, r⟩ | ⟨l', kind, m, hm, l, r⟩⟩ <;>
    simp only [show ∀ O, Member.frames O H E Ends (some id) f x last b = _ from l]
  · exact each r fun k => ⟨_, w, .pure _, ended_here (h.wallet e _) fun _ => same_of_eq quiet⟩
  · exact each r fun k => ⟨_, w, .pure _, ended_here (h.wallet e _) fun _ => .inl rfl⟩
  · exact each r fun k => ended_attest hAt hS hk hq (h.wallet e _) own halts bs m
  · rw [r]; exact ih f' lt rest hr
  have h₁ := h.last l'
  have lp k := loops (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (Ends := Ends) (sign := sign) (l₀ := l₀) (v := v) (id := id)
    (wl := redrawn wl k) hT hAd hA hR hAt hS hcd hk hq f'
  by_cases k1 : kind = 1
  swap
  · refine each r fun k => ?_
    have fo := follows_default (O := ora κ gt gp v q.record q.slot (redrawn wl k) sign) (Ends := Ends) (id := id) (l := l') (b := m)
      (h₁.wallet e (redrawn wl k)) (.inl ⟨⟨s, e⟩, k1⟩)
    generalize hl : Member.handle _ H E Ends { x with last := l' } (some id) kind m = left at fo ⊢
    obtain ⟨a, w', g, sm, ok, ef, y', t', h'⟩ := fo
    obtain ⟨a₂, w₂, g₂, en⟩ := after_message hS hq (lp k) hr (h.wallet e _).there own halts bs hl g.2 sm ok rfl ef h'
    exact ⟨a₂, w₂, g.bind g₂, en⟩
  subst k1
  have hl (k) : Member.handle (ora κ gt gp v q.record q.slot (redrawn wl k) sign) H E Ends { x with last := l' } (some id) 1 m =
      Member.start (ora κ gt gp v q.record q.slot (redrawn wl k) sign) { x with last := l' } (some id) s m := by
    simp only [Member.handle, e]
  rcases hD p κ K gt gp z H E Ends sign _ _ _ l₀ n _ wl w y t id m s hcd hk h₁ own e hm with ⟨ab, le, g⟩ | ⟨reply, out, law, fa⟩
  · refine each r fun k => ?_
    have hl' := (hl k).trans (le k)
    obtain ⟨a₂, w₂, g₂, en⟩ := after_message hS hq (lp k) hr (h.wallet e _).there own halts bs hl' rfl (a := .error ab)
      (fun _ => .inl rfl) rfl rfl (.refl h₁) (h₁.wallet e _)
    exact ⟨a₂, w₂, g.bind g₂, hl' ▸ en⟩
  have next (k) : ∃ a₂ w₂, Gives gt gp z H E sign (onT κ H E Ends f' n rest (.ok (reply k))) (out k).2.2 a₂ w₂ ∧
      Ended gt gp z H E Ends sign v l₀ n X q (redrawn wl k) x w y (onL H E Ends (ora κ gt gp v q.record q.slot (redrawn wl k) sign)
        (some id) f' { x with last := l' } rest (Member.handle (ora κ gt gp v q.record q.slot (redrawn wl k) sign) H E Ends
          { x with last := l' } (some id) 1 m)) a₂ w₂ := by
    obtain ⟨le, fit, hR', ef, y', t', h'⟩ := fa k
    have hl' := (hl k).trans le
    rw [hl']
    exact after_message hS hq (lp k) hr (h.wallet e _).there own halts bs hl' hR' (fun f => by
      rw [fit f]; exact same_of_eq fun b q => by cases q; rw [start_head le]; decide) rfl rfl ef h'
  choose a₂ w₂ g₂ en using next
  refine ⟨fun k => (a₂ k, w₂ k), ?_, en⟩
  rw [r, lawT_bind, law, PMF.bind_map, PMF.map]
  refine congrArg _ (funext fun k => ?_)
  have := (g₂ k).1
  rwa [show (out k).2.2 = ⟨(out k).2.2.d, (out k).2.2.s, (out k).2.2.b, w.R⟩ by rw [← (fa k).2.2.1]] at this

/-! ## The end of a delivery -/
variable (κ) in
def tailT (n : ℕ) (job : Job) (r : Except Abort Bytes) : Tr p κ K (Except Abort Bytes) := do
  let y ← (match r with
    | .error .tooFew | .error .notApproved => (fun s => pure (13 :: word ((s.shades[n]?.map (·.seen)).getD 0))) <$> get
    | y => pure y : Tr p κ K _)
  let s ← get
  let some x := s.shades[n]? | pure y
  setShade κ K { x with stored := none, job }
  match x.stored with
  | some (name, rho, t, cert) => do
      let keep := (s.state.held x.slot).isNone ∧ ¬ s.state.had _root_.id x.party name
      modify fun s => { s with
        disk := s.disk ++ [⟨x.party, x.slot, ⟨rho, t, name⟩, x.task.who, [], True⟩]
        gone := if keep then s.gone else s.disk.length :: s.gone }
      pure (if keep then pure cert else y)
  | none => pure y
theorem deliverT_eq {w : World p κ K} {y} (hy : w.d.shades[n]? = some y) (b) : lawT gt gp z H E sign (deliverT κ K wd H E Ends n b) w =
    lawT gt gp z H E sign (framesT κ K wd H E Ends b.length n (if b = [] then pure (9 :: word y.seen) else throw .outOfTurn) b >>= tailT κ n y.job) w := by
  have get' (f : Desk p → Tr p κ K (Except Abort Bytes)) : lawT gt gp z H E sign (get >>= f) w = lawT gt gp z H E sign (f w.d) w := rfl
  unfold deliverT; rw [get']; simp only [hy]; rfl
theorem tail_gives {x w y t} (h : There gt gp z H E sign v q.record q.slot n x wl w y t) (bs : Beside X w) (qp : t.party = q.party) (L a) :
    ∃ a', Gives gt gp z H E sign (tailT κ n q.job a) w a' { w with d := finD w.d q.job y } ∧
      (w.Fits sign → Same wl L a → replyL X q wl (counted (L, x)) = a') := by
  obtain ⟨a₁, g₁, e₁⟩ : ∃ a₁, Gives gt gp z H E sign (match a with
      | .error .tooFew | .error .notApproved => (fun s => pure (13 :: word ((s.shades[n]?.map (·.seen)).getD 0))) <$> get
      | y => pure y : Tr p κ K (Except Abort Bytes)) w a₁ w ∧ (Same wl L a →
        (if (counted (L, x)).1 = pure (6 :: zeros 32) then pure (6 :: List.ofFn wl.seed) else (counted (L, x)).1) = a₁) := by
    have lack (e) (he : e = Abort.tooFew ∨ e = .notApproved) : (if (counted (.error e, x)).1 = pure (6 :: zeros 32) then pure (6 :: List.ofFn wl.seed)
        else (counted (.error e, x)).1) = (pure (13 :: word ((w.d.shades[n]?.map (·.seen)).getD 0)) : Except Abort Bytes) := by
      rw [h.shade, Option.map_some, Option.getD_some, h.shaded.same.1]
      rcases he with rfl | rfl <;> exact if_neg fun q => by cases q
    split
    · exact ⟨_, Gives.get.map _, fun s => by
        rcases L with e | _; exacts [lack e (s.elim (fun q => .inl q.symm) fun q => .inr q.1), s.elim]⟩
    · exact ⟨_, Gives.get.map _, fun s => by
        rcases L with e | _; exacts [lack e (s.elim (fun q => .inr q.symm) fun q => .inr q.1), s.elim]⟩
    · rename_i n₁ n₂
      refine ⟨_, .pure _, fun s => ?_⟩
      rcases L with e | u <;> rcases a with e' | u'
      · obtain rfl : e' = e := s.resolve_right fun q => n₁ (by rw [q.2])
        cases e' <;> first | rfl | exact (n₁ rfl).elim | exact (n₂ rfl).elim
      · exact s.elim
      · exact s.elim
      · have s : u' = if u = 6 :: zeros 32 then 6 :: List.ofFn wl.seed else u := s
        show (if (Except.ok u : Except Abort Bytes) = .ok (6 :: zeros 32) then _ else _) = _
        simp only [s, Except.ok.injEq]; split <;> rfl
  obtain ⟨held, had⟩ := h.keeps bs qp
  have st := h.shaded.same.2.2
  unfold tailT replyL keptL Member.takeShare
  rw [counted_snd]
  rcases ey : y.stored with _ | ⟨name, rho, u, cert⟩ <;> rw [ey] at st
  · obtain ex : x.stored = none := by simpa using st.1.symm
    refine ⟨a₁, g₁.bind (Gives.get.bind ?_), fun _ s => by simp only [ex, ite_self, Option.filter_none, Option.elim]; exact e₁ s⟩
    simp only [h.shade, ey]
    refine (Gives.setShade _).bind (by convert Gives.pure a₁ using 2; simp [finD, ey])
  rcases ex : x.stored with _ | σ <;> rw [ex] at st
  · cases st.1
  obtain rfl : name = σ.1.sharing.name := (Prod.mk.inj (Option.some.inj st.1)).1
  refine ⟨if (w.d.state.held y.slot).isNone ∧ ¬ w.d.state.had _root_.id y.party σ.1.sharing.name then pure cert else a₁,
    g₁.bind (Gives.get.bind ?_), fun f s => ?_⟩
  · simp only [h.shade, ey]
    exact (Gives.setShade _).bind ((Gives.modify _).bind (by convert Gives.pure _ using 2; simp [finD, ey]))
  · obtain rfl : cert = σ.2 := Option.some.inj (st.2 f)
    rw [held, had, ← e₁ s]
    cases X.held q.slot <;> by_cases k : X.had (·.sharing) q.party σ.1.sharing.name <;> simp [k, Option.filter]
theorem Here.calls {x wl w y t} (h : Here gt gp z H E sign v c a l₀ n x wl w y t) (k : ℕ) :
    Here gt gp z H E sign v c a l₀ n { x with calls := k } wl w y t := by
  refine ⟨h.1, h.2, h.3, h.4, { h.base with }, ?_, { h.shaded with }, { h.noted with }⟩
  have := h.phased
  unfold Phased at this ⊢; dsimp only
  split <;> rename_i e <;> simp only [e] at this
  · exact this
  · obtain ⟨B, u, r⟩ := this; exact ⟨B, { u with }, r⟩
  · obtain ⟨B, hd, u, r⟩ := this; exact ⟨B, hd, { u with }, r⟩
  · obtain ⟨B, D, u, r⟩ := this; exact ⟨B, D, { u with }, { r with }⟩
theorem det_of (hD : Deals) (hT : Tests) (hAd : Answered) (hA : Answers) (hR : Runs) (hAt : Attests) (hS : Steps) : Det := by
  intro p κ K gt gp z H E Ends v X w n b q sign hcd hk ground pl m sg hq hb
  obtain ⟨y, hy, t, ht, yn, pm⟩ := m.each n q hq
  have st : q.member.1.stored = none := pm.fresh.1
  have sy : y.stored = none := by simpa [st] using pm.shaded.same.2.2.1
  have h₀ : Here gt gp z H E sign v q.record q.slot w.b.signed n q.member.1 q.member.2 w y t :=
    ⟨ground, ⟨pm.slot, pl t (List.mem_of_getElem? ht)⟩, hy, ht, pm.base, pm.phased sign,
      ⟨yn ▸ pm.shaded.who, ⟨pm.shaded.same.1, pm.shaded.same.2.1, pm.shaded.same.2.2.1, fun _ => by simp [st, sy]⟩, pm.shaded.phase⟩,
      ⟨by simp [sg], by simp [sg], [], rfl, by simp [sg]⟩⟩
  have bs : Beside X w := m.disk
  let id : Identity := { identity κ v.ids q.party [] with coins := [], fresh := [] }
  have own : Owns z id t := by rw [Owns, pm.party.1, ground.root.id]; rfl
  let x : Member := { q.member.1 with calls := (q.member.1.calls + 1) % 2 ^ 64 }
  have h : Here gt gp z H E sign v q.record q.slot w.b.signed n x q.member.2 w y t := h₀.calls _
  have halts : Halts x := fun s => by simp [x, st] at s
  have halts₀ : Halts q.member.1 := fun s => by simp [st] at s
  have m₀ : Mirror H E Ends gt gp v z.toSeeds (finL κ v X n q q.member.1 q.member.2) (finD w.d q.job y) w.s w.b := by
    have e₁ : finL κ v X n q q.member.1 q.member.2 = X := by
      have : ({ q.member.1 with stored := none } : Member) = q.member.1 := by rw [← st]
      simp [finL, st, this, set_self hq]
    have e₂ : finD w.d q.job y = w.d := by
      have : ({ y with stored := none, job := q.job } : Shade p) = y := by rw [← sy, ← pm.party.2]
      unfold finD; rw [this, yn, set_self hy, sy]; simp
    rwa [e₁, e₂]
  let last : Except Abort Bytes := if b = [] then pure (9 :: word q.member.1.seen) else throw .outOfTurn
  have quiet (a) (e : last = .ok a) : a.head? ≠ some 6 := by
    simp only [last] at e; split at e <;> cases e; exact fun q => absurd (Option.some.inj q) (by decide)
  obtain ⟨out, law, en⟩ : ∃ out : Draws p → Except Abort Bytes × World p κ K, lawT gt gp z H E sign (framesT κ K wd H E Ends b.length n last b) w =
      (unif _).map (fun k => ((((out k).1, (out k).2.d), (out k).2.s), (out k).2.b)) ∧ ∀ k,
      Ran gt gp z H E Ends v n X q q.member.1 q.member.2 w y x (walletOf q k) w y ∧
      Ended gt gp z H E Ends sign v w.b.signed n X q (walletOf q k) x w y (Member.frames (ora κ gt gp v q.record q.slot (walletOf q k) sign)
        H E Ends (some id) b.length x last b) (out k).1 (out k).2 := by
    have on : Onward q.member.1 x := ⟨⟨fun _ => rfl, fun s q => ⟨rfl, s, q⟩, fun _ _ _ => rfl, fun _ => rfl⟩, fun _ e => e⟩
    by_cases e : ∃ s, q.member.1.phase = .hello s
    · obtain ⟨s, e⟩ := e
      have wo (k) : walletOf q k = redrawn q.member.2 k := by simp only [walletOf, e]; rfl
      obtain ⟨out, law, en⟩ := greets hD hT hAd hA hR hAt hS hcd hk hq h own e halts bs quiet b.length b hb
      exact ⟨out, law, fun k => wo k ▸ ⟨.step hS hq bs halts₀ h₀.there (Effect.refl h) (h.wallet e _).there on (.inr ⟨s, e⟩), en k⟩⟩
    · have wo (k) : walletOf q k = q.member.2 := by
        unfold walletOf; split; exacts [absurd ⟨_, ‹_›⟩ e, rfl]
      obtain ⟨a, w', g, en⟩ := loops hT hAd hA hR hAt hS hcd hk hq b.length b x last last w y t h own (fun s q => e ⟨s, q⟩)
        halts bs hb fun _ => same_of_eq quiet
      exact ⟨fun _ => (a, w'), law_of_all fun _ => g.1, fun k => (wo k).symm ▸ ⟨.step hS hq bs halts₀ h₀.there (Effect.refl h) h.there on (.inl rfl), en⟩⟩
  have tail (k) : ∃ a' y', Gives gt gp z H E sign (tailT κ n q.job (out k).1) (out k).2 a' { (out k).2 with d := finD (out k).2.d q.job y' } ∧
      ((out k).2.d.twin = false → w.Fits sign → ¬ Twin κ (out k).2.s →
        let L := deliverL κ H E Ends (glued κ wd gt gp) v X n q b k sign
        L.1 = a' ∧ Mirror H E Ends gt gp v z.toSeeds L.2 (finD (out k).2.d q.job y') (out k).2.s (out k).2.b) := by
    obtain ⟨r₀, eR, same, -, y', t', th, r⟩ := en k
    obtain ⟨a', g, rep⟩ := tail_gives th (r.beside bs) ((h.there.party th r.me).2.trans pm.party.1) _ (out k).1
    refine ⟨a', y', g, fun tw fit nt => ?_⟩
    simp only [deliverL]
    exact ⟨rep (eR.trans fit) (same fit), (congrArg (fun u => Mirror H E Ends gt gp v z.toSeeds (finL κ v X n q u _) _ _ _) (counted_snd _)).mpr
      ((r₀.trans r).keep tw nt m₀)⟩
  choose a' y' g fin using tail
  refine ⟨fun k => (a' k, { (out k).2 with d := finD (out k).2.d q.job (y' k) }), ?_, fun k tw => ⟨(en k).2.2.2.1 tw, fin k tw⟩⟩
  rw [deliverT_eq hy, h₀.shaded.same.1, lawT_bind, law, PMF.bind_map, PMF.map, pm.party.2]
  refine congrArg _ (funext fun k => ?_)
  have := (g k).1
  rwa [show (out k).2 = ⟨(out k).2.d, (out k).2.s, (out k).2.b, w.R⟩ by rw [← (en k).2.1]] at this
end Gyre.Party.Many
