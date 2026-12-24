import Gyre.Party.Bridge.Proof.DeliverDet
import Gyre.Party.Bridge.Proof.DeliverMember
import Gyre.Party.Bridge.Proof.DeliverClaims
import Gyre.Party.Bridge.Proof.DeliverStartSign
import Gyre.Party.Bridge.Proof.Outer
/-! # A delivery: its frames, its share, and the coins of its signatures -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In)

variable {p : Setup} {κ : Fixed} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {v : Drawn.Vault p} {c : Committee}
  {c₀ : Gyre.Keyed.Typed.Record p (prims κ)} {l₀ : List (Party p × Bytes)} {n : ℕ}

/-! ## Single frames -/
/-- The world after the count of messages of process `n` grows by one. -/
def World.bump (w : World p κ) (n : ℕ) : World p κ :=
  { w with d := { w.d with shades := w.d.shades.modify n fun y => { y with seen := y.seen + 1 } } }
section Congr
variable {x : Member} {wl : Drawn.Wallet p} {t : TProc p κ} {B : TBatch p κ}
theorem Base.last (h : Base gt gp c x t) (l : Bool) : Base gt gp c { x with last := l } t := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
theorem Base.seen (h : Base gt gp c x t) (k : ℕ) : Base gt gp c { x with seen := k } t := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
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
theorem Here.last {x wl w y t} (h : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) (l : Bool) :
    Here gt gp z H E sign v c c₀ l₀ n { x with last := l } wl w y t := by
  obtain ⟨g, r, hy, ht, ba, ph, ⟨who, same, phase⟩, ⟨past, apart, log⟩⟩ := h
  exact ⟨g, r, hy, ht, ba.last l, ph.last l, ⟨who, same, phase⟩, ⟨past, apart, log⟩⟩
theorem Here.bump {x wl w y t} (h : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) :
    Here gt gp z H E sign v c c₀ l₀ n { x with seen := x.seen + 1 } wl (w.bump n) { y with seen := y.seen + 1 } t := by
  obtain ⟨g, r, hy, ht, ba, ph, ⟨who, same, phase⟩, ⟨past, apart, log⟩⟩ := h
  refine ⟨g, r, ?_, ht, ba.seen _, ph.seen _, ⟨who, ⟨by rw [same.1], same.2⟩, phase⟩, ⟨past, apart, log⟩⟩
  simp only [World.bump, List.getElem?_modify, hy]; rfl

theorem set_self {α : Type} {l : List α} {n : ℕ} {a : α} (h : l[n]? = some a) : l.set n a = l := by
  obtain ⟨hn, e⟩ := List.getElem?_eq_some_iff.1 h
  exact List.ext_getElem (by simp) fun k h1 h2 => by
    rw [List.getElem_set]; split_ifs with hk
    · subst hk; exact e.symm
    · rfl
theorem Effect.refl {x wl w y t} (h : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) : Effect gt gp Ends n x x t w w :=
  ⟨⟨rfl, rfl, rfl, rfl, id, y, (set_self h.shade).symm⟩, ⟨rfl, rfl, rfl, rfl, t, (set_self h.proc).symm⟩, ⟨rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ e => e⟩, .inl rfl, .inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, fun _ _ _ => rfl⟩⟩

/-! ## The loop of frames -/
theorem attest_head {O : Oracles} {x : Member} {me : Option Identity} {m a : Bytes} (h : x.attest O me m = .ok a) : a.head? = some 14 := by
  unfold Member.attest at h
  rcases me with _ | id
  · simp at h
  · simp only at h
    split_ifs at h with h1 h2
    all_goals first | (injection h with h; rw [← h]; rfl) | cases h
theorem same_of_eq {wl : Drawn.Wallet p} {a : Except Abort Bytes} (h : ∀ b, a = .ok b → b.head? ≠ some 6) : Same wl a a := by
  rcases a with e | b
  · exact .inl rfl
  · show b = if b = 6 :: zeros 32 then _ else b
    rw [if_neg fun e => h b rfl (by rw [e]; rfl)]

/-- A message of a kind that the phase does not take aborts on both sides, and changes nothing. -/
theorem handle_default {O : Oracles} {x wl w y t} {me : Option Identity} {kind : ℕ} {l : Bool} {b : Bytes}
    (h : Here gt gp z H E sign v c c₀ l₀ n x wl w y t)
    (hx : (∃ s, x.phase = .hello s) ∧ kind ≠ 1 ∨ (∃ hd o g, x.phase = .dealt hd o g) ∧ kind ≠ 2 ∨
      (∃ o g m f tt, x.phase = .objected o g m f tt) ∧ kind ≠ 11 ∧ kind ≠ 12) :
    x.handle O H E Ends me kind b = throw .outOfTurn ∧
      Gives gt gp z H E sign (handleT κ wd H E Ends y l kind b) w (throw .outOfTurn) w := by
  have sh := h.shaded.phase
  have hr := h.record.1
  refine ⟨?_, ?_⟩
  · unfold Member.handle
    rcases hx with ⟨⟨s, e⟩, k⟩ | ⟨⟨hd, o, g, e⟩, k⟩ | ⟨⟨o, g, m, f, tt, e⟩, k1, k2⟩ <;> rw [e] <;> split <;> simp_all
  · unfold handleT
    refine Gives.bind Gives.get ?_
    simp only [hr]
    rcases hx with ⟨⟨s, e⟩, k⟩ | ⟨⟨hd, o, g, e⟩, k⟩ | ⟨⟨o, g, m, f, tt, e⟩, k1, k2⟩ <;> rw [e] at sh <;> simp only at sh
    · rw [sh]; split <;> first | exact Gives.pure _ | simp_all
    · rw [sh.1]; split <;> first | exact Gives.pure _ | simp_all
    · rw [sh.1]; split <;> first | exact Gives.pure _ | simp_all

/-! ## The four forms of a frame -/
variable (κ H E Ends) in
def onT (fuel n : ℕ) (rest : Bytes) : Except Abort Bytes → Tr p κ (Except Abort Bytes)
  | .ok reply => modify (fun s => { s with shades := s.shades.modify n fun y => { y with seen := y.seen + 1 } }) >>= fun _ =>
      framesT κ wd H E Ends fuel n (pure reply) rest
  | .error e => pure (throw e)
variable (H E Ends) in
def onL (O : Oracles) (me : Option Identity) (fuel : ℕ) (x : Member) (rest : Bytes) : Reply → Except Abort Bytes × Member
  | .ok (reply, y) => Member.frames O H E Ends me fuel { y with seen := y.seen + 1 } (pure reply) rest
  | .error e => (throw e, x)
theorem frame_cases {w : World p κ} {x : Member} {y : Shade p} (hy : w.d.shades[n]? = some y) (hs : y.seen = x.seen) (fuel me last lastT)
    {b : Bytes} (hb : b.length < 2 ^ 62) :
    let L (O : Oracles) := Member.frames O H E Ends me fuel x last b
    let T (m : Tr p κ (Except Abort Bytes)) := lawT gt gp z H E sign (framesT κ wd H E Ends fuel n lastT b) w = lawT gt gp z H E sign m w
    ((∀ O, L O = (last, x)) ∧ T (pure lastT)) ∨ ((∀ O, L O = (throw .malformed, x)) ∧ T (pure (throw .malformed))) ∨
    (∃ m, (∀ O, L O = (x.attest O me m, x)) ∧ T (attestT κ wd y m)) ∨ ∃ f rest, f < fuel ∧ rest.length < 2 ^ 62 ∧
      (((∀ O, L O = Member.frames O H E Ends me f x last rest) ∧ T (framesT κ wd H E Ends f n lastT rest)) ∨
      ∃ l kind m, m.length < 2 ^ 62 ∧ (∀ O, L O = onL H E Ends O me f { x with last := l } rest (Member.handle O H E Ends { x with last := l } me kind m)) ∧
        T (handleT κ wd H E Ends y l kind m >>= onT κ H E Ends f n rest)) := by
  intro L T
  rcases fuel with _ | f
  · exact .inl ⟨fun _ => by simp only [L, Member.frames], by simp only [T, framesT]⟩
  rcases b with _ | ⟨a, b⟩
  · exact .inl ⟨fun _ => by simp only [L, Member.frames], by simp only [T, framesT]⟩
  have get' (f : Desk p → Tr p κ (Except Abort Bytes)) : lawT gt gp z H E sign (get >>= f) w = lawT gt gp z H E sign (f w.d) w := rfl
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
theorem Here.there {x wl w y t} (h : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) : There gt gp z H E sign v c c₀ n x wl w y t :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
variable (l₀) in
/-- The signatures of this move have distinct keys of coins, unless a twin is marked. -/
def Logged (w : World p κ) : Prop := w.d.twin = false → ∃ l, w.b.signed = l ++ l₀ ∧ (l.map fun e => coinKey e.2).Nodup
theorem keys_apart {l : List (Party p × Bytes)} (nd : (l.map fun e => e.2.drop (e.2.length - 64)).Nodup)
    (len : ∀ e ∈ l, (e.2.drop (e.2.length - 64)).length = 64) : (l.map fun e => coinKey e.2).Nodup :=
  nodup_coinKey (fun e he => by have := len e he; rw [List.length_drop] at this; omega) nd
theorem Here.logged {x wl w y t} (h : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) : Logged l₀ w := fun q =>
  h.noted.log.imp fun _ k => ⟨k.1, keys_apart (k.2.nodup_iff.2 (h.noted.apart q)) (h.noted.length k.2)⟩
theorem There.batch {x wl w y t} (h : There gt gp z H E sign v c c₀ n x wl w y t) : ((∃ s, x.phase = .hello s) ∧ t.batch = none) ∨
    ((∀ s, x.phase ≠ .hello s) ∧ ∃ B, t.batch = some B ∧ x.batch.sid = digestBytes B.sid) := by
  have := h.phased; unfold Phased at this
  rcases e : x.phase with s | _ | _ | r <;> simp only [e] at this
  · exact .inl ⟨⟨s, rfl⟩, this.1⟩
  · obtain ⟨B, d, -⟩ := this; exact .inr ⟨by simp, B, d.batch, d.sid⟩
  · obtain ⟨B, _, d, -⟩ := this; exact .inr ⟨by simp, B, d.batch, d.sid⟩
  · obtain ⟨B, _, d, -⟩ := this; exact .inr ⟨by simp, B, d.batch, d.sid⟩
theorem twin_on {x x' wl wl' w w' y y' t t'} (h : There gt gp z H E sign v c c₀ n x wl w y t) (h' : There gt gp z H E sign v c c₀ n x' wl' w' y' t')
    (e : Effects gt gp Ends n x x' t w w') (o : Onward x x') (tw : Twin κ w.s) : Twin κ w'.s := by
  obtain ⟨t'', ht⟩ := e.state.2.2.2.2
  have hn := (List.getElem?_eq_some_iff.1 h.proc).1
  obtain rfl : t'' = t' := Option.some.inj ((List.getElem?_set_self hn).symm.trans (ht ▸ h'.proc))
  have k (m : ℕ) : ∀ a ∈ w.s.procs[m]?, ∃ a' ∈ w'.s.procs[m]?, a'.party = a.party ∧ ∀ b ∈ a.batch, ∃ b' ∈ a'.batch, b'.sid = b.sid := fun a ha => by
    by_cases q : n = m
    · subst q; cases h.proc.symm.trans ha
      refine ⟨t'', h'.proc, num_inj.1 (h'.base.me.1.symm.trans (e.fixed.2.1.trans h.base.me.1)), fun b hb => ?_⟩
      rcases h.batch with ⟨-, q⟩ | ⟨past, B, q, sid⟩
      · rw [q] at hb; cases hb
      cases q.symm.trans hb
      rcases h'.batch with ⟨⟨s, q⟩, -⟩ | ⟨-, B', q', sid'⟩
      · obtain ⟨-, s, q⟩ := o.hello s q; exact absurd q (past s)
      · exact ⟨B', q', by rw [← digestOf_digestBytes B'.sid, ← sid', o.batch past, sid, digestOf_digestBytes]⟩
    · exact ⟨a, by rw [ht, Option.mem_def, List.getElem?_set_ne q]; exact ha, rfl, fun b hb => ⟨b, hb, rfl⟩⟩
  obtain ⟨m, m', ne, a, ha, a', ha', q, b, hb, b', hb', sid⟩ := tw
  obtain ⟨u, hu, f, g⟩ := k m a ha; obtain ⟨u', hu', f', g'⟩ := k m' a' ha'
  obtain ⟨d, hd, s⟩ := g b hb; obtain ⟨d', hd', s'⟩ := g' b' hb'
  exact ⟨m, m', ne, u, hu, u', hu', by rw [f, f', q], d, hd, d', hd', by rw [s, s', sid]⟩
variable (gt gp z H E Ends n) in
/-- A run of steps inside a delivery. -/
structure Ran (X : Drawn.State p) (i : ℕ) (job : Job) (x : Member) (wl : Drawn.Wallet p) (w : World p κ) (y : Shade p)
    (x' : Member) (wl' : Drawn.Wallet p) (w' : World p κ) (y' : Shade p) : Prop where
  twin : w.d.twin → w'.d.twin
  twinned : Twin κ w.s → Twin κ w'.s
  disk : w'.d.disk = w.d.disk
  me : x'.me = x.me
  keep : w'.d.twin = false → ¬ Twin κ w'.s → Mirror κ H E Ends gt gp z (finL X n i job x wl) (finD w.d job y) w.s w.b →
    Mirror κ H E Ends gt gp z (finL X n i job x' wl') (finD w'.d job y') w'.s w'.b
variable {X : Drawn.State p} {i : ℕ} {job : Job} {q : Drawn.Proc p} {id : Identity} {wl : Drawn.Wallet p}
theorem Ran.refl {x w y} : Ran gt gp z H E Ends n X i job x wl w y x wl w y := ⟨fun h => h, fun h => h, rfl, rfl, fun _ _ m => m⟩
theorem Ran.trans {x w y x' wl' w' y' x'' wl'' w'' y''} (a : Ran gt gp z H E Ends n X i job x wl w y x' wl' w' y')
    (b : Ran gt gp z H E Ends n X i job x' wl' w' y' x'' wl'' w'' y'') : Ran gt gp z H E Ends n X i job x wl w y x'' wl'' w'' y'' :=
  ⟨fun h => b.twin (a.twin h), fun h => b.twinned (a.twinned h), b.disk.trans a.disk, b.me.trans a.me, fun t u m =>
    b.keep t u (a.keep (by cases e : w'.d.twin; rfl; rw [b.twin e] at t; cases t) (fun h => u (b.twinned h)) m)⟩
variable (X i c) in
/-- What stays of the game with drawn secrets in a delivery to party `i`. -/
def Beside (x : Member) (w : World p κ) : Prop :=
  x.me = i ∧ w.d.disk = X.disk.map fun k => (k.1, k.2.sharing.name, k.2.sharing.rho, k.2.sharing.t)
theorem Ran.step (hS : Steps) (hp : p.Ok) (hc : X.record = some c) (hq : X.procs[n]? = some q) {x x' wl' w w' y y' t t'} (b : Beside X i x w)
    (h : There gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) n x wl w y t) (e : Effects gt gp Ends n x x' t w w')
    (h' : There gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) n x' wl' w' y' t') (o : Onward x x')
    (hw : wl' = wl ∨ ∃ s, x.phase = .hello s) : Ran gt gp z H E Ends n X i job x wl w y x' wl' w' y' :=
  ⟨e.desk.2.2.2.2.1, twin_on h h' e o, e.desk.2.2.1, e.fixed.2.1, fun a u m =>
    hS p κ gt gp z H E Ends sign c X n i job q x x' wl wl' w w' y t y' t' hp hc hq b.1 b.2 m h e h' o hw a u⟩
theorem Effect.effects {x x' : Member} {l t w w'} (e : Effect gt gp Ends n { x with last := l } x' t w w') : Effects gt gp Ends n x x' t w w' :=
  ⟨e.desk, e.state, e.book, ⟨e.fixed.1, e.fixed.2.1, e.fixed.2.2.1, rfl, rfl, e.fixed.2.2.2.2.2⟩, e.first, e.disk, e.opened⟩
theorem Effect.bumped {x x' : Member} {l t w w'} (e : Effect gt gp Ends n { x with last := l } x' t w w') :
    Effects gt gp Ends n x { x' with seen := x'.seen + 1 } t w (w'.bump n) := by
  obtain ⟨d1, d2, d3, d4, d5, y', d6⟩ := e.desk
  refine ⟨⟨d1, d2, d3, d4, d5, { y' with seen := y'.seen + 1 }, ?_⟩, e.state, e.book,
    ⟨e.fixed.1, e.fixed.2.1, e.fixed.2.2.1, rfl, rfl, e.fixed.2.2.2.2.2⟩, e.first, e.disk, e.opened⟩
  simp only [World.bump, d6]
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_modify, List.getElem?_set]
  split_ifs <;> simp_all
variable (gt gp z H E Ends sign c l₀ n X i job) in
/-- The end of the frames on both sides. -/
def Ended (wl : Drawn.Wallet p) (x : Member) (w : World p κ) (y : Shade p) (L : Except Abort Bytes × Member) (a : Except Abort Bytes)
    (w' : World p κ) : Prop :=
  w'.R = w.R ∧ (w.Fits sign → Same wl L.1 a) ∧ Logged l₀ w' ∧ ∃ y' t',
    There gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) n L.2 wl w' y' t' ∧ Ran gt gp z H E Ends n X i job x wl w y L.2 wl w' y'
variable (gt gp z H E Ends sign c l₀ n X i job id) in
/-- The frames of a member that has dealt draw nothing. -/
def Loops (wl : Drawn.Wallet p) (f : ℕ) : Prop := ∀ b x last lastT (w : World p κ) y t,
  Here gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) l₀ n x wl w y t → Owns z id t → (∀ s, x.phase ≠ .hello s) → Halts x →
  Beside X i x w → b.length < 2 ^ 62 → (w.Fits sign → Same wl last lastT) →
  ∃ a w', Gives gt gp z H E sign (framesT κ wd H E Ends f n lastT b) w a w' ∧ Ended gt gp z H E Ends sign c l₀ n X i job wl x w y
    (Member.frames (Drawn.oracles κ (glued κ wd gt gp) c X.vault i wl sign) H E Ends (some id) f x last b) a w'
/-- After a message, the rest of the delivery. -/
theorem after_message (hS : Steps) (hp : p.Ok) (hc : X.record = some c) (hq : X.procs[n]? = some q) {f rest}
    (ih : Loops gt gp z H E Ends sign c l₀ n X i job id wl f) (hr : rest.length < 2 ^ 62) {x : Member} {l kind m w w' y t y' t' a left}
    (h : There gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) n x wl w y t) (own : Owns z id t) (halts : Halts x) (b : Beside X i x w)
    (hl : Member.handle (Drawn.oracles κ (glued κ wd gt gp) c X.vault i wl sign) H E Ends { x with last := l } (some id) kind m = left)
    (hR : w'.R = w.R) (same : w.Fits sign → Same wl (left.map (·.1)) a) (ok : a.isOk = left.isOk) {x'}
    (hx : x' = match left with | .ok y => y.2 | .error _ => { x with last := l }) (e : Effect gt gp Ends n { x with last := l } x' t w w')
    (h' : Here gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) l₀ n x' wl w' y' t') :
    ∃ a₂ w₂, Gives gt gp z H E sign (onT κ H E Ends f n rest a) w' a₂ w₂ ∧ Ended gt gp z H E Ends sign c l₀ n X i job wl x w y
      (onL H E Ends (Drawn.oracles κ (glued κ wd gt gp) c X.vault i wl sign) (some id) f { x with last := l } rest left) a₂ w₂ := by
  rcases left with e₁ | ⟨reply, x₁⟩ <;> rcases a with e₂ | reply' <;> try cases ok
  · subst hx
    exact ⟨_, w', .pure _, hR, same, h'.logged, y', t', h'.there, .step hS hp hc hq b h e.effects h'.there
      ⟨fun _ => rfl, fun s q => ⟨rfl, s, q⟩, fun _ _ _ => rfl, fun _ => rfl⟩ (.inl rfl)⟩
  · subst hx
    have r := Ran.step (job := job) hS hp hc hq b h e.bumped h'.bump.there
      ⟨handle_batch hl, fun s q => absurd q (handle_past hl s), fun r q d => absurd d (handle_vote hl q), (handle_halts hl halts).2⟩ (.inl rfl)
    obtain ⟨a₂, w₂, g, o₁, o₂, o₃, y₂, t₂, o₄, o₅⟩ := ih rest _ (pure reply) (pure reply') _ _ _ h'.bump
      (by unfold Owns at own ⊢; rwa [num_inj.1 (h'.base.me.1.symm.trans (e.fixed.2.1.trans h.base.me.1))]) (handle_past hl)
      (handle_halts hl halts).1 ⟨r.me.trans b.1, r.disk.trans b.2⟩ hr fun fit => same (hR.symm.trans fit)
    exact ⟨a₂, w₂, (Gives.modify _).bind g, o₁.trans hR, fun fit => o₂ (hR.trans fit), o₃, y₂, t₂, o₄, r.trans o₅⟩
theorem ended_attest (hAt : Attests) (hS : Steps) (hp : p.Ok) (hk : Sizes κ) (hc : X.record = some c) (hq : X.procs[n]? = some q) {x w y t}
    (h : Here gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) l₀ n x wl w y t) (own : Owns z id t) (bs : Beside X i x w) (m) :
    ∃ a w', Gives gt gp z H E sign (attestT κ wd y m) w a w' ∧ Ended gt gp z H E Ends sign c l₀ n X i job wl x w y
      (x.attest (Drawn.oracles κ (glued κ wd gt gp) c X.vault i wl sign) (some id) m, x) a w' := by
  obtain ⟨a, d', b', g, fit, hd, tw, e₁, e₂, log⟩ := hAt p κ gt gp z H E sign _ c _ l₀ n x wl w y t id m hp hk h own
  obtain ⟨sg, tw', rfl⟩ : ∃ sg tw, d' = { w.d with signed := sg, twin := tw } := ⟨_, _, hd⟩
  have h' : There gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) n x wl ⟨{ w.d with signed := sg, twin := tw' }, w.s, b', w.R⟩ y t :=
    ⟨{ h.ground with
        verify := fun j m σ => by simpa only [look, e₁] using h.ground.verify j m σ
        link := fun j hj l => by simpa only [look, e₂] using h.ground.link j hj l }, h.2, h.3, h.4, h.5, h.6, h.7⟩
  have e := Effect.refl (Ends := Ends) h
  refine ⟨a, _, g, rfl, fun f => ?_, fun q => (log q).imp fun _ k => ⟨k.1, keys_apart k.2.1 k.2.2⟩, y, t, h', .step hS hp hc hq bs h.there
    ⟨⟨rfl, rfl, rfl, rfl, tw, e.desk.2.2.2.2.2⟩, e.state, ⟨e₁, e₂⟩, e.fixed, e.first, .inl ⟨rfl, rfl, rfl⟩, e.opened⟩ h'
    ⟨fun _ => rfl, fun s q => ⟨rfl, s, q⟩, fun _ _ _ => rfl, fun _ => rfl⟩ (.inl rfl)⟩
  rw [fit f, bs.1]; dsimp only
  exact same_of_eq fun b q => by rw [attest_head q]; decide
theorem ended_here {x w y t L a} (h : Here gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) l₀ n x wl w y t) (s : w.Fits sign → Same wl L a) :
    Ended gt gp z H E Ends sign c l₀ n X i job wl x w y (L, x) a w := ⟨rfl, s, h.logged, y, t, h.there, .refl⟩
theorem follows_default {O : Oracles} {x w y t} {kind : ℕ} {l : Bool} {b : Bytes} (h : Here gt gp z H E sign v c c₀ l₀ n x wl w y t)
    (hx : (∃ s, x.phase = .hello s) ∧ kind ≠ 1 ∨ (∃ hd o g, x.phase = .dealt hd o g) ∧ kind ≠ 2 ∨
      (∃ o g m f tt, x.phase = .objected o g m f tt) ∧ kind ≠ 11 ∧ kind ≠ 12) :
    Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t (x.handle O H E Ends (some id) kind b) (handleT κ wd H E Ends y l kind b) := by
  obtain ⟨e, g⟩ := handle_default (O := O) (Ends := Ends) (me := some id) (l := l) (b := b) h hx
  rw [e]; exact ⟨_, w, g, fun _ => .inl rfl, rfl, .refl h, y, t, h⟩
theorem loops (hT : Tests) (hAd : Answered) (hA : Answers) (hR : Runs) (hAt : Attests) (hS : Steps) (hp : p.Ok) (hcd : CodedFor wd p) (hk : Sizes κ)
    (hc : X.record = some c) (hq : X.procs[n]? = some q) (f) : Loops gt gp z H E Ends sign c l₀ n X i job id wl f := by
  induction f using Nat.strong_induction_on with | _ f ih =>
  intro b x last lastT w y t h own past halts bs hb same
  rcases frame_cases (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (Ends := Ends) (sign := sign) h.shade h.shaded.same.1 f (some id) last lastT hb with
    ⟨l, r⟩ | ⟨l, r⟩ | ⟨m, l, r⟩ | ⟨f', rest, lt, hr, ⟨l, r⟩ | ⟨l', kind, m, hm, l, r⟩⟩ <;>
    rw [show Member.frames _ H E Ends (some id) f x last b = _ from l _]
  · exact ⟨_, w, ⟨r, rfl⟩, ended_here h same⟩
  · exact ⟨_, w, ⟨r, rfl⟩, ended_here h fun _ => .inl rfl⟩
  · obtain ⟨a, w', g, e⟩ := ended_attest (job := job) (Ends := Ends) hAt hS hp hk hc hq h own bs m
    exact ⟨a, w', ⟨r.trans g.1, g.2⟩, e⟩
  · obtain ⟨a, w', g, e⟩ := ih f' lt rest x last lastT w y t h own past halts bs hr same
    exact ⟨a, w', ⟨r.trans g.1, g.2⟩, e⟩
  have h₁ := h.last l'
  have fo : Follows gt gp z H E Ends sign X.vault c (recOf κ (seen κ gt gp) c) l₀ n { x with last := l' } wl w t
      (Member.handle (Drawn.oracles κ (glued κ wd gt gp) c X.vault x.me wl sign) H E Ends { x with last := l' } (some id) kind m)
      (handleT κ wd H E Ends y l' kind m) := by
    obtain ⟨ph, e⟩ : ∃ ph, x.phase = ph := ⟨_, rfl⟩
    rcases ph with s | ⟨hd, o, g⟩ | ⟨o, g, ms, fl, ts⟩ | r
    · exact absurd e (past s)
    · by_cases k : kind = 2
      · subst k; exact hT p κ gt gp z H E Ends sign _ c _ l₀ n _ wl w y t id m hp hcd hk h₁ own (by simp only [e]) hm
      · exact follows_default h₁ (.inr (.inl ⟨⟨_, _, _, e⟩, k⟩))
    · by_cases k : kind = 11
      · subst k; exact hA p κ gt gp z H E Ends sign _ c _ l₀ n _ wl w y t id m hp hcd hk h₁ own (by simp only [e]) hm
      by_cases k' : kind = 12
      · subst k'; exact hAd p κ gt gp z H E Ends sign _ c _ l₀ n _ wl w y t id m hp hcd hk h₁ own (by simp only [e]) hm
      · exact follows_default h₁ (.inr (.inr ⟨⟨_, _, _, _, _, e⟩, k, k'⟩))
    · exact hR kind p κ gt gp z H E Ends sign _ c _ l₀ n _ wl w y t id m hp hcd hk h₁ own (by simp only [e]) hm
  rw [show Drawn.oracles κ (glued κ wd gt gp) c X.vault x.me wl sign = Drawn.oracles κ (glued κ wd gt gp) c X.vault i wl sign by rw [bs.1]] at fo
  generalize hl : Member.handle _ H E Ends { x with last := l' } (some id) kind m = left at fo ⊢
  obtain ⟨a, w', g, sm, ok, e, y', t', h'⟩ := fo
  obtain ⟨a₂, w₂, g₂, en⟩ := after_message hS hp hc hq (ih f' lt) hr h.there own halts bs hl g.2 sm ok rfl e h'
  exact ⟨a₂, w₂, ⟨r.trans (g.bind g₂).1, (g.bind g₂).2⟩, en⟩

/-! ## A member that has not dealt -/
def redrawn (wl : Drawn.Wallet p) (k : Draws p) : Drawn.Wallet p := { wl with keys := k.1, coins := k.2.1, seed := k.2.2 }
theorem Here.wallet {x w y t s} (h : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) (e : x.phase = .hello s) (wl') :
    Here gt gp z H E sign v c c₀ l₀ n x wl' w y t :=
  ⟨h.1, h.2, h.3, h.4, h.5, by have := h.phased; unfold Phased at this ⊢; simp only [e] at this ⊢; exact this,
    ⟨h.shaded.who, h.shaded.same, by have := h.shaded.phase; simp only [e] at this ⊢; exact this⟩, h.noted⟩
theorem start_head {O : Oracles} {x : Member} {me s b y} (h : x.start O me s b = .ok y) : y.1.head? = some 1 := by
  unfold Member.start at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h
theorem law_of_all {α K : Type} [Fintype K] [Nonempty K] {P : PMF α} {f : K → α} (h : ∀ k, P = .pure (f k)) : P = (unif K).map f := by
  rw [PMF.map, show PMF.pure ∘ f = fun _ => P from funext fun k => (h k).symm, PMF.bind_const]
theorem greets (hD : Deals) (hT : Tests) (hAd : Answered) (hA : Answers) (hR : Runs) (hAt : Attests) (hS : Steps) (hp : p.Ok) (hcd : CodedFor wd p)
    (hk : Sizes κ) (hc : X.record = some c) (hq : X.procs[n]? = some q) {x last s y t} {w : World p κ}
    (h : Here gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) l₀ n x wl w y t) (own : Owns z id t) (e : x.phase = .hello s)
    (halts : Halts x) (bs : Beside X i x w) (quiet : ∀ a, last = .ok a → a.head? ≠ some 6) (f) : ∀ b : Bytes, b.length < 2 ^ 62 →
    ∃ out : Draws p → Except Abort Bytes × World p κ, lawT gt gp z H E sign (framesT κ wd H E Ends f n last b) w =
      (unif _).map (fun k => ((((out k).1, (out k).2.d), (out k).2.s), (out k).2.b)) ∧ ∀ k, Ended gt gp z H E Ends sign c l₀ n X i job (redrawn wl k) x w y
        (Member.frames (Drawn.oracles κ (glued κ wd gt gp) c X.vault i (redrawn wl k) sign) H E Ends (some id) f x last b) (out k).1 (out k).2 := by
  induction f using Nat.strong_induction_on with | _ f ih =>
  intro b hb
  have each {m : Tr p κ (Except Abort Bytes)} {L : Draws p → Except Abort Bytes × Member}
      (r : lawT gt gp z H E sign (framesT κ wd H E Ends f n last b) w = lawT gt gp z H E sign m w)
      (a : ∀ k, ∃ a w', Gives gt gp z H E sign m w a w' ∧ Ended gt gp z H E Ends sign c l₀ n X i job (redrawn wl k) x w y (L k) a w') :
      ∃ out : Draws p → Except Abort Bytes × World p κ, lawT gt gp z H E sign (framesT κ wd H E Ends f n last b) w =
        (unif _).map (fun k => ((((out k).1, (out k).2.d), (out k).2.s), (out k).2.b)) ∧
        ∀ k, Ended gt gp z H E Ends sign c l₀ n X i job (redrawn wl k) x w y (L k) (out k).1 (out k).2 := by
    choose a w' g en using a
    exact ⟨fun k => (a k, w' k), r.trans (law_of_all fun k => (g k).1), en⟩
  rcases frame_cases (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (Ends := Ends) (sign := sign) h.shade h.shaded.same.1 f (some id) last last hb with
    ⟨l, r⟩ | ⟨l, r⟩ | ⟨m, l, r⟩ | ⟨f', rest, lt, hr, ⟨l, r⟩ | ⟨l', kind, m, hm, l, r⟩⟩ <;>
    simp only [show ∀ O, Member.frames O H E Ends (some id) f x last b = _ from l]
  · exact each r fun k => ⟨_, w, .pure _, ended_here (h.wallet e _) fun _ => same_of_eq quiet⟩
  · exact each r fun k => ⟨_, w, .pure _, ended_here (h.wallet e _) fun _ => .inl rfl⟩
  · exact each r fun k => ended_attest hAt hS hp hk hc hq (h.wallet e _) own bs m
  · rw [r]; exact ih f' lt rest hr
  have h₁ := h.last l'
  have lp k := loops (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (Ends := Ends) (sign := sign) (l₀ := l₀) (i := i) (job := job) (id := id)
    (wl := redrawn wl k) hT hAd hA hR hAt hS hp hcd hk hc hq f'
  by_cases k1 : kind = 1
  swap
  · refine each r fun k => ?_
    have fo := follows_default (O := Drawn.oracles κ (glued κ wd gt gp) c X.vault i (redrawn wl k) sign) (Ends := Ends) (id := id) (l := l') (b := m)
      (h₁.wallet e (redrawn wl k)) (.inl ⟨⟨s, e⟩, k1⟩)
    generalize hl : Member.handle _ H E Ends { x with last := l' } (some id) kind m = left at fo ⊢
    obtain ⟨a, w', g, sm, ok, ef, y', t', h'⟩ := fo
    obtain ⟨a₂, w₂, g₂, en⟩ := after_message hS hp hc hq (lp k) hr (h.wallet e _).there own halts bs hl g.2 sm ok rfl ef h'
    exact ⟨a₂, w₂, g.bind g₂, en⟩
  subst k1
  have hl (k) : Member.handle (Drawn.oracles κ (glued κ wd gt gp) c X.vault i (redrawn wl k) sign) H E Ends { x with last := l' } (some id) 1 m =
      Member.start (Drawn.oracles κ (glued κ wd gt gp) c X.vault x.me (redrawn wl k) sign) { x with last := l' } (some id) s m := by
    rw [bs.1]; simp only [Member.handle, e]
  rcases hD p κ gt gp z H E Ends sign _ c _ l₀ n _ wl w y t id m s hp hcd hk h₁ own e hm with ⟨ab, le, g⟩ | ⟨reply, out, law, fa⟩
  · refine each r fun k => ?_
    have hl' := (hl k).trans (le k)
    obtain ⟨a₂, w₂, g₂, en⟩ := after_message hS hp hc hq (lp k) hr (h.wallet e _).there own halts bs hl' rfl (a := .error ab)
      (fun _ => .inl rfl) rfl rfl (.refl h₁) (h₁.wallet e _)
    exact ⟨a₂, w₂, g.bind g₂, hl' ▸ en⟩
  have next (k) : ∃ a₂ w₂, Gives gt gp z H E sign (onT κ H E Ends f' n rest (.ok (reply k))) (out k).2.2 a₂ w₂ ∧
      Ended gt gp z H E Ends sign c l₀ n X i job (redrawn wl k) x w y (onL H E Ends (Drawn.oracles κ (glued κ wd gt gp) c X.vault i (redrawn wl k) sign)
        (some id) f' { x with last := l' } rest (Member.handle (Drawn.oracles κ (glued κ wd gt gp) c X.vault i (redrawn wl k) sign) H E Ends
          { x with last := l' } (some id) 1 m)) a₂ w₂ := by
    obtain ⟨le, fit, hR', ef, y', t', h'⟩ := fa k
    have hl' := (hl k).trans le
    rw [hl']
    exact after_message hS hp hc hq (lp k) hr (h.wallet e _).there own halts bs hl' hR' (fun f => by
      rw [fit f]; exact same_of_eq fun b q => by cases q; rw [start_head le]; decide) rfl rfl ef h'
  choose a₂ w₂ g₂ en using next
  refine ⟨fun k => (a₂ k, w₂ k), ?_, en⟩
  rw [r, lawT_bind, law, PMF.bind_map, PMF.map]
  refine congrArg _ (funext fun k => ?_)
  have := (g₂ k).1
  rwa [show (out k).2.2 = ⟨(out k).2.2.d, (out k).2.2.s, (out k).2.2.b, w.R⟩ by rw [← (fa k).2.2.1]] at this

/-! ## The end of a delivery -/
variable (κ) in
def tailT (n : ℕ) (job : Job) (r : Except Abort Bytes) : Tr p κ (Except Abort Bytes) := do
  let y ← (match r with
    | .error .tooFew | .error .notApproved => (fun s => pure (13 :: word ((s.shades[n]?.map (·.seen)).getD 0))) <$> get
    | y => pure y : Tr p κ _)
  let s ← get
  let some x := s.shades[n]? | pure y
  setShade κ { x with stored := none, job }
  match x.stored with
  | some (name, rho, t, cert) => if (s.disk.find? (·.1 = x.me)).isSome then pure y else do
      modify fun s => { s with disk := s.disk ++ [(x.me, name, rho, t)] }
      pure (pure cert)
  | none => pure y
theorem deliverT_eq {w : World p κ} {y} (hy : w.d.shades[n]? = some y) (b) : lawT gt gp z H E sign (deliverT κ wd H E Ends n b) w =
    lawT gt gp z H E sign (framesT κ wd H E Ends b.length n (if b = [] then pure (9 :: word y.seen) else throw .outOfTurn) b >>= tailT κ n y.job) w := by
  have get' (f : Desk p → Tr p κ (Except Abort Bytes)) : lawT gt gp z H E sign (get >>= f) w = lawT gt gp z H E sign (f w.d) w := rfl
  unfold deliverT; rw [get']; simp only [hy]; rfl
/-- A lack of tags or of approval gives the count of messages. -/
def counted (L : Except Abort Bytes × Member) : Except Abort Bytes × Member := match L with
  | (.error .tooFew, y) | (.error .notApproved, y) => (pure (13 :: word y.seen), y)
  | y => y
theorem counted_snd (L) : (counted L).2 = L.2 := by unfold counted; split <;> rfl
theorem tail_gives {x w y t} (h : There gt gp z H E sign v c c₀ n x wl w y t) (bs : Beside X i x w) (L a) :
    ∃ a', Gives gt gp z H E sign (tailT κ n job a) w a' { w with d := finD w.d job y } ∧
      (w.Fits sign → Same wl L a → replyL X i wl (counted (L, x)) = a') := by
  obtain ⟨a₁, g₁, e₁⟩ : ∃ a₁, Gives gt gp z H E sign (match a with
      | .error .tooFew | .error .notApproved => (fun s => pure (13 :: word ((s.shades[n]?.map (·.seen)).getD 0))) <$> get
      | y => pure y : Tr p κ (Except Abort Bytes)) w a₁ w ∧ (Same wl L a →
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
  have held : (w.d.disk.find? (·.1 = y.me)).isSome = ((X.disk.find? (·.1 = i)).map (·.2)).isSome := by
    rw [bs.2, List.find?_map, h.shaded.who.2.1, bs.1, Option.isSome_map, Option.isSome_map]; rfl
  have st := h.shaded.same.2.2
  unfold tailT replyL Member.takeShare
  rw [counted_snd, ← held]
  rcases ey : y.stored with _ | ⟨name, rho, u, cert⟩ <;> rw [ey] at st
  · obtain ex : x.stored = none := by simpa using st.1.symm
    refine ⟨a₁, g₁.bind (Gives.get.bind ?_), fun _ s => by simp only [ex, ite_self, Option.elim]; exact e₁ s⟩
    simp only [h.shade, ey]
    refine (Gives.setShade _).bind (by convert Gives.pure a₁ using 2; simp [finD, ey])
  by_cases hh : (w.d.disk.find? (·.1 = y.me)).isSome
  · refine ⟨a₁, g₁.bind (Gives.get.bind ?_), fun _ s => by simp only [hh, if_true, Option.elim]; exact e₁ s⟩
    simp only [h.shade, ey, hh, if_true]
    refine (Gives.setShade _).bind (by convert Gives.pure a₁ using 2; simp [finD, hh])
  · refine ⟨pure cert, g₁.bind (Gives.get.bind ?_), fun f _ => ?_⟩
    · simp only [h.shade, ey, hh]
      refine (Gives.setShade _).bind ((Gives.modify _).bind (by convert Gives.pure (pure cert) using 2; simp [finD, hh, ey]))
    · have := st.2 f
      rcases ex : x.stored with _ | σ <;> rw [ex] at this
      · cases this
      · simp only [hh]; cases this; rfl
theorem Here.calls {x wl w y t} (h : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) (k : ℕ) :
    Here gt gp z H E sign v c c₀ l₀ n { x with calls := k } wl w y t := by
  refine ⟨h.1, h.2, h.3, h.4, { h.base with }, ?_, { h.shaded with }, { h.noted with }⟩
  have := h.phased
  unfold Phased at this ⊢; dsimp only
  split <;> rename_i e <;> simp only [e] at this
  · exact this
  · obtain ⟨B, u, r⟩ := this; exact ⟨B, { u with }, r⟩
  · obtain ⟨B, hd, u, r⟩ := this; exact ⟨B, hd, { u with }, r⟩
  · obtain ⟨B, D, u, r⟩ := this; exact ⟨B, D, { u with }, { r with }⟩
theorem det_of (hD : Deals) (hT : Tests) (hAd : Answered) (hA : Answers) (hR : Runs) (hAt : Attests) (hS : Steps) : Det := by
  intro p κ gt gp z H E Ends ids X w n b q sign hp hcd hk root m sg hq hb
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun e => by simp [m.empty e] at hq
  obtain ⟨y, hy, t, ht, yn, pm⟩ := m.each n c hc q hq
  obtain ⟨i, job, x₀, wl⟩ := q
  have st : x₀.stored = none := pm.fresh.1
  have sy : y.stored = none := by simpa [st] using pm.shaded.same.2.2.1
  have me : x₀.me = i := pm.party.2.2.2
  have h₀ : Here gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) w.b.signed n x₀ wl w y t :=
    ⟨m.ground (fun e => by simp [e] at hq) c hc, ⟨m.record.1.trans hc, (m.typed c hc).1⟩, hy, ht, pm.base, me ▸ pm.phased sign,
      ⟨yn ▸ pm.shaded.who, ⟨pm.shaded.same.1, pm.shaded.same.2.1, pm.shaded.same.2.2.1, fun _ => by simp [st, sy]⟩, pm.shaded.phase⟩,
      ⟨by simp [sg], by simp [sg], [], rfl, by simp [sg]⟩⟩
  have bs : Beside X i x₀ w := ⟨me, m.disk⟩
  let id : Identity := { identity p κ ids i [] with coins := [], fresh := [] }
  have own : Owns z id t := by
    have := (sk_eq root t.party []).1
    rwa [← pm.base.me.1, show x₀.me = i from me] at this
  let x : Member := { x₀ with calls := (x₀.calls + 1) % 2 ^ 64 }
  have h : Here gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) w.b.signed n x wl w y t := h₀.calls _
  have halts : Halts x := fun s => by simp [x, st] at s
  have m₀ : Mirror κ H E Ends gt gp z (finL X n i job x₀ wl) (finD w.d job y) w.s w.b := by
    have e₁ : finL X n i job x₀ wl = X := by
      have : ({ x₀ with stored := none } : Member) = x₀ := by rw [← st]
      simp [finL, Member.takeShare, st, this, set_self hq]
    have e₂ : finD w.d job y = w.d := by
      have : ({ y with stored := none, job } : Shade p) = y := by rw [← sy, ← show y.job = job from pm.job.1]
      unfold finD; rw [this, yn, set_self hy, sy]; simp
    rwa [e₁, e₂]
  let last : Except Abort Bytes := if b = [] then pure (9 :: word x₀.seen) else throw .outOfTurn
  have quiet (a) (e : last = .ok a) : a.head? ≠ some 6 := by
    simp only [last] at e; split at e <;> cases e; exact fun q => absurd (Option.some.inj q) (by decide)
  obtain ⟨out, law, en⟩ : ∃ out : Draws p → Except Abort Bytes × World p κ, lawT gt gp z H E sign (framesT κ wd H E Ends b.length n last b) w =
      (unif _).map (fun k => ((((out k).1, (out k).2.d), (out k).2.s), (out k).2.b)) ∧ ∀ k,
      Ran gt gp z H E Ends n X i job x₀ wl w y x (walletOf ⟨i, job, x₀, wl⟩ k) w y ∧
      Ended gt gp z H E Ends sign c w.b.signed n X i job (walletOf ⟨i, job, x₀, wl⟩ k) x w y (Member.frames (Drawn.oracles κ (glued κ wd gt gp) c
        X.vault i (walletOf ⟨i, job, x₀, wl⟩ k) sign) H E Ends (some id) b.length x last b) (out k).1 (out k).2 := by
    have on : Onward x₀ x := ⟨fun _ => rfl, fun s q => ⟨rfl, s, q⟩, fun _ _ _ => rfl, fun _ => rfl⟩
    by_cases e : ∃ s, x₀.phase = .hello s
    · obtain ⟨s, e⟩ := e
      have wo (k) : walletOf ⟨i, job, x₀, wl⟩ k = redrawn wl k := by simp only [walletOf, e]; rfl
      obtain ⟨out, law, en⟩ := greets (job := job) hD hT hAd hA hR hAt hS hp hcd hk hc hq h own e halts bs quiet b.length b hb
      exact ⟨out, law, fun k => wo k ▸ ⟨.step hS hp hc hq bs h₀.there (Effect.refl h) (h.wallet e _).there on (.inr ⟨s, e⟩), en k⟩⟩
    · have wo (k) : walletOf ⟨i, job, x₀, wl⟩ k = wl := by
        unfold walletOf; split; exacts [absurd ⟨_, ‹_›⟩ e, rfl]
      obtain ⟨a, w', g, en⟩ := loops (job := job) hT hAd hA hR hAt hS hp hcd hk hc hq b.length b x last last w y t h own (fun s q => e ⟨s, q⟩)
        halts bs hb fun _ => same_of_eq quiet
      exact ⟨fun _ => (a, w'), law_of_all fun _ => g.1, fun k => (wo k).symm ▸ ⟨.step hS hp hc hq bs h₀.there (Effect.refl h) h.there on (.inl rfl), en⟩⟩
  have tail (k) : ∃ a' y', Gives gt gp z H E sign (tailT κ n job (out k).1) (out k).2 a' { (out k).2 with d := finD (out k).2.d job y' } ∧
      ((out k).2.d.twin = false → w.Fits sign → ¬ Twin κ (out k).2.s →
        let L := deliverL κ H E Ends (glued κ wd gt gp) ids X n ⟨i, job, x₀, wl⟩ b k sign
        L.1 = a' ∧ Mirror κ H E Ends gt gp z L.2 (finD (out k).2.d job y') (out k).2.s (out k).2.b) := by
    obtain ⟨r₀, eR, same, -, y', t', th, r⟩ := en k
    obtain ⟨a', g, rep⟩ := tail_gives (job := job) th ⟨r.me.trans me, r.disk.trans m.disk⟩ _ (out k).1
    refine ⟨a', y', g, fun tw fit nt => ?_⟩
    have who : x₀.task.who = c := pm.base.task.1
    simp only [deliverL, who]
    exact ⟨rep (eR.trans fit) (same fit), (congrArg (fun u => Mirror κ H E Ends gt gp z (finL X n i job u _) _ _ _) (counted_snd _)).mpr
      ((r₀.trans r).keep tw nt m₀)⟩
  choose a' y' g fin using tail
  refine ⟨fun k => (a' k, { (out k).2 with d := finD (out k).2.d job (y' k) }), ?_, fun k tw => ⟨(en k).2.2.2.1 tw, fin k tw⟩⟩
  rw [deliverT_eq hy, h₀.shaded.same.1, lawT_bind, law, PMF.bind_map, PMF.map, show y.job = job from pm.job.1]
  refine congrArg _ (funext fun k => ?_)
  have := (g k).1
  rwa [show (out k).2 = ⟨(out k).2.d, (out k).2.s, (out k).2.b, w.R⟩ by rw [← (en k).2.1]] at this
end Gyre.Party.Bridge
