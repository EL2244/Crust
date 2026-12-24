import Refine.GraupelKeygen.Proof.Program.Lines
/-! # Steps that open nothing, and the masks of squares -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
variable {R : Prog.Run} {p p' p'' : program.Program} {ls ms ms' : List Line} {l : Line} {h c d d' n : ℕ}
  {u v r r' : program.Wires} {X Y : ℕ → Val} {a b : ℕ → ℕ}
variable {m : gadgets.Masks} {used : ℕ} {C : gadgets.Comparisons} {xs : List (List (Val × Val))} {rdy : Prop} {t : gadgets.Trits}
theorem MasksAt.mono (a : MasksAt p m used) (e : Later R p p') : MasksAt p' m used := ⟨a.1.mono e, a.2⟩
theorem TritsAre.mono (a : TritsAre R p t) (e : Later R p p') : TritsAre R p' t := ⟨a.a.mono e, a.squares.mono e, a.cubes.mono e⟩
theorem SegsAre.mono {l x} (a : SegsAre R p l x rdy) (e : Later R p p') : SegsAre R p' l x rdy :=
  ⟨a.1, fun j hj => ⟨⟨(a.2 j hj).1.1.mono e, fun r => e.rdy _ (a.2 j hj).1.1.1 ((a.2 j hj).1.2 r)⟩, fun h =>
    ⟨((a.2 j hj).2 h).1.mono e, fun r => e.rdy _ ((a.2 j hj).2 h).1.1 (((a.2 j hj).2 h).2 r)⟩⟩⟩
theorem SegsAre.weaken {l x} (a : SegsAre R p l x rdy) : SegsAre R p l x False :=
  ⟨a.1, fun j hj => ⟨⟨(a.2 j hj).1.1, nofun⟩, fun h => ⟨((a.2 j hj).2 h).1, nofun⟩⟩⟩
theorem CmpsAre.mono (a : CmpsAre R p C xs rdy) (e : Later R p p') : CmpsAre R p' C xs rdy := List.Forall₂.imp (fun _ _ b => b.mono e) a
theorem CmpsAre.ready (a : CmpsAre R p C xs rdy) (w : p.waiting.val = []) : CmpsAre R p C xs True := List.Forall₂.imp (fun _ _ b =>
  ⟨b.1, fun j hj => ⟨⟨(b.2 j hj).1.1, fun _ => rdy_of_none w _⟩, fun h => ⟨((b.2 j hj).2 h).1, fun _ => rdy_of_none w _⟩⟩⟩) a
theorem CmpsAre.weaken (a : CmpsAre R p C xs rdy) : CmpsAre R p C xs False := List.Forall₂.imp (fun _ _ b => b.weaken) a
theorem CmpsAre.len (a : CmpsAre R p C xs rdy) : C.lists.val.length = xs.length := List.Forall₂.length_eq a
theorem CmpsAre.get (a : CmpsAre R p C xs rdy) {i : ℕ} {x} (hi : xs[i]? = some x) :
    i < C.lists.val.length ∧ SegsAre R p C.lists.val[i]!.val x rdy := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  have len := a.len
  exact ⟨len ▸ lt, getElem!_pos C.lists.val i (len ▸ lt) ▸ List.Forall₂.get a (len ▸ lt) lt⟩
theorem Each.mono {w len} {Z : ℕ → ℕ → Val} (a : Each R p w n len Z) (e : Later R p p') : Each R p' w n len Z :=
  ⟨a.1, fun k hk => (a.2 k hk).mono e⟩
theorem join_length (V l) : ∀ (i : ℕ) (x : List (Val × Val)), (join V l i x).length = (x.length + 1) / 2
  | _, [] => by simp [join]
  | _, [_] => by simp [join]
  | i, _ :: _ :: x => by rw [join, List.length_cons, join_length V l (i + 2) x]; simp only [List.length_cons]; omega
theorem segments_length (V l c) {x : List (Val × Val)} (hx : x.length = 22) {r : ℕ} (hr : r ≤ 5) :
    (segments V l c x r).length = joins r + 1 := by
  induction r with
  | zero => exact hx
  | succ r ih =>
    rw [segments, join_length, ih (by omega)]
    obtain rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    all_goals rfl

namespace Gad
theorem quiet_then (q : Quiet R p p' c) (q' : Quiet R p' p'' d) (h : c + d ≤ d') : Quiet R p p'' d' :=
  (q.trans q').weaken h (by simp)
theorem quiet_le (q : Quiet R p p' c) (h : c ≤ d) : Quiet R p p' d := q.weaken h subset_rfl
theorem quiet_room (q : Quiet R p p' c) (room : Room p d') (h : c + d ≤ d') : Room p' d := by
  have := q.size; unfold Room at *; omega
theorem room_le (room : Room p d') (h : d ≤ d') : Room p d := by unfold Room at *; omega
theorem goOf {c'} (e : Later R p p') (s : St R p' (ls ++ ms) h c') (hc : c' ≤ c + d) : Go R p p' ls ms h c d := ⟨e, s.weaken hc⟩
theorem goOf0 {c'} (e : Later R p p') (s : St R p' ls h c') (hc : c' ≤ c + d) : Go R p p' ls [] h c d :=
  goOf e (by simpa using s) hc
/-- The list holds n wires, which denote X. If rdy, none waits. -/
def Denote (R : Prog.Run) (p : program.Program) (l : List U32) (n : ℕ) (X : ℕ → Val) (rdy : Prop) : Prop :=
  l.length = n ∧ ∀ i < n, Is R p l[i]! (X i) ∧ (rdy → Rdy p l[i]!.val)
theorem Denote.nil : Denote R p [] 0 X rdy := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Denote.push {l w} (a : Denote R p l n X rdy) (hw : Is R p w (X n) ∧ (rdy → Rdy p w.val)) :
    Denote R p (l ++ [w]) (n + 1) X rdy := by
  refine ⟨by simp [a.1], fun i hi => ?_⟩
  by_cases e : i = n
  · subst e
    rw [show (l ++ [w])[i]! = w by rw [← a.1]; simp]; exact hw
  · rw [prefix_get (List.prefix_append l [w]) (by rw [a.1]; omega)]; exact a.2 i (by omega)
theorem Denote.mono {l} (a : Denote R p l n X rdy) (e : Later R p p') : Denote R p' l n X rdy :=
  ⟨a.1, fun i hi => ⟨(a.2 i hi).1.mono e, fun r => e.rdy _ (a.2 i hi).1.1 ((a.2 i hi).2 r)⟩⟩
theorem unit_eq (e : oneAt p = Layout.one) : Prog.unit p = unit := by rw [Prog.unit, e]; rfl
variable [graupel_keygen.Ext]
theorem h_at (g : Formed R p) (a : Has R p u n X) {i : Usize} (hi : i.val < n) :
    p.at u i ⦃ w => Is R p w (X i) ∧ (Rdys p u → Rdy p w.val) ⦄ :=
  spec_mono (at_spec g a.valid (a.len ▸ hi)) fun w ⟨e, lt⟩ => ⟨⟨lt, e ▸ a.den i hi⟩, fun r => e ▸ r i (a.len ▸ hi)⟩
theorem h_slice (g : Formed R p) (a : Has R p u n X) {s e : Usize} (hs : s.val ≤ e.val) (he : e.val ≤ n) :
    u.slice s e ⦃ r => Has R p r (e.val - s.val) (fun i => X (s.val + i)) ∧ (Rdys p u → Rdys p r) ⦄ :=
  spec_mono (slice_spec g a.valid hs (a.len ▸ he)) fun r ⟨b, _⟩ => ⟨b.has fun i hi => a.den _ (by omega), fun y i hi => by
    rw [b.len] at hi; rw [b.wire i hi]; exact y _ (by rw [a.len]; omega)⟩
theorem h_list (g : Good R p) {l : Slice U32} (w : Denote R p l.val n X rdy) (room : Room p (n + 1)) :
    p.list l ⦃ y => Quiet R p y.2 (n + 1) ∧ Has R y.2 y.1 n X ∧ (rdy → Rdys y.2 y.1) ⦄ := by
  refine spec_mono (list_spec g (fun a ha => ?_) (w.1 ▸ room)) fun y ⟨q, b⟩ => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := (w.2 i (w.1 ▸ hi)).1.1
    rwa [getElem!_pos l.val i hi] at this
  rw [w.1] at q b
  have w' := w.mono q.toLater
  exact ⟨q, b.has fun i hi => (w'.2 i hi).1.2, fun r i hi => by
    rw [b.len] at hi; rw [b.wire i hi]; exact (w'.2 i hi).2 r⟩
end Gad

variable [graupel_keygen.Ext]
theorem take_spec (g : Formed R p) (a : MasksAt p m used) {k : Usize} (hk : used + k.val ≤ 183945) :
    m.take k ⦃ y => At p y.1 k.val (fun i => free (163464 + used + i)) ∧ MasksAt p y.2 (used + k.val) ⦄ := by
  have len := a.1.len
  have u := a.2
  have : m.slots.len.val < 2 ^ 32 := by scalar_tac
  unfold gadgets.Masks.take
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine spec_bind (slice_spec g a.1.valid (by omega) (by omega)) fun w ⟨b, _⟩ => (spec_ok _).2 ⟨?_, a.1, by simpa [u] using hi⟩
  rw [show i.val - j.val = k.val by omega] at b
  exact b.congr fun t ht => by rw [a.1.wire _ (by omega)]; congr 1; omega
theorem result_spec (a : CmpsAre R p C xs rdy) {i : Usize} {x} (hi : xs[i.val]? = some x) (hx : x.length = 1) :
    C.result i ⦃ w => Is R p w (less x) ∧ (rdy → Rdy p w.val) ⦄ := by
  obtain ⟨lt, b⟩ := a.get hi
  have len : C.lists.val[i.val]!.val.length = 1 := b.1.trans hx
  unfold gadgets.Comparisons.result
  refine spec_bind (vec_read _ lt) fun v e => ?_
  subst e
  simp only [massert, show alloc.vec.Vec.len C.lists.val[i.val]! = 1#usize by scalar_tac, ↓reduceIte, bind_tc_ok]
  refine spec_bind (vec_read _ lt) fun v e => ?_
  subst e
  refine spec_bind (vec_read _ (by rw [len]; decide)) fun s e => (spec_ok _).2 ?_
  subst e
  have := (b.2 0 (by omega)).1
  rwa [show x.getD 0 0 = x.headD 0 by cases x <;> rfl] at this
end Refine.GraupelKeygen.Program
