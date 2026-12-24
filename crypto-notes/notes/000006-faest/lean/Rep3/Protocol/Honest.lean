import Rep3.Protocol.Value
import Rep3.Protocol.Along
import Rep3.Protocol.Coins
/-! Three honest parties in step. Their run is a completed run without errors, whichever party is called corrupt. -/
namespace Faest.Rep3.Three
namespace Val
open Paths

structure Ring where
  C : Choice
  P : Program
  B : Nat
  valid : C.Valid P B
  opened : Bits
  σ : Party → Stream
  input : Party → Bits

namespace Ring
variable (R : Ring)

def path : List Op := R.C.path R.P.inputs R.opened
abbrev op (r : Nat) : Op := opAt R.path r
def blocks (j : Party) : Nat → Use → Bits := block R.path j (R.σ j)

def share : Nat → Party → Share
  | 0, _ => {}
  | r + 1, j =>
    let me (i : Party) := Nw.meAt R.C.settings.fixed R.path R.σ (R.input i) i r (share r i, share r (i + 1))
    ((me j).update (R.op r) ((me (j + 2)).toNext (R.op r)) ((me (j + 1)).toPrev (R.op r))).1

def hand (r : Nat) (j : Party) : Hand := ⟨R.share r j, j, R.C.settings.fixed, R.blocks j r⟩
def me (r : Nat) (i : Party) : Me := ⟨R.hand r i, R.hand r (i + 1), R.input i⟩
def fromPrev (r : Nat) (i : Party) : Bits := (R.me r (i + 2)).toNext (R.op r)
def fromNext (r : Nat) (i : Party) : Bits := (R.me r (i + 1)).toPrev (R.op r)
def value (r : Nat) (i : Party) : Bits := (R.me r i).value (R.op r) (R.fromPrev r i) (R.fromNext r i)
def drawn (r : Nat) : Bits := R.blocks 0 r .main ⊻ R.blocks 1 r .main ⊻ R.blocks 2 r .main

@[simp] theorem hand_j (r j) : (R.hand r j).j = j := rfl
@[simp] theorem hand_drawn (r j) : (R.hand r j).drawn = R.blocks j r := rfl
theorem sized (r i) : (R.me r i).Sized (R.op r) := Nw.meAt_sized R.valid R.opened _ R.σ _ i r (_, _)
theorem length_secret (r j i) : ((R.hand r j).secret i (R.op r)).length = ((R.op r).shows i).getD 0 := (R.sized r j).own.secret i

theorem rotate (f : Party → Bits) (c) : f c ⊻ f (c + 1) ⊻ f (c + 2) = f 0 ⊻ f 1 ⊻ f 2 := by
  have turn (a b c : Bits) : b ⊻ c ⊻ a = a ⊻ b ⊻ c := by ac_rfl
  rcases party_cases 0 c with rfl | rfl | rfl
  · rfl
  · exact turn (f 0) (f 1) (f 2)
  · exact (turn (f 2) (f 0) (f 1)).symm

theorem value_toss {r p s} (e : R.op r = .toss p s) (i) : R.value r i = R.drawn r := by
  have l := e ▸ R.length_secret r (i + 2) i
  simp only [value, fromPrev, e, Me.value, Me.toNext, me, Me.i, hand_j, p21, List.take_left' l]
  exact rotate (R.blocks · r .main) i

theorem update (r i) : (R.me r i).update (R.op r) (R.fromPrev r i) (R.fromNext r i) = (R.share (r + 1) i, R.share (r + 1) (i + 1)) := by
  refine Prod.ext rfl ?_
  show (R.hand r (i + 1)).update (R.fromNext r i) (R.value r i) (R.op r) = (R.hand r (i + 1)).update (R.fromNext r i) (R.value r (i + 1)) (R.op r)
  cases e : R.op r with
  | toss p s => rw [R.value_toss e, R.value_toss e]
  | layer ps sh =>
    suffices R.value r i = R.value r (i + 1) by rw [this]
    simp only [value, fromPrev, fromNext, e, Me.value, Me.toNext, p11, p12]; ac_rfl
  | _ => simp only [Hand.update]

def full (c : Party) : Full :=
  ⟨c, R.C.settings.fixed, R.path, R.blocks, R.input,
    fun i r => if i = c + 2 then (R.me r c).toPrev (R.op r) else if i = c + 1 then (R.me r c).toNext (R.op r) else [], (R.opened, [])⟩

@[simp] theorem full_c (c) : (R.full c).c = c := rfl
@[simp] theorem full_op (c r) : (R.full c).op r = R.op r := rfl
theorem gotLeft (c r) : (R.full c).got (c + 2) r = (R.me r c).toPrev (R.op r) := ite_eq_left rfl
theorem gotRight (c r) : (R.full c).got (c + 1) r = (R.me r c).toNext (R.op r) := (ite_eq_right (ne12 c)).trans (ite_eq_left rfl)

theorem good (c) : (R.full c).Good R.C R.P R.B := by
  refine ⟨R.valid, rfl, fun _ _ _ => length_block .., fun i r => ?_⟩
  rw [full_c, full_op]
  rcases party_cases c i with h | h | h <;> rw [h]
  · rw [Len.size_self]; simp [full]
  · rw [gotRight, Len.size_next]; exact (R.sized r c).toNext
  · rw [gotLeft, Len.size_prev]; exact (R.sized r c).toPrev

theorem toPrev_input (a b : Hand) (x y) {op} (h : ∀ s, op ≠ .input s) : Me.toPrev ⟨a, b, x⟩ op = Me.toPrev ⟨a, b, y⟩ op := by
  cases op <;> first | exact absurd rfl (h _) | simp only [Me.toPrev, Me.i, Me.operand, Me.shares] <;> rfl

theorem toNext_input (a b : Hand) (x y op) : Me.toNext ⟨a, b, x⟩ op = Me.toNext ⟨a, b, y⟩ op := by
  cases op <;> simp only [Me.toNext, Me.i] <;> rw [toPrev_input a b x y (by simp)]

theorem parties (c r) : (R.full c).left r = R.me r (c + 2) ∧ (R.full c).right r = R.me r (c + 1) := by
  have of (r) (h : (R.full c).shares r = ((R.share r (c + 2), R.share r c), (R.share r (c + 1), R.share r (c + 2)))) :
      (R.full c).left r = R.me r (c + 2) ∧ (R.full c).right r = R.me r (c + 1) := by
    rw [Full.left, Full.right, h, me, me, p21, p11]; exact ⟨rfl, rfl⟩
  induction r with
  | zero => exact of _ rfl
  | succ r ih =>
    refine of _ ?_
    have a := R.update r (c + 2)
    have b := R.update r (c + 1)
    simp only [fromPrev, fromNext, p11, p12, p21, p22] at a b
    have n : Me.toNext ⟨(R.me r (c + 2)).nxt, (R.me r (c + 1)).own, []⟩ (R.op r) = (R.me r c).toNext (R.op r) := by
      simp only [me, p21]; exact toNext_input ..
    simp only [Full.left, Full.right] at ih
    simp only [Full.shares, ih.1, ih.2, full_c, full_op, gotLeft, gotRight, n, ite_self, a, b]

theorem h0 (c r) : s0 (R.full c) r = R.hand r c := by rw [s0, (R.parties c r).1, me, p21]
theorem h1 (c r) : s1 (R.full c) r = R.hand r (c + 1) := by rw [s1, (R.parties c r).2, me]
theorem h2 (c r) : s2 (R.full c) r = R.hand r (c + 2) := by rw [s2, (R.parties c r).1, me]

theorem agreed (c r) : (R.full c).agreed r = true := agreed_iff.2 fun s _ ps sh (e : R.op s = _) => by
  simp only [full_c, gotLeft, gotRight, e, Me.toNext]

theorem errors (c) {r} (h : ∀ s, R.op r ≠ .input s) : ∃ w : Bits, (R.full c).errors r = w ⊻ w := ⟨(R.me r c).toPrev (R.op r), by
  rw [Full.errors, nominal_eq, h0, h1, full_c, gotLeft, full_op, toPrev_input _ _ [] (R.input c) h, me]⟩

theorem clean (c r) : (R.full c).Clean r := fun s ps sh _ (e : R.op s = _) p _ => by
  obtain ⟨w, h⟩ := R.errors c (r := s) (by simp [e])
  rw [h, unpack_xor rfl, K.add_self]

theorem slips (c r) : ((R.full c).slips r).2 = fun _ => 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Full.slips]
    cases e : R.op r with
    | load ps =>
      simp only [full_op, e, slips_clean (R.clean c r)]; funext x
      split
      · rename_i t; cases ps[t]? <;> rfl
      · rfl
    | reshare p k =>
      obtain ⟨w, h⟩ := R.errors c (r := r) (by simp [e])
      simp only [full_op, e, ih, h, element_xor rfl, K.add_self, ite_self]; funext x; split <;> rfl
    | _ => simpa only [full_op, e] using ih

theorem inputs (c) : (R.full c).inputs R.P = fun i => ofBits _ (R.input i) := funext fun i => by
  unfold Full.inputs
  split
  · rename_i h
    have e : R.op 0 = _ := (R.good c).shape.first
    obtain rfl : i = c := h
    simp only [full_c, gotLeft, e, Me.toPrev, me, Me.i, hand_j, hand_drawn]
    show ofBits _ (_ ⊻ R.blocks _ _ _ ⊻ R.blocks _ _ _) = _
    rw [xor_cancel (by rw [blocks, length_block, ← op, e]; simp [Op.need]), ofBits_fit]
  · rfl

theorem tagMatches (r i) : (R.me r i).tagMatches (R.op r) (R.fromPrev r i) (R.fromNext r i) = true := by
  have l := R.length_secret r (i + 2) i
  simp only [Me.tagMatches, fromPrev, fromNext, me, Me.i, hand_j, p11, p21]
  generalize R.op r = op at *
  rcases s : op.shows i with _ | n
  · rfl
  rw [s, Option.getD_some] at l
  rw [Option.all_some, decide_eq_true_eq]
  cases op with
  | toss | opening => simp only [Me.toPrev, Me.toNext, Me.i, hand_j, p12, p21, s, Option.isSome_some, ite_true, List.take_left' l, List.drop_left' l]
  | _ => cases s

theorem firstToss {b p ps} (k : CheckAt R.path b p ps) (j) {n} (l : n ≤ 2 * p.folds.length + 3) :
    (R.share (b + 2 + n) j).tosses 0 = element (R.drawn (b + 1)) := by
  have nx (r) : R.share (r + 1) j = (R.hand r j).update ((R.me r j).toPrev (R.op r)) (R.value r j) (R.op r) := rfl
  induction n with
  | zero => rw [nx (b + 1), R.value_toss k.firstToss, op, k.firstToss]; simp only [Hand.update, ite_true]
  | succ n ih =>
    rw [← ih (by omega), ← Nat.add_assoc, nx, op]
    rcases k.cases (r := b + 2 + n) (by omega) (by omega) with ⟨_, _⟩ | ⟨s, _, h, e⟩ | ⟨s, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · omega
    · rw [e]; exact ite_eq_right (by rintro rfl; simp [tossAt] at h; omega)
    all_goals simp only [e, Hand.update, hand]

/-- Step V1 has not stopped before step `r`. -/
def Going (r : Nat) : Prop := ∀ s p, s < r → R.op s = .toss p 0 → p.stops (element (R.drawn s)) = false

theorem verifies (hc : CheckStep) {r p} (e : R.op r = .verify p) (go : R.Going r) (i) :
    (R.me r i).passes (.verify p) (R.fromPrev r i) (R.fromNext r i) = true := by
  have g := R.good i
  have a := R.agreed i r
  obtain ⟨b, ps, k, hr, cf⟩ := facts hc g e
  have d := cf.complete _ _ (by
    rw [tosses_eq, h2, show r = b + 2 + (2 * p.folds.length + 3) by omega]
    exact (congrArg p.stops (R.firstToss k _ (Nat.le_refl _))).trans (go _ _ (by omega) k.firstToss)) (R.slips i r ▸ hasErrors g k cf hr a)
  have s (j) := e ▸ R.sized r j
  simp only [fromPrev, fromNext, e, Me.toNext]
  obtain ⟨v, hv, ok⟩ := passes_iff (s i) (s (i + 2)).toPrev (s (i + 1)).toPrev
  have t0 := toss0 g a
  have t1 := toss1 g a
  simp only [h0, h1, h2] at t0 t1
  refine ok.2 ⟨fun l _ => ?_, (defect_iff cf fun l _ => ?_).2 d⟩
  · simp only [element_verify, me, Me.shares, t0, t1, p11, p21]; exact shamir_twist ..
  · rw [hv, ← shares_sum (entry_additive cf _ l)]
    simp only [element_verify, me, Me.shares, t0, t1, p11, p21, tosses_eq, h0, h1, h2]; exact shamir_sum ..

theorem accepts (hc : CheckStep) {r} (go : R.Going r) (i x) :
    (R.me r i).accepts (R.op r) (R.fromPrev r i) (R.fromNext r i) = (honestLine R.path R.σ r).accepts x := by
  rw [Me.accepts, tagMatches, Bool.true_and, honestLine, ← op]
  cases e : R.op r with
  | verify p => exact R.verifies hc e go i
  | toss p s =>
    have v := R.value_toss e i
    rw [value, e] at v
    cases s <;> simp only [Me.passes, v, drawn, blocks]
  | _ => rfl

theorem opens {coins : BitVec R.P.coins} (hc : ∀ r j G, R.op r = .random (.coin j) G → R.drawn r = [coins.getLsbD j]) {o}
    (ho : o = R.P.run (fun i => ofBits _ (R.input i)) coins) (hp : R.opened = o.opened) {r all x} (e : R.op r = .opening all x) (i) :
    R.value r i = target R.path i (o.to i) r := by
  rw [← R.inputs i] at ho
  subst ho
  refine Eq.trans ?_ (Val.opens (R.good i) (fun r j G e => (rotate (R.blocks · r .main) i).trans (hc r j G e)) hp i e (R.agreed i r) (R.clean i r))
  have l := e ▸ R.length_secret r (i + 2) i
  show _ = (s0 _ r).secret i _ ⊻ (s1 _ r).secret i _ ⊻ (s2 _ r).secret i _
  simp only [value, fromPrev, e, Me.value, Me.toNext, me, Me.i, hand_j, p21, List.take_left' l, h0, h1, h2, full_op]

end Ring

theorem line_setCoins (I : Inst) (path coins σ r) :
    honestLine path (I.streams (setCoins path I.c I.known coins σ)) r = honestLine path (I.streams σ) r := by
  simp only [honestLine]; congr 1; funext _
  split
  · rename_i p e
    have same (j : Party) : block path j (I.streams (setCoins path I.c I.known coins σ) j) r .main = block path j (I.streams σ j) r .main := by
      unfold Inst.streams; split
      · subst j; exact block_setCoins σ (by simp [e])
      · rfl
    simp only [same]
  · rfl

end Val

open Val in
theorem honestStep (hc : CheckStep) : HonestStep := by
  intro I E h σ input coins none o path
  let R : Ring := ⟨I.C, I.P, I.B, I.valid, o.opened, I.streams (setCoins path I.c I.known coins.getLsbD σ), input⟩
  have no (i) : E.corrupt ≠ some i := by simp [none]
  rw [← funext (line_setCoins I path coins.getLsbD σ), ← none]
  refine Nw.real_scripted I E h _ input (o := o) rfl (path := R.path) rfl (fun _ => honestLine R.path R.σ) (fun i r => (R.share r i, R.share r (i + 1)))
    (fun i r => R.me r i) (fun r _ => R.Going r) (fun _ _ _ => rfl) (fun _ _ => ⟨rfl, fun _ _ l => by omega⟩) (fun _ _ _ => (absurd · (no _)))
    (fun _ _ _ => (absurd · (no _))) fun i r a b x _ _ go _ _ ha hb _ _ => ?_
  obtain rfl : a = R.fromPrev r i := ha (no _)
  obtain rfl : b = R.fromNext r i := hb (no _)
  refine ⟨(R.accepts hc go i x).symm, fun ok => ⟨fun s p l e => ?_, (R.update r i).symm, fun _ _ e => ?_⟩⟩
  · by_cases x : s = r
    · subst x
      have ok := (R.accepts hc go i []).symm.trans ok
      simpa only [honestLine, show opAt R.path s = _ from e, Bool.not_eq_true', Ring.drawn, Ring.blocks] using ok
    · exact go s p (by omega) e
  · exact R.opens (coins := coins) (fun r j G e => (Ring.rotate (R.blocks · r .main) I.c).symm.trans
      (Coins.hasCoins I σ input (fun _ => []) (o.opened, []) coins.getLsbD r j G e)) rfl rfl e i

end Faest.Rep3.Three
