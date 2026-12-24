import NistP.Edge.Include
import NistP.Edge.Sim
import Proof.Routine.Extract
import TCB.Link
import Witness.Claims.Run
/-! # `Steady` refuses faulty C functions and accepts their correct twins -/
namespace PQ.Controls
open NistP.Edge Port
open Spec.Keccak (little)

c_program text "narrow:domain" "controls.c"

def Refused (f : String) (μ : Meaning) : Prop := ∀ X Λ, ¬Steady text X Λ f μ
def Accepted (f : String) (μ : Meaning) : Prop := ∀ X Λ, Steady text X Λ f μ

/-! ## Contracts -/

def pick (a b : Spec.Byte) : Spec.Byte := if a.toNat % 2 = 1 then b else 0

/-- The second byte if the first is odd, else zero. -/
abbrev select : Meaning where
  sig := { a64 := false, params := [.output 1, .input 2] }
  pre _ := True
  post i o := o[0]! = [pick i[0]![0]! i[0]![1]!]

/-- The same, with the parity of the first byte as leakage. -/
abbrev selectOpenly : Meaning := { select with shows := fun i => [[i[0]![0]! % 2]] }

/-- A copy of the secret byte, or failure if the public byte is zero. -/
abbrev checked : Meaning where
  sig := { a64 := false, params := [.output 1, .input 1, .input 1 1 true], status := true }
  pre _ := True
  post i o := i[1]! ≠ [0] ∧ little o[1]! = 1 ∧ o[0]! = i[0]!
  fails i := i[1]! = [0]

abbrev scratched : Meaning where
  sig := { a64 := false, params := [.input 1, .scratch 8 8] }
  pre _ := True
  post _ _ := True

/-- A copy of the byte that the stored pointer points to. -/
abbrev followed : Meaning where
  sig := { a64 := false, params := [.output 1, .pointers 8 8 [] false 0 1 (0, 1)] }
  pre _ := True
  post i o := o[0]! = i[0]!

/-- A function without arguments whose result satisfies `R`. -/
abbrev coin (R : Nat → Prop) : Meaning where
  sig := { a64 := false, params := [], status := true }
  pre _ := True
  post _ o := R (little o[0]!)

/-! ## Calls -/

def memory (l : List (List Cell)) : Mem :=
  (⟨#[.byte 0, .byte 0], false, 1, none, 0⟩ :: l.map fun c => (⟨c.toArray, true, 8, none, 0⟩ : Block)).toArray
def whole (b n : Nat) : Val := .ptr ⟨b, 0, n, 0⟩

def selecting (a b : Spec.Byte) : Case := ⟨memory [[.unset], cells [a, b]], [whole 1 1, whole 2 2], [[a, b]]⟩
def checking (a ok : Spec.Byte) : Case := ⟨memory [[.unset], cells [a], cells [ok]], [whole 1 1, whole 2 1, whole 3 1], [[a], [ok]]⟩
/-- The stored pointer points to byte `k` of two. -/
def following (a : Spec.Byte) (k : Nat) : Case :=
  ⟨memory [cells [a, a], [.unset], parts (.ptr ⟨1, 0, 2, k⟩)], [whole 2 1, whole 3 8], [[a]]⟩

macro "misses_on " c:term : term => `(fun _ _ => missed $c trivial (by kernel_rfl))
macro "leaks_on " c:term:max d:term:max : term => `(fun _ _ => not_steady $c $d trivial trivial (by decide +kernel) (by kernel_rfl))

/-! ## Leaks -/

theorem branched : Refused "branched" select := leaks_on (selecting 0 7) (selecting 1 7)
theorem compared : Refused "compared" select := leaks_on (selecting 0 7) (selecting 1 7)
theorem indexed : Refused "indexed" select := leaks_on (selecting 0 7) (selecting 1 7)
theorem shifted : Refused "shifted" select := leaks_on (selecting 0 7) (selecting 1 7)
theorem divided : Refused "divided" select := leaks_on (selecting 0 7) (selecting 1 7)
/-- The dividend leaks as well as the divisor. -/
theorem divided_openly : Refused "divided" selectOpenly := leaks_on (selecting 1 7) (selecting 1 8)
theorem follows_indexed : Refused "follows_indexed" followed := leaks_on (following 0 0) (following 1 0)

/-! ## Results and memory -/

theorem wrong : Refused "wrong" select := misses_on selecting 0 7
theorem idle : Refused "idle" select := misses_on selecting 0 7
theorem writes_past : Refused "writes_past" select := misses_on selecting 0 7
theorem writes_input : Refused "writes_input" select := misses_on selecting 1 7
theorem reads_past : Refused "reads_past" select := misses_on selecting 0 7
theorem reads_output : Refused "reads_output" select := misses_on selecting 0 7
theorem reads_local : Refused "reads_local" select := misses_on selecting 0 7
theorem overflows : Refused "overflows" select := misses_on selecting 1 7
theorem leaves : Refused "leaves" checked := misses_on checking 7 0
theorem refuses : Refused "refuses" checked := misses_on checking 7 1
theorem accepts : Refused "accepts" checked := misses_on checking 7 0
theorem keeps_pointer : Refused "keeps_pointer" scratched :=
  misses_on ⟨memory [cells [7], .replicate 8 .unset], [whole 1 1, whole 2 8], [[7]]⟩

/-! ## Operations on an arbitrary memory -/

section
variable {m : Mem} {v : Array Val} {p q : Ptr} {c d : Code} {n al : Nat}

def byteAt (m : Mem) (p : Ptr) : Option Nat :=
  match m.cell p.blk p.off with
  | .byte x => some x.toNat
  | _ => none

theorem plus_blk : (plus p n).blk = p.blk := rfl
theorem plus_off : (plus p n).off = p.off + n := rfl

def Inside (p : Ptr) (n : Nat) : Prop := p.lo ≤ p.off ∧ p.off + n ≤ p.hi

theorem step_zero {s t st} (h : Inside p 1) : action (.step s t c d) [.ptr p, .int 0] st = some (.ok (.ptr p), st) := by
  have e : t.val 0 = 0 := by simp [Ty.val]
  obtain ⟨a, b⟩ := h
  simp only [action, e, Int.mul_zero, Int.add_zero]
  rw [ite_eq_left (by omega)]; rfl

theorem step_one {st} (h : Inside p 1) : action (.step 1 ⟨32, true, false⟩ c d) [.ptr p, .int 1] st = some (.ok (.ptr (plus p 1)), st) := by
  obtain ⟨a, b⟩ := h
  simp only [action, show Ty.val ⟨32, true, false⟩ 1 = 1 from rfl]
  rw [ite_eq_left (by omega)]; rfl

theorem load_one : action (.load 1 c) [.ptr p] ⟨v, m, []⟩ =
    if m.ok p 1 1 then (byteAt m p).map fun x => (.ok (.int x), ⟨v, m, [.touch p.blk p.off 1]⟩) else none := by
  cases h : m.ok p 1 1 <;> cases e : m.cell p.blk p.off <;>
    simp [action, fetch, bind_run, need, see, look, must, act_run, h, Mem.read, e, decode, number, byteAt, List.range_succ]

theorem store_int {x} : action (.store n c d) [.ptr p, .int x] ⟨v, m, []⟩ =
    if m.room p n n then some (.ok (.int x), ⟨v, m.write p (bytes (le n x)), [.touch p.blk p.off n]⟩) else none := by
  have : (bytes (le n x)).all (·.before (p.blk + 1)) = true := by simp [bytes, Cell.before]
  cases h : m.room p n n <;> simp only [action, put, bind_run, need, see, change, must, act_run, encode_int, this, pure_run, Option.map, length_bytes, length_le, h] <;> simp

theorem get_eq {x st} : action (.get x) [] st = (st.vars[x]?.filter (· != .unset)).map (.ok ·, st) := by
  simp [action, act_run, Function.comp_def]

theorem bin_eq {o t a b} : action (.bin o t c d) [.int a, .int b] ⟨v, m, []⟩ =
    (o.eval t a b).map fun r => (.ok (.int r), ⟨v, m, (o.shows a b r).reverse⟩) := by
  cases h : o.eval t a b <;> simp [action, bind_run, must, see, act_run, h, pure_run, -bind_pure_comp]

theorem ok_write {l} : (m.write p l).ok q n al = m.ok q n al := by
  rw [Bool.eq_iff_iff]; simp [Mem.ok_iff]

theorem room_write {l} : (m.write p l).room q n al = m.room q n al := by
  rw [Bool.eq_iff_iff]; simp [Mem.room_iff, ok_write]

theorem byteAt_write {x} (h : p.apart 1 q n = true) (k) (hk : k < n) : byteAt (m.write p (bytes (le 1 x))) (plus q k) = byteAt m (plus q k) := by
  simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  rw [byteAt, byteAt, Mem.cell_write, ite_eq_right (by simp [plus]; omega)]

theorem ok_plus (h : m.ok p (n + 1) 1 = true) : m.ok (plus p n) 1 1 = true := by
  rw [Mem.ok_iff] at h ⊢
  exact ⟨h.1, by simp only [plus]; omega, by simp only [plus]; omega, h.2.2.2.1, Mem.aligned_one _ _ _ h.1⟩

theorem inside (h : m.ok p (n + 1) al = true) : Inside p 1 := by rw [Mem.ok_iff] at h; exact ⟨by omega, by omega⟩

/-- A store into a span that the signature lets the call write keeps the rest of the memory. -/
theorem framed {g : Sig} {args x} (w : ∀ k < n, g.Writes args p.blk (p.off + k)) : let m' := m.write p (bytes (le n x))
    m'.size = m.size ∧ (∀ b, form m' b = form m b) ∧ ∀ b o, m'.cell b o = m.cell b o ∨ g.Writes args b o ∧ plainCell (m'.cell b o) := by
  refine ⟨by simp, Mem.shape_write _ _ _, fun b o => ?_⟩
  rw [Mem.cell_write]; split
  · rename_i h
    obtain ⟨rfl, h1, h2, -⟩ := h
    refine .inr ⟨by simpa [h1] using w (o - p.off) (by simpa using h2), .inr ?_⟩
    simp only [length_bytes] at h2
    exact ⟨(le n x)[o - p.off], by simp [bytes, List.getElem?_eq_getElem h2]⟩
  · exact .inl rfl

theorem read_written {x} (h : m.room p 1 1 = true) : spanCells (m.write p (bytes (le 1 x))) p (0, 1) = cells [BitVec.ofNat 8 x] := by
  have := (Mem.ok_iff ..).1 ((Mem.room_iff ..).1 h).1
  simp only [spanCells, plus, Mem.read, Nat.sub_zero, List.range_one, List.map, Mem.cell_write]
  rw [ite_eq_left (by simp; omega)]; simp [bytes, le, cells]; rfl
end

attribute [local simp] big big_op operands arguments closed step_zero step_one load_one store_int get_eq bin_eq
  ok_write room_write Op.shows End.value End.leaves Val.truth Val.outlive Val.before Except.map Except.isOk Except.toBool call Option.filter
@[local simp ↓] theorem bind_eq {e v m l k} : (Out.ends e v m l).bind k = k e v m l := rfl
@[local simp ↓] theorem next_ok {x v m l k} : (Out.ends (.ok x) v m l).next k = k x v m l := rfl
@[local simp ↓] theorem next_jump {j v m l k} : (Out.ends (.error j) v m l).next k = .ends (.error j) v m l := rfl
@[local simp] theorem after_eq {e v m l l'} : (Out.ends e v m l).after l' = .ends e v m (l ++ l') := rfl
@[local simp ↓] theorem of_eq {α} {a : α} {k} : Out.of (some a) k = k a := rfl
@[local simp] theorem num_eq {n st} : action (.num n) [] st = some (.ok (.int n), st) := rfl
@[local simp] theorem fn_eq {n st} : action (.fn n) [] st = some (.ok (.fn n), st) := rfl
@[local simp] theorem unset_eq {st} : action .unset [] st = some (.ok .unset, st) := rfl
@[local simp] theorem brk_eq {st} : action .brk [] st = some (.error .brk, st) := rfl
@[local simp] theorem ret_eq {c v st} : action (.ret c) [v] st = some (.error (.ret v), st) := rfl
@[local simp] theorem cast_eq {s t c a st} : action (.cast s t c) [.int a] st = some (.ok (.int (t.pat (s.val a))), st) := rfl
@[local simp] theorem widen_byte (a : Spec.Byte) (n s w) (h : 8 ≤ n) : Ty.pat ⟨n, s, w⟩ (Ty.val ⟨8, false, true⟩ a.toNat) = a.toNat := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have := a.isLt
  simp only [Ty.pat, Ty.val, Bool.false_eq_true, false_and, ite_false]
  rw [Int.emod_eq_of_lt (by omega) (by norm_cast; omega)]; rfl

abbrev int : Ty := ⟨32, true, false⟩
@[local simp] theorem and_eq {t a b} : Op.and.eval t a b = some (a &&& b) := rfl
@[local simp] theorem or_eq {t a b} : Op.or.eval t a b = some (a ||| b) := rfl
@[local simp] theorem eq_eq {t a b} : Op.eq.eval t a b = some (a == b).toNat := rfl
@[local simp] theorem ne_eq {t a b} : Op.ne.eval t a b = some (a != b).toNat := rfl
@[local simp] theorem constants : Op.sub.eval int 0 0 = some 0 ∧ Op.sub.eval int 0 1 = some 0xffffffff ∧ Op.sub.eval int 8 0 = some 8 ∧
    Op.sub.eval int 8 8 = some 0 ∧ Op.mul.eval int 8 0 = some 0 ∧ Op.mul.eval int 8 1 = some 8 ∧ Op.add.eval int 0 1 = some 1 ∧
    Op.add.eval int 1 1 = some 2 ∧ Op.lt.eval int 0 2 = some 1 ∧ Op.lt.eval int 1 2 = some 1 ∧ Op.lt.eval int 2 2 = some 0 ∧
    Ty.pat ⟨8, false, true⟩ (int.val 0) = 0 ∧ int.pat (Ty.val ⟨8, false, true⟩ 0) = 0 := by decide +kernel
theorem on_bytes : ∀ b : Spec.Byte, b.toNat &&& 0xffffffff = b.toNat ∧ Ty.pat ⟨8, false, true⟩ (int.val b.toNat) = b.toNat ∧
    Op.shr.eval int b.toNat 8 = some 0 ∧ Op.shr.eval int b.toNat 0 = some b.toNat := by decide +kernel

/-! ## Twins for `select` -/

/-- The facts that a valid call gives. -/
structure Ready (m : Mem) (p q : Ptr) (a b : Spec.Byte) : Prop where
  room : m.room p 1 1 = true
  ok : m.ok q 2 1 = true
  apart : p.apart 1 q 2 = true
  first : byteAt m q = some a.toNat
  second : byteAt m (plus q 1) = some b.toNat

theorem map_one {x} {l : List Bytes} (h : [x] = l.map cells) : ∃ a, l = [a] ∧ x = cells a := by
  match l, h with | [a], h => cases h; exact ⟨a, rfl, rfl⟩
theorem cells_one {x i} (h : [x] = cells i) : ∃ a, i = [a] ∧ x = .byte ⟨a⟩ := by
  match i, h with | [a], h => cases h; exact ⟨a, rfl, rfl⟩
theorem cells_two {x y i} (h : [x, y] = cells i) : ∃ a b, i = [a, b] ∧ x = .byte ⟨a⟩ ∧ y = .byte ⟨b⟩ := by
  match i, h with | [a, b], h => cases h; exact ⟨a, b, rfl, rfl, rfl⟩

theorem Valid.ready {P} {μ : Meaning} {c : Case} (h : Valid P μ c) (e : μ.sig = select.sig) :
    ∃ m p q a b, c = ⟨m, [.ptr p, .ptr q], [[a, b]]⟩ ∧ P.Loaded m ∧ Ready m p q a b := by
  obtain ⟨m, args, ins⟩ := c
  obtain ⟨ld, ⟨len, l, ar, ok, ap⟩, -, cl, -⟩ := h
  rw [e] at len ar cl
  match args, len with
  | [x, y], _ =>
    cases x <;> cases y <;> simp [Param.areas, Param.output, Param.input] at ar
    subst ar
    simp [widen] at ok ap
    simp [Sig.inCells, Param.output, Param.input, spanCells, Mem.read, List.range_succ, plus] at cl
    obtain ⟨i, rfl, ci⟩ := map_one cl
    obtain ⟨a, b, rfl, e0, e1⟩ := cells_two ci
    exact ⟨_, _, _, a, b, rfl, ld, ok.1.2, ok.2, ap, by simp [byteAt, e0], by simp [byteAt, plus, e1]⟩

theorem Ready.write {m p q a b} (h : Ready m p q a b) (x) : Ready (m.write p (bytes (le 1 x))) p q a b :=
  ⟨room_write.trans h.room, ok_write.trans h.ok, h.apart, (byteAt_write h.apart 0 (by decide)).trans h.first, (byteAt_write h.apart 1 (by decide)).trans h.second⟩

theorem Ready.facts {m p q a b} (h : Ready m p q a b) : m.room p 1 1 = true ∧ m.ok q 1 1 = true ∧ m.ok (plus q 1) 1 1 = true ∧
    Inside p 1 ∧ Inside q 1 ∧ byteAt m q = some a.toNat ∧ byteAt m (plus q 1) = some b.toNat :=
  have := (Mem.ok_iff ..).1 h.ok
  ⟨h.room, (Mem.ok_iff ..).2 ⟨this.1, this.2.1, by omega, this.2.2.2⟩, ok_plus h.ok, inside ((Mem.room_iff ..).1 h.room).1, inside h.ok,
    h.first, h.second⟩

theorem Ready.done {μ : Meaning} {m p q a b x} (h : Ready m p q a b) (e : μ.sig = select.sig) (post : μ.post [[a, b]] [[BitVec.ofNat 8 x]]) :
    Done μ ⟨m, [.ptr p, .ptr q], [[a, b]]⟩ .unset (m.write p (bytes (le 1 x))) := by
  refine ⟨.inl ⟨_, post, ?_, by simp [e]⟩, framed fun k hk => ⟨1, 1, [], [(0, 1)], [], false, p, (0, 1), by simp [e, Param.output], by simp, rfl, by simp, by omega⟩⟩
  simp [e, Sig.outCells, Param.output, Param.input, read_written h.room]

theorem parity (a : Spec.Byte) : a.toNat &&& 1 = 0 ∧ a % 2 = 0 ∧ (∀ b, pick a b = 0) ∨ a.toNat &&& 1 = 1 ∧ a % 2 = 1 ∧ ∀ b, pick a b = b := by
  simp only [pick, Nat.and_one_is_mod]
  revert a; decide +kernel

macro "body " f:str d:ident : tactic => `(tactic| (have f : text.funcs.lookup $f = some $d := by decide +kernel) <;> delta $d at f)

def maskedTrace (p q : Ptr) : List Event :=
  [.touch p.blk p.off 1, .touch q.blk q.off 1, .touch q.blk (q.off + 1) 1, .call "masked" []]

theorem masked_run {X Λ m p q a b v n} (h : Ready m p q a b) (hn : 30 ≤ n) :
    big text X Λ n (.call "masked" [.ptr p, .ptr q]) v m = .ends (.ok [.unset]) v (m.write p (bytes (le 1 (pick a b).toNat))) (maskedTrace p q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  body "masked" text.masked
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.facts
  rcases parity a with ⟨e, -, k⟩ | ⟨e, -, k⟩ <;> simp [*, on_bytes, maskedTrace, plus_blk, plus_off]

/-- On inputs that satisfy `S`, the call stores the selected byte, with a trace that depends on the pointers only. -/
def Selects (X : Outside) (Λ : Leak) (f : String) (S : Spec.Byte → Prop) : Prop := ∀ p q, ∃ l, ∀ m a b, text.Loaded m → Ready m p q a b → S a →
  call text X Λ f ⟨m, [.ptr p, .ptr q], [[a, b]]⟩ = .ends (.ok [.unset]) #[] (m.write p (bytes (le 1 (pick a b).toNat))) l

def onPointers (T : Ptr → Ptr → List Event) : List Val → List Event
  | .ptr p :: .ptr q :: _ => T p q
  | _ => []

theorem Selects.steady {X Λ f} (h : Selects X Λ f fun _ => True) : Steady text X Λ f select := by
  choose T h using h
  refine Controls.steady (fun a _ => onPointers T a) fun c v => ?_
  obtain ⟨m, p, q, a, b, rfl, ld, r⟩ := v.ready rfl
  exact ⟨_, _, h p q m a b ld r trivial, r.done rfl (by simp)⟩

theorem Selects.openly {X Λ f} (h0 : Selects X Λ f fun a => a.toNat &&& 1 = 0 ∧ ∀ b, pick a b = 0)
    (h1 : Selects X Λ f fun a => a.toNat &&& 1 = 1 ∧ ∀ b, pick a b = b) : Steady text X Λ f selectOpenly := by
  choose T0 h0 using h0
  choose T1 h1 using h1
  refine Controls.steady (fun a s => onPointers (if s = [[0]] then T0 else T1) a) fun c v => ?_
  obtain ⟨m, p, q, a, b, rfl, ld, r⟩ := v.ready rfl
  have : selectOpenly.seen [[a, b]] = [[a % 2]] := rfl
  refine ⟨_, _, ?_, r.done (x := (pick a b).toNat) rfl (by simp)⟩
  rcases parity a with ⟨e, t, k⟩ | ⟨e, t, k⟩
  · simpa only [this, t, ite_true, onPointers] using h0 p q m a b ld r ⟨e, k⟩
  · simpa only [this, t, show ¬[[(1 : Spec.Byte)]] = [[0]] by decide, ite_false, onPointers] using h1 p q m a b ld r ⟨e, k⟩

theorem masked : Accepted "masked" select := fun _ _ => Selects.steady fun _ _ => ⟨_, fun _ _ _ _ r _ => masked_run r (by decide)⟩

@[local simp] theorem set_eq {x c w v m} (h : x < v.size) : action (.set x c) [w] ⟨v, m, []⟩ = some (.ok w, ⟨v.setIfInBounds x w, m, []⟩) := by
  simp [action, assign, bind_run, act_run, h, pure_run, -bind_pure_comp]

/-- Evaluation that leaves loops and calls folded. -/
macro "evaluate " "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [-big, big.eq_2, big.eq_3, big.eq_5, big.eq_6, big.eq_9,
  big_op (c := .get _) rfl, big_op (c := .num _) rfl, big_op (c := .bin ..) rfl, big_op (c := .set ..) rfl, big_op (c := .unset) rfl,
  big_op (c := .brk) rfl, big_op (c := .fn _) rfl, $l,*])

/-- A loop that ends. -/
theorem twice : Accepted "twice" select := fun X Λ => Selects.steady fun p q => ⟨_, fun m a b _ r _ => by
  have h1 := fun v n => @masked_run X Λ _ _ _ _ _ v n r
  have h2 := fun x v n => @masked_run X Λ _ _ _ _ _ v n (r.write x)
  body "twice" text.twice
  rename_i f
  rw [call]
  iterate 4 (first | rw [big.eq_8] | rw [big.eq_4]); evaluate [f, h1, h2, Mem.write_cover, show Array.replicate 2 Val.unset = #[.unset, .unset] from rfl]
  rfl⟩

theorem zeros {m : Mem} (ld : text.Loaded m) : m[0]?.map (·.cells.size) = some 2 ∧
    ∀ k < 2, m.ok ⟨0, 0, 2, k⟩ 1 1 = true ∧ byteAt m ⟨0, 0, 2, k⟩ = some 0 := by
  have := ld 0 (1, [.val 1 (.int 0), .val 1 (.int 0)]) (by decide +kernel)
  refine ⟨by rw [this]; rfl, fun k hk => ?_⟩
  simp only [Mem.ok, byteAt, Mem.cell, this]
  revert k; decide +kernel

theorem glob_eq {v m c} (ld : text.Loaded m) : action (.glob 0) [] ⟨v, m, c⟩ = some (.ok (.ptr ⟨0, 0, 2, 0⟩), ⟨v, m, c⟩) := by
  simp only [action, bind_run, look, must, act_run, Option.map_some, (zeros ld).1, pure_run]

macro "openly " f:str d:ident : term => `(fun _ _ => Selects.openly
  (fun p q => ⟨_, fun m a b ld r ⟨e, k⟩ => by
    body $f $d
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := r.facts
    simp [*, on_bytes, glob_eq ld, (zeros ld).2 0, show Inside ⟨0, 0, 2, 0⟩ 1 by simp [Inside]]
    rfl⟩)
  (fun p q => ⟨_, fun m a b ld r ⟨e, k⟩ => by
    body $f $d
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := r.facts
    simp [*, on_bytes, glob_eq ld, (zeros ld).2 1, show plus ⟨0, 0, 2, 0⟩ 1 = ⟨0, 0, 2, 1⟩ from rfl, show Inside ⟨0, 0, 2, 0⟩ 1 by simp [Inside]]
    rfl⟩))

/-! The leaking functions are right once the leak is declared. -/
theorem branched_openly : Accepted "branched" selectOpenly := openly "branched" text.branched
theorem compared_openly : Accepted "compared" selectOpenly := openly "compared" text.compared
theorem indexed_openly : Accepted "indexed" selectOpenly := openly "indexed" text.indexed
theorem shifted_openly : Accepted "shifted" selectOpenly := openly "shifted" text.shifted

/-- A division of public values. -/
theorem divided_public : Accepted "divided" { select with shows := id } := fun X Λ => by
  body "divided" text.divided
  have k : Op.mul.eval int 255 0 = some 0 ∧ Op.mul.eval int 255 1 = some 255 ∧ Op.sub.eval int 256 0 = some 256 ∧ Op.sub.eval int 256 255 = some 1 ∧
    ∀ b : Spec.Byte, Op.div.eval int b.toNat 256 = some 0 ∧ Op.div.eval int b.toNat 1 = some b.toNat := by decide +kernel
  have h p q a b : ∃ l, ∀ m, Ready m p q a b → call text X Λ "divided" ⟨m, [.ptr p, .ptr q], [[a, b]]⟩ =
      .ends (.ok [.unset]) #[] (m.write p (bytes (le 1 (pick a b).toNat))) l := by
    rcases parity a with ⟨e, -, t⟩ | ⟨e, -, t⟩ <;> exact ⟨_, fun m r => by simp [*, r.facts, on_bytes]; rfl⟩
  choose T h using h
  refine steady (fun a s => onPointers (fun p q => T p q s[0]![0]! s[0]![1]!) a) fun c v => ?_
  obtain ⟨m, p, q, a, b, rfl, -, r⟩ := v.ready rfl
  exact ⟨_, _, h p q a b m r, r.done rfl (by simp)⟩

def linked : Program := link ⟨[], []⟩ [("c", text)]

/-- Signed overflow is defined in a linked file. -/
theorem overflows_linked (X Λ) : Steady linked X Λ "c.overflows" select := by
  refine steady (fun a _ => onPointers (fun p q =>
    [.touch p.blk p.off 1, .word 31, .touch q.blk q.off 1, .touch q.blk (q.off + 1) 1, .call "c.overflows" []]) a) fun c v => ?_
  obtain ⟨m, p, q, a, b, rfl, -, r⟩ := v.ready rfl
  refine ⟨_, _, ?_, r.done (x := (pick a b).toNat) rfl (by simp)⟩
  have f : linked.funcs.lookup "c.overflows" = (some text.overflows).map fun F => { F with body := move id 0 F.body } := by decide +kernel
  delta text.overflows at f
  have k : let t : Ty := ⟨32, true, true⟩; Op.add.eval t 0x7fffffff 0 = some 0x7fffffff ∧ Op.add.eval t 0x7fffffff 1 = some 0x80000000 ∧
    Op.shr.eval t 0x7fffffff 31 = some 0 ∧ Op.shr.eval t 0x80000000 31 = some 0xffffffff := by decide +kernel
  rcases parity a with ⟨e, -, t⟩ | ⟨e, -, t⟩ <;> simp [*, r.facts, on_bytes, move, wrapTy, onPointers, plus_blk, plus_off]

/-! ## A loop that does not end -/

theorem spins {X Λ t v m e v' m' l} (h : Ev text X Λ t v m e v' m' l) : t ≠ .code (.loop .unset .unset) := by
  have ok {v m e v' m' l} (h : Ev text X Λ (.code .unset) v m e v' m' l) : e = .ok [.unset] := by
    have := big_of h 2; simp at this; exact this.1.symm
  induction h with
  | leave a => intro e; cases e; cases ok a
  | leaveNext _ _ a k => intro e; cases e; cases ok a; cases k
  | again _ _ _ _ _ _ i => intro e; cases e; exact i rfl
  | op o | opJump o => intro e; cases e; cases o
  | jump c => intro e; cases e; simp at c
  | _ => nofun

theorem enters {X Λ f F args v m e v' m' l} (hf : text.funcs.lookup f = some F) (h : Ev text X Λ (.call f args) v m e v' m' l) :
    ∃ e v' m' l', Ev text X Λ (.code F.body) (args.toArray ++ Array.replicate (F.vars - F.params) .unset) m e v' m' l' ∧ l = l' ++ [.call f []] := by
  cases h with
  | outside k => cases hf.symm.trans k
  | inside k _ _ h => cases hf.symm.trans k; exact ⟨_, _, _, _, h, rfl⟩

theorem forever : Refused "forever" select := fun _ _ ⟨_, h⟩ => by
  obtain ⟨a, b, c, d, e⟩ := valid_ok (P := text) (μ := select) (c := selecting 0 7) (by decide +kernel) trivial
  obtain ⟨_, _, _, h, -⟩ := h _ _ _ a b c d e
  obtain ⟨_, _, _, _, h, -⟩ := enters (F := text.forever) (by decide +kernel) h
  exact spins h rfl

/-! ## External functions -/

theorem begins {X Λ a b v m e v' m' l} (h : Ev text X Λ (.code (.seq a b)) v m e v' m' l) :
    ∃ e v' m' l1 l2, Ev text X Λ (.code a) v m e v' m' l1 ∧ l = l2 ++ l1 := by
  cases h with
  | seq h => exact ⟨_, _, _, _, _, h, rfl⟩
  | op o | opJump o => cases o
  | jump c h => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; exact ⟨_, _, _, _, [], h, rfl⟩

theorem sinks {X Λ m p q a b e v m' l} (r : Ready m p q a b) (h : Ev text X Λ (.call "passes_secret" [.ptr p, .ptr q]) #[] m e v m' l) :
    l.reverse[2]? = some (.call "fastpq_sink" [.int a.toNat]) := by
  obtain ⟨_, _, _, _, g, rfl⟩ := enters (F := text.passes_secret) (by decide +kernel) h
  delta text.passes_secret at g
  clear h; obtain ⟨_, _, _, _, _, h, rfl⟩ := begins g; clear g
  have f : text.funcs.lookup "fastpq_sink" = none := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := r.facts
  have k := big_of h 20
  cases x : X "fastpq_sink" [.int a.toNat] m <;> simp [*, Out.of, Out.after, Out.bind] at k
  simp [← k.2.2.2]

/-- The arguments of an external function are visible, whatever it does. -/
theorem passes_secret : Refused "passes_secret" select := fun _ _ ⟨T, h⟩ => by
  have run (a) (v : valid text select.sig (selecting a 7) = true) :
      (T 3 [whole 1 1, whole 2 2] []).reverse[2]? = some (.call "fastpq_sink" [.int a.toNat]) := by
    have v := valid_ok (μ := select) v trivial
    obtain ⟨_, _, _, k, rfl, -⟩ := h _ _ _ v.1 v.2.1 v.2.2.1 v.2.2.2.1 trivial
    obtain ⟨_, _, _, _, _, e, -, r⟩ := v.ready rfl
    cases e
    exact sinks r k
  exact absurd ((run 0 (by decide +kernel)).symm.trans (run 1 (by decide +kernel))) (by decide)

theorem filled {c : List Cell} {b b' : Bytes} (e : c = cells b) (h : Fill c b') : b' = b := by
  subst e
  have len : b'.length = b.length := by simpa [cells] using h.1.symm
  refine List.ext_getElem len fun i h1 h2 => ?_
  exact Eq.symm (by simpa [cells, h2] using h.2 i h1)

theorem fill_cells (b : Bytes) : Fill (cells b) b := ⟨by simp [cells], fun i h => .inl (by simp [cells, h])⟩

theorem widen_fits {g : Sig} {m args} (h : g.Fits m args) : g.Fits m args true := by
  obtain ⟨len, l, ar, ok, ap⟩ := h
  have w {p n al} (h : m.ok p n al = true) : m.ok (widen true m p) n al = true := by
    rw [Mem.ok_iff] at h ⊢
    exact ⟨h.1, Nat.zero_le _, Nat.le_trans h.2.2.1 h.2.2.2.1, Nat.le_refl _, h.2.2.2.2⟩
  exact ⟨len, l, ar, fun a ha => ⟨w (ok a ha).1, fun k => by
    have := (Mem.room_iff ..).1 ((ok a ha).2 k); exact (Mem.room_iff ..).2 ⟨w this.1, this.2⟩⟩, ap⟩

/-- A function that hands its secret buffers to a routine under contract. -/
theorem delegates {X Λ} (o : Obeys X "fastpq_routine" select) (s : Shows Λ "fastpq_routine" select) : Steady text X Λ "delegates" select := by
  refine steady (fun a _ => onPointers (fun p q => [.touch p.blk p.off 1, .touch q.blk q.off 2, .call "fastpq_routine" a, .call "delegates" []]) a) fun c v => ?_
  have cl := v.2.2.2.1
  have fits := widen_fits v.2.1
  obtain ⟨m, p, q, a, b, rfl, -, -⟩ := v.ready rfl
  dsimp only at cl fits
  have any : ∃ i, Fills (select.sig.inCells m [.ptr p, .ptr q]) i := ⟨[[a, b]], cl ▸ ⟨rfl, fun | 0, _ => fill_cells _⟩⟩
  obtain ⟨i, outs, w, m', fi, x, post, oc, rfl, size, fm, fr⟩ := o m _ fits any fun _ _ => trivial
  have l : Λ _ _ m = [.touch p.blk p.off 1, .touch q.blk q.off 2] := s m _ [] fits any fun | [], _ | [_], _ | _ :: _ :: _, _ => rfl
  rw [cl] at fi
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 fi.1.symm
  cases filled rfl (fi.2 0 (by simp))
  refine ⟨.unset, m', ?_, .inl ⟨outs, post, oc, rfl⟩, size, fm, fun b o => (fr b o).imp_right (.imp_right .inr)⟩
  body "delegates" text.delegates
  have f : text.funcs.lookup "fastpq_routine" = none := by decide +kernel
  simp [*, onPointers]

/-- A branch on a result that the contract leaves free is refused for some function that obeys it. -/
theorem flips_free : ∃ X Λ, Obeys X "fastpq_coin" (coin fun _ => True) ∧ Shows Λ "fastpq_coin" (coin fun _ => True) ∧
    ¬Steady text X Λ "flips" select := by
  let X : Outside := fun _ _ m => some (.int ((byteAt m ⟨2, 0, 2, 0⟩).getD 0 % 2), m)
  have n : ¬Steady text X (fun _ _ _ => []) "flips" select :=
    not_steady (selecting 0 7) (selecting 1 7) trivial trivial (by decide +kernel) (by decide +kernel)
  refine ⟨X, _, fun m args _ ⟨i, f⟩ _ => ?_, fun m args s _ ⟨i, f⟩ e => ?_, n⟩
  · refine ⟨i, [(le 8 ((byteAt m ⟨2, 0, 2, 0⟩).getD 0 % 2)).map (·.toBitVec)], _, m, f, rfl, trivial, ?_, ⟨_, by omega, rfl⟩, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩
    simp [Sig.outCells, encode_int, bytes, cells]
  · rw [← e i f]; simp [Meaning.seen, Sig.inPublic, Sig.touched, spelled]

theorem Ready.same {m m' : Mem} {p q a b} (h : Ready m p q a b) (fm : ∀ b, form m' b = form m b) (c : ∀ b o, m'.cell b o = m.cell b o) :
    Ready m' p q a b := by
  have ok (p : Ptr) (n al) : m'.ok p n al = m.ok p n al ∧ m'.room p n al = m.room p n al := by
    have := fm p.blk
    unfold Mem.room Mem.ok; cases a : m'[p.blk]? <;> cases b : m[p.blk]? <;> simp_all [form, Block.aligned]
  exact ⟨(ok ..).2.trans h.room, (ok ..).1.trans h.ok, h.apart, by simpa only [byteAt, c] using h.first, by simpa only [byteAt, c] using h.second⟩

/-- The same branch on a result that the contract fixes. -/
theorem flips_fixed {X Λ} (o : Obeys X "fastpq_coin" (coin (· = 1))) (s : Shows Λ "fastpq_coin" (coin (· = 1))) : Steady text X Λ "flips" select := by
  refine steady (fun a _ => onPointers (fun p q => maskedTrace p q ++ [.turn true, .call "fastpq_coin" [], .call "flips" []]) a) fun c v => ?_
  obtain ⟨m, p, q, a, b, rfl, -, r⟩ := v.ready rfl
  have fits : (coin (· = 1)).sig.Fits m [] true := ⟨rfl, [], rfl, by simp, by simp⟩
  have any : ∃ i, Fills ((coin (· = 1)).sig.inCells m []) i := ⟨[], rfl, nofun⟩
  obtain ⟨i, outs, w, m', -, x, post, oc, ⟨n, hn, rfl⟩, size, fm, fr⟩ := o m _ fits any fun _ _ => trivial
  have l : Λ _ _ m = [] := s m _ [] fits any fun i _ => by simp [Meaning.seen, Sig.inPublic]
  have same b o : m'.cell b o = m.cell b o := (fr b o).resolve_right fun ⟨⟨_, _, _, _, _, _, _, _, h, _⟩, _⟩ => by simp at h
  have one : n ≠ 0 := by
    rintro rfl
    obtain ⟨i, rfl, e⟩ := map_one oc
    cases (contents_cells i).symm.trans (congrArg contents e.symm)
    exact absurd post (by dsimp only; decide)
  have r' := r.same fm same
  obtain ⟨d, size', fm', fr'⟩ := r'.done (μ := select) (x := (pick a b).toNat) rfl (by simp)
  refine ⟨.unset, _, ?_, d.imp_right (·.2.1.elim), size'.trans size, fun b => (fm' b).trans (fm b), fun b o => same b o ▸ fr' b o⟩
  have f : text.funcs.lookup "fastpq_coin" = none := by decide +kernel
  body "flips" text.flips
  rename_i g
  have run := fun v n => @masked_run X Λ _ _ _ _ _ v n r'
  have toss v k : big text X Λ (k + 1) (.call "fastpq_coin" []) v m = .ends (.ok [.int n]) v m' [.call "fastpq_coin" []] := by simp [f, x, l]
  rw [call, big.eq_4]
  evaluate [g, run, toss, size, onPointers, show (n != 0) = true by simpa using one]

/-! ## Twins for `checked`, `scratched` and `followed` -/

theorem Valid.checked {c : Case} (h : Valid text checked c) : ∃ m p q r a k, c = ⟨m, [.ptr p, .ptr q, .ptr r], [[a], [k]]⟩ ∧
    m.room p 1 1 = true ∧ m.ok q 1 1 = true ∧ m.ok r 1 1 = true ∧ p.apart 1 r 1 = true ∧
      byteAt m q = some a.toNat ∧ byteAt m r = some k.toNat := by
  obtain ⟨m, args, ins⟩ := c
  obtain ⟨-, ⟨len, l, ar, ok, ap⟩, -, cl, -⟩ := h
  match args, len with
  | [x, y, z], _ =>
    cases x <;> cases y <;> cases z <;> simp [Param.areas, Param.output, Param.input] at ar
    subst ar
    simp [widen] at ok ap
    simp [Sig.inCells, Param.output, Param.input, spanCells, Mem.read, plus] at cl
    match ins, cl with
    | [i, j], cl =>
      obtain ⟨a, rfl, e0⟩ := cells_one (List.cons.inj cl).1
      obtain ⟨k, rfl, e1⟩ := cells_one (List.cons.inj (List.cons.inj cl).2).1
      exact ⟨_, _, _, _, a, k, rfl, ok.1.2, ok.2.1, ok.2.2, ap.2, by simp [byteAt, e0], by simp [byteAt, e1]⟩
    | [], cl | [_], cl | _ :: _ :: _ :: _, cl => simp at cl

theorem checked_writes {p q r : Ptr} : ∀ k < 1, checked.sig.Writes [.ptr p, .ptr q, .ptr r] p.blk (p.off + k) :=
  fun k _ => ⟨1, 1, [], [(0, 1)], [], false, p, (0, 1), by simp [Param.output], by simp, rfl, by simp, by omega⟩

theorem checked_done {m p q r a k} (h : m.room p 1 1 = true) (hk : k ≠ 0) :
    Done checked ⟨m, [.ptr p, .ptr q, .ptr r], [[a], [k]]⟩ (.int 1) (m.write p (bytes (le 1 a.toNat))) :=
  ⟨.inl ⟨[[a], [1, 0, 0, 0, 0, 0, 0, 0]], ⟨by simpa using hk, rfl, rfl⟩,
    by simp [Sig.outCells, Param.output, Param.input, read_written h]; rfl, 1, by decide, rfl⟩, framed checked_writes⟩

/-- Calls with the same pointers and the same public byte leave the same trace. -/
theorem checked_steady {X Λ f} (h : ∀ p q r (k : Spec.Byte), ∃ l, ∀ m (a : Spec.Byte), m.room p 1 1 = true → m.ok q 1 1 = true → m.ok r 1 1 = true →
    p.apart 1 r 1 = true → byteAt m q = some a.toNat → byteAt m r = some k.toNat → let c : Case := ⟨m, [.ptr p, .ptr q, .ptr r], [[a], [k]]⟩
      ∃ v m', call text X Λ f c = .ends (.ok [v]) #[] m' l ∧ Done checked c v m') : Steady text X Λ f checked := by
  choose T h using h
  refine steady (fun a s => onPointers (fun p q => T p q ((a[2]!.place).getD p) s[0]![0]!) a) fun c v => ?_
  obtain ⟨m, p, q, r, a, k, rfl, h1, h2, h3, h4, h5, h6⟩ := v.checked
  exact h p q r k m a h1 h2 h3 h4 h5 h6

theorem zero_iff (k : Spec.Byte) : k.toNat = 0 ↔ k = 0 := by revert k; decide +kernel

theorem insides {m : Mem} {p q r : Ptr} (h1 : m.room p 1 1 = true) (h2 : m.ok q 1 1 = true) (h3 : m.ok r 1 1 = true) (h4 : p.apart 1 r 1 = true) :
    Inside p 1 ∧ Inside q 1 ∧ Inside r 1 ∧ ∀ x, byteAt (m.write p (bytes (le 1 x))) r = byteAt m r :=
  ⟨inside (n := 0) ((Mem.room_iff ..).1 h1).1, inside (n := 0) h2, inside (n := 0) h3, fun _ => byteAt_write h4 0 (by decide)⟩

theorem checks_first : Accepted "checks_first" checked := fun _ _ => checked_steady fun p q r k => by
  body "checks_first" text.checks_first
  by_cases hk : k = 0
  · exact ⟨_, fun m a h1 h2 h3 h4 h5 h6 => ⟨.int 0, m, by simp [*, insides h1 h2 h3 h4]; rfl,
      .inr ⟨rfl, by simp [hk], fun _ _ _ _ _ _ _ _ _ => .inl rfl⟩, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩⟩
  · have : (k.toNat == 0) = false := by simpa [zero_iff] using hk
    exact ⟨_, fun m a h1 h2 h3 h4 h5 h6 => ⟨_, _, by simp [*, insides h1 h2 h3 h4]; rfl, checked_done h1 hk⟩⟩

theorem clears : Accepted "clears" checked := fun _ _ => checked_steady fun p q r k => by
  body "clears" text.clears
  by_cases hk : k = 0
  · have zero (m : Mem) b o : (m.write p (bytes (le 1 0))).cell b o = m.cell b o ∨ (m.write p (bytes (le 1 0))).cell b o = .byte 0 := by
      rw [Mem.cell_write]; split
      · rename_i h; exact .inr (by rw [show o - p.off = 0 by simpa using h.2.2.1]; rfl)
      · exact .inl rfl
    exact ⟨_, fun m a h1 h2 h3 h4 h5 h6 => ⟨.int 0, m.write p (bytes (le 1 0)), by simp [*, insides h1 h2 h3 h4, Mem.write_cover]; rfl,
      .inr ⟨rfl, by simp [hk], fun _ _ _ _ _ _ _ _ _ => zero ..⟩, framed checked_writes⟩⟩
  · have : (k.toNat != 0) = true := by simpa [zero_iff] using hk
    exact ⟨_, fun m a h1 h2 h3 h4 h5 h6 => ⟨_, _, by simp [*, insides h1 h2 h3 h4]; rfl, checked_done h1 hk⟩⟩

theorem keeps_word : Accepted "keeps_word" scratched := fun _ _ => by
  refine steady (fun a _ => onPointers (fun p q => [.touch q.blk q.off 8, .touch p.blk p.off 1, .call "keeps_word" []]) a) fun c h => ?_
  obtain ⟨m, args, ins⟩ := c
  obtain ⟨-, ⟨len, l, ar, ok, -⟩, -, cl, -⟩ := h
  match args, len with
  | [x, y], _ =>
    cases x <;> cases y <;> simp [Param.areas, Param.scratch, Param.input] at ar
    rename_i p q _
    subst ar
    simp [widen] at ok
    simp [Sig.inCells, Param.scratch, Param.input, spanCells, Mem.read, plus] at cl
    obtain ⟨i, rfl, ci⟩ := map_one cl
    obtain ⟨a, rfl, e⟩ := cells_one ci
    refine ⟨.unset, m.write q (bytes (le 8 a.toNat)), ?_, .inl ⟨[], trivial, rfl, rfl⟩,
      framed fun k _ => ⟨8, 8, [], [], [(0, 8)], false, q, (0, 8), by simp [Param.scratch], by simp, rfl, by simp, by omega⟩⟩
    body "keeps_word" text.keeps_word
    have : byteAt m p = some a.toNat := by simp [byteAt, e]
    simp [*, inside (n := 0) ok.1, inside (n := 7) ok.2.1, onPointers]

/-- The trace depends on the stored pointer. -/
theorem follows : Refused "follows" followed := leaks_on (following 7 0) (following 7 1)

end PQ.Controls
