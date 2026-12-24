import NistP.Edge.Include
import Proof.Routine.Extract
import Spec.Left
import Proof.Twin.KemSame
import Proof.Twin.DsaSame
import Proof.Left.Cleared
import Witness.Claims.Leaving
import Witness.Claims.Calls
import Witness.Claims.Seeds
import Witness.Claims.KemContracts
/-! # `Leaves`, `Local` and `Clears` refuse faulty functions and routines -/
namespace PQ.Leaving
open NistP.Edge Controls

c_program text "narrow:domain" "left.c"

/-! ## Two calls -/

def same (g : Sig) (m m' : Mem) (args : List Val) (a : Part) : Bool :=
  match (g.params.zip args)[a.j]? with
  | some (.buffer n .., .ptr p) => n = 0 || (List.range (m.extent p.blk + m'.extent p.blk)).all fun o =>
    !(a.lo ≤ o && a.hi.all (o < ·)) || m.cell p.blk o = m'.cell p.blk o
  | _ => true

theorem cell_outside {m : Mem} {b o} (h : m.extent b ≤ o) : m.cell b o = .unset := by
  unfold Mem.extent at h; unfold Mem.cell
  cases e : m[b]? with
  | none => rfl
  | some x => rw [e] at h; simp [Array.getElem?_eq_none (show x.cells.size ≤ o from h)]

theorem same_ok {g m m' args a} (h : same g m m' args a = true) : a.Same g m m' args := fun _ _ _ _ _ _ p e z o lo hi => by
  simp only [same, e, z, decide_false, Bool.false_or, List.all_eq_true, List.mem_range] at h
  by_cases c : o < m.extent p.blk + m'.extent p.blk
  · simpa [lo, hi] using h o c
  · rw [cell_outside (by omega), cell_outside (by omega)]

def first (g : Sig) (args : List Val) : Bool := (g.params.zip args).all fun
  | (.buffer n .., .ptr p) => n = 0 || p.off = 0
  | _ => true

theorem first_ok {g args} (h : first g args = true) : g.First args := fun _ _ _ _ _ _ _ m z => by
  simpa [z] using List.all_eq_true.1 h _ m

/-- The calls meet the premises of `Leaves` and leave different contents. -/
def differ (P : Program) (X : Outside) (Λ : Leak) (f : String) (μ : Meaning) (o : Open) (c c' : Case) : Bool :=
  alike P μ c c' && first μ.sig c.args && o.before.all (same μ.sig c.mem c'.mem c.args) &&
  (go P X Λ 60 (.call f c.args) #[] c.mem).any fun x => (go P X Λ 60 (.call f c.args) #[] c'.mem).any fun y =>
    x.v = #[] && y.v = #[] && o.after.all (same μ.sig x.m y.m c.args) && large x.r != large y.r

theorem not_leaves {P X Λ f μ o} (c c' : Case) (pre : μ.pre c.ins) (pre' : μ.pre c'.ins) (h : differ P X Λ f μ o c c' = true) : ¬Leaves P X Λ f μ o := fun k => by
  simp only [differ, alike, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, a'⟩, e1⟩, e2⟩, e3⟩, w⟩, b⟩, x, hx, y, hy, ⟨⟨v, v'⟩, t⟩, ne⟩ := h
  exact ne (k _ _ _ _ _ _ _ _ _ _ _ _ _ (valid_ok a pre) (e2 ▸ valid_ok a' pre') (first_ok w) e1 e3 (fun p m => same_ok (b p m))
    (fun p m => same_ok (t p m)) (v ▸ of_go hx) (v' ▸ of_go hy))

/-! ## Functions in C -/

/-- A copy of 16 secret bytes. -/
abbrev copying : Meaning where
  sig := { a64 := false, params := [.output 16, .input 16] }
  pre _ := True
  post i o := o[0]! = i[0]!

/-- The old contents of the result begin with `a`; byte `k` of the input is `b`. -/
def given (a : UInt8) (k : Nat) (b : Spec.Byte) : Case :=
  let i := (List.replicate 16 0).set k b
  ⟨#[⟨(List.replicate 16 (Cell.byte 0)).toArray.set! 0 (.byte a), true, 1, none, 0⟩, ⟨(cells i).toArray, true, 1, none, 0⟩],
    [.ptr ⟨0, 0, 16, 0⟩, .ptr ⟨1, 0, 16, 0⟩], [i]⟩

def Refused (f : String) (o : Open := {}) (μ := copying) : Prop := ∀ X Λ, ¬Leaves text X Λ f μ o

macro "at_byte " k:term : term => `(fun _ _ => not_leaves (given 0 $k 0) (given 0 $k 1) trivial trivial (by kernel_rfl))

theorem keeps : Refused "keeps" := at_byte 7
theorem wipes_short : Refused "wipes_short" := at_byte 15
theorem wipes_late : Refused "wipes_late" := at_byte 0
theorem wipes_other : Refused "wipes_other" := at_byte 7
theorem calls_keeps : Refused "calls_keeps" := at_byte 7
theorem then_wipes : Refused "then_wipes" := at_byte 7
theorem in_argument : Refused "in_argument" := at_byte 7
theorem in_condition : Refused "in_condition" := at_byte 7
theorem in_call : Refused "in_call" := at_byte 7
theorem in_return : Refused "in_return" {} { copying with sig := { copying.sig with status := true } } := at_byte 7
theorem returns_early : Refused "returns_early" := at_byte 7
theorem first_turn : Refused "first_turn" := at_byte 7
theorem last_turn : Refused "last_turn" := at_byte 7
theorem between_turns : Refused "between_turns" := at_byte 7
theorem in_branch : Refused "in_branch" := at_byte 7
theorem nine : Refused "nine" := at_byte 8
theorem allocates : Refused "allocates" := at_byte 7
theorem keeps_old : Refused "keeps_old" { before := [{ j := 1 }], after := [{ j := 0 }] } :=
  fun _ _ => not_leaves (given 0 0 0) (given 1 0 0) trivial trivial (by kernel_rfl)

/-- Open parts that miss the first or the last byte that is left, or lie in the other argument, do not cover it. -/
theorem misses_first : Refused "keeps_middle" { before := [{ j := 1, lo := 5 }], after := [{ j := 0, lo := 5 }] } := at_byte 4
theorem misses_last : Refused "keeps_middle" { before := [{ j := 1, hi := some 11 }], after := [{ j := 0, hi := some 11 }] } := at_byte 11
theorem other_argument : Refused "keeps" { before := [{ j := 0 }] } := at_byte 7

/-- A call leaves its object, with the bytes at its end. -/
theorem records : ∀ f ∈ ["keeps", "allocates"], ∀ X Λ, ∃ e n l,
    Run text X Λ (.call f (given 0 3 5).args) #[] (given 0 3 5).mem e #[] n l [(cells ((List.replicate 16 0).set 3 5)).toArray] := fun f hf X Λ => by
  have : (go text X Λ 60 (.call f (given 0 3 5).args) #[] (given 0 3 5).mem).any
      (fun x => x.v = #[] && x.r = [(cells ((List.replicate 16 0).set 3 5)).toArray]) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> kernel_rfl
  simp only [Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨x, h, a, b⟩ := this
  exact ⟨_, _, _, a ▸ b ▸ of_go h⟩

theorem freed_from : freed (given 1 0 2).mem 1 = [(given 1 0 2).mem[1]!.cells] ∧ (freed (given 1 0 2).mem 0).length = 2 := by decide +kernel

theorem large_from_nine : large [.replicate 8 .unset, .replicate 9 .unset] = [.replicate 9 .unset] := by decide +kernel

/-- A function that does not fill its object does not satisfy the statement `cleared`. -/
theorem not_cleared (X Λ) : ¬∀ m e n l r, Run text X Λ (.call Api.clear [.int 2]) #[] m e #[] n l r → r = [.replicate (1024 * 2) (.byte 0)] := fun h => by
  have : (go text X Λ 60 (.call Api.clear [.int 2]) #[] #[]).any (fun x => x.v = #[] && (x.r.map (·[0]?)) = [some .unset]) = true := by kernel_rfl
  simp only [Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨x, k, a, b⟩ := this
  rw [show x.r = _ from h _ _ _ _ _ (a ▸ of_go k)] at b
  simp at b

/-! ## Routines -/

def fits (g : Sig) (m : Mem) (args : List Val) : Bool :=
  args.length = g.params.length && ((g.params.zip args).mapM fun x : Param × Val => x.1.areas m x.2).any fun l =>
    l.flatten.all (fun a => m.ok (widen true m a.at') a.size a.align && (!a.written || m.room (widen true m a.at') a.size a.align)) &&
    l.flatten.Pairwise fun a b => (a.written || b.written) = true → a.at'.apart a.size b.at' b.size = true

theorem fits_ok {g m args} (h : fits g m args = true) : g.Fits m args true := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true] at h
  obtain ⟨b, l, e, f, k⟩ := h
  exact ⟨b, l, e, fun x hx => ⟨(f x hx).1, fun w => by simpa [w] using (f x hx).2⟩, k⟩

/-- One byte is copied; a second byte may be overwritten. -/
abbrev moving : Meaning where
  sig := { a64 := false, params := [.output 1, .scratch 1 1, .input 1] }
  pre _ := True
  post i o := o = i

/-- The routine writes `f` as its result and `g` into the scratch byte. -/
def writing (f : Mem → Ptr → Cell) (g : Mem → Ptr → Ptr → Ptr → List Cell) : Outside := fun _ args m =>
  match args with
  | [.ptr p, .ptr s, .ptr q] => some (.unset, (m.write p [f m q]).write s (g m p s q))
  | _ => none

def input (m : Mem) (q : Ptr) : Cell := if m.cell q.blk q.off = .unset then .byte 0 else m.cell q.blk q.off

/-- Result, scratch byte, input, and a block that the call is not given, with a past. -/
def bytes4 (a b c d : Cell) (past := 0) : Mem := #[⟨#[a], true, 1, none, 0⟩, ⟨#[b], true, 1, none, 0⟩, ⟨#[c], true, 1, none, past⟩, ⟨#[d], true, 1, none, 0⟩]
def three : List Val := [.ptr ⟨0, 0, 1, 0⟩, .ptr ⟨1, 0, 1, 0⟩, .ptr ⟨2, 0, 1, 0⟩]

/-- Calls in `m` and `m'` with the same inputs end with different results, or byte 0 of block `b` is neither equal nor unchanged. -/
def apart (X : Outside) (μ : Meaning) (args : List Val) (m m' : Mem) (b : Nat) : Bool :=
  fits μ.sig m args && fits μ.sig m' args && μ.sig.touched m args = μ.sig.touched m' args && μ.sig.coreCells m args = μ.sig.coreCells m' args &&
  (X "" args m).any fun x => (X "" args m').any fun y => μ.sig.outCells x.2 args x.1 != μ.sig.outCells y.2 args y.1 ||
    x.2.cell b 0 != y.2.cell b 0 && (x.2.cell b 0 != m.cell b 0 || y.2.cell b 0 != m'.cell b 0)

theorem not_local {X μ} (args m m' b) (h : apart X μ args m m' b = true) : ¬Local X "" μ := fun ⟨_, k⟩ => by
  simp only [apart, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨a, a'⟩, t⟩, c⟩, x, hx, y, hy, d⟩ := h
  obtain ⟨p, q⟩ := (k _ _ _ _ (fits_ok a) hx).2 _ _ _ (fits_ok a') hy t c
  rcases d with d | ⟨d, e⟩
  · exact d p
  · exact (q b 0).elim d fun z => e.elim (· z.1) (· z.2)

theorem reads_elsewhere : ¬Local (writing input fun m _ _ _ => [m.cell 3 0]) "" moving :=
  not_local three (bytes4 .unset .unset (.byte 1) (.byte 2)) (bytes4 .unset .unset (.byte 1) (.byte 3)) 1 (by decide +kernel)
theorem reads_result : ¬Local (writing input fun m p _ _ => [m.cell p.blk p.off]) "" moving :=
  not_local three (bytes4 (.byte 2) .unset (.byte 1) .unset) (bytes4 (.byte 3) .unset (.byte 1) .unset) 1 (by decide +kernel)
theorem reads_scratch : ¬Local (writing input fun m _ s _ => [if m.cell s.blk s.off = .byte 2 then .byte 4 else .byte 5]) "" moving :=
  not_local three (bytes4 .unset (.byte 2) (.byte 1) .unset) (bytes4 .unset (.byte 3) (.byte 1) .unset) 1 (by decide +kernel)
theorem reads_past : ¬Local (writing input fun m _ _ q => [.byte (.ofNat m[q.blk]!.past)]) "" moving :=
  not_local three (bytes4 .unset .unset (.byte 1) .unset 0) (bytes4 .unset .unset (.byte 1) .unset 1) 1 (by decide +kernel)
theorem writes_at_times : ¬Local (writing input fun m _ _ _ => if m.cell 3 0 = .byte 2 then [.byte 0] else []) "" moving :=
  not_local three (bytes4 .unset (.byte 7) (.byte 1) (.byte 2)) (bytes4 .unset (.byte 7) (.byte 1) (.byte 3)) 1 (by decide +kernel)
/-- The old contents are left as the result, under a contract that allows any. -/
theorem leaves_result : ¬Local (fun _ _ m => some (.unset, m)) "" { moving with post _ _ := True } :=
  not_local three (bytes4 (.byte 2) .unset (.byte 1) .unset) (bytes4 (.byte 3) .unset (.byte 1) .unset) 0 (by decide +kernel)
theorem returns_elsewhere : ¬Local (fun _ _ m => some (.int m[0]!.past, m)) "" { sig := { a64 := false, params := [], status := true }, pre _ := True, post _ _ := True } :=
  not_local [] #[⟨#[], true, 1, none, 0⟩] #[⟨#[], true, 1, none, 1⟩] 0 (by decide +kernel)

/-- An uninitialised byte is read as the byte after it. -/
theorem reads_unset : ¬Local (writing (fun m q => if m.cell q.blk q.off = .unset then m.cell q.blk (q.off + 1) else m.cell q.blk q.off) fun _ _ _ _ => []) ""
    { sig := { a64 := false, params := [.output 1, .scratch 1 1, .input 2] }, pre _ := True, post i o := o = [i[0]!.take 1] } := fun ⟨u, k⟩ => by
  let args : List Val := [.ptr ⟨0, 0, 1, 0⟩, .ptr ⟨1, 0, 1, 0⟩, .ptr ⟨2, 0, 2, 0⟩]
  have : ∀ x ∈ [2, 3], [[Cell.byte x]] = [[.byte (u args 0 0)]] := fun x hx => by
    obtain ⟨_, rfl, -, e⟩ := (k #[⟨#[.unset], true, 1, none, 0⟩, ⟨#[.unset], true, 1, none, 0⟩, ⟨#[.unset, .byte x], true, 1, none, 0⟩] args _ _
      (fits_ok (by revert x; decide +kernel)) rfl).1 [[(u args 0 0).toBitVec, x.toBitVec]] rfl trivial
    exact e
  exact absurd ((this 2 (by simp)).trans (this 3 (by simp)).symm) (by decide)

theorem three_of {m args a b c} (h : Sig.Fits { a64 := false, params := [.output 1, .scratch 1 1, .buffer a 1 b [] [] c] } m args true) :
    ∃ p s q, args = [.ptr p, .ptr s, .ptr q] ∧ p.off < m.extent p.blk ∧ s.off < m.extent s.blk ∧ (p.blk ≠ s.blk ∨ p.off ≠ s.off) := by
  obtain ⟨len, l, e, ok, ap⟩ := h
  match args, len with
  | [x, y, z], _ =>
    cases x <;> cases y <;> cases z <;> simp [Param.output, Param.scratch, Param.areas] at e
    subst e
    have a := (Mem.ok_iff ..).1 (ok _ (List.mem_cons_self ..)).1
    have b := (Mem.ok_iff ..).1 (ok _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
    simp only [widen, ite_true, Mem.extent] at a b ⊢
    simp [Ptr.apart] at ap
    exact ⟨_, _, _, rfl, by omega, by omega, by omega⟩

theorem written {m : Mem} {p s : Ptr} {x y} (a : p.off < m.extent p.blk) (b : s.off < m.extent s.blk) (k o) :
    ((m.write p [x]).write s [y]).cell k o = if k = s.blk ∧ o = s.off then y else if k = p.blk ∧ o = p.off then x else m.cell k o := by
  have one {m : Mem} {p : Ptr} {x} (a : p.off < m.extent p.blk) : (m.write p [x]).cell k o = if k = p.blk ∧ o = p.off then x else m.cell k o := by
    rw [Mem.cell_write]
    by_cases e : k = p.blk ∧ o = p.off
    · simp [e.1, e.2, a]
    · rw [ite_eq_right e, ite_eq_right (by simp; omega)]
  rw [one (by simpa using b), one a]

/-- A routine that copies its input into both bytes is local. -/
theorem copies : Local (writing input fun m _ _ q => [input m q]) "" moving := ⟨fun _ _ _ => 0, fun m args v n fit h => by
  obtain ⟨p, s, q, rfl, a, b, c⟩ := three_of fit
  cases h
  have out {m : Mem} {x y} (a : p.off < m.extent p.blk) (b : s.off < m.extent s.blk) :
      moving.sig.outCells ((m.write p [x]).write s [y]) [.ptr p, .ptr s, .ptr q] .unset = [[x]] := by
    simp [Sig.outCells, Param.output, Param.scratch, Param.input, spanCells, Mem.read, plus, written a b]
    omega
  have ins (m : Mem) : moving.sig.inCells m [.ptr p, .ptr s, .ptr q] = [[m.cell q.blk q.off]] := rfl
  refine ⟨fun i e _ => ⟨i, rfl, ?_, by rw [out a b, ← e, ins]; rfl⟩, fun m' _ _ fit' h _ e => ?_⟩
  · have := congrArg (·.map (·.length)) e
    rw [List.map_map (f := cells)] at this
    exact (List.map_congr_left fun _ _ => (length_cells _).symm).trans this.symm
  · obtain ⟨_, _, _, z, a', b', -⟩ := three_of fit'
    cases z; cases h
    have : m.cell q.blk q.off = m'.cell q.blk q.off := by simpa [ins] using (show moving.sig.inCells m _ = moving.sig.inCells m' _ from e)
    refine ⟨by rw [out a b, out a' b', input, input, this], fun k o => ?_⟩
    simp only [written a b, written a' b', input, this]
    repeat' split
    all_goals simp⟩

/-- What counts as read past the end of a string: a second span of up to 64 bytes in a buffer that is only read. -/
theorem core : [Param.buffer 200 1 [(0, 136), (136, 200)] [] [] false, .buffer 201 1 [(0, 136), (136, 201)] [] [] false, .input 64,
      .buffer 128 1 [(0, 64), (64, 128)] [(0, 64)] [] false, .buffer 128 1 [(0, 64), (64, 128)] [] [(0, 64)] false,
      .buffer 192 1 [(0, 128), (128, 160), (160, 192)] [] [] false, .buffer 128 1 [(8, 64), (64, 128)] [] [] false].map
      (fun a => match a.core with | .buffer _ _ i .. => i | _ => []) =
    [[(0, 136)], [(0, 136), (136, 201)], [(0, 64)], [(0, 64), (64, 128)], [(0, 64), (64, 128)], [(0, 128), (128, 160), (160, 192)], [(8, 64), (64, 128)]] := by
  decide +kernel

/-- A routine may not pass on what it reads past the end. -/
theorem reads_beyond : ¬Local (writing input fun m _ _ q => [m.cell q.blk (q.off + 1)]) ""
    { moving with sig := { a64 := false, params := [.output 1, .scratch 1 1, .buffer 2 1 [(0, 1), (1, 2)] [] [] false] } } :=
  not_local [.ptr ⟨0, 0, 1, 0⟩, .ptr ⟨1, 0, 1, 0⟩, .ptr ⟨2, 0, 2, 0⟩]
    #[⟨#[.unset], true, 1, none, 0⟩, ⟨#[.unset], true, 1, none, 0⟩, ⟨#[.byte 1, .byte 2], true, 1, none, 0⟩]
    #[⟨#[.unset], true, 1, none, 0⟩, ⟨#[.unset], true, 1, none, 0⟩, ⟨#[.byte 1, .byte 3], true, 1, none, 0⟩] 1 (by decide +kernel)

/-- A routine may return the place to which a stored pointer points. -/
theorem returns_place : Local (fun _ args m => match args with | [.ptr p] => some (.int (pointerAt m (plus p 0) 0).off, m) | _ => none) ""
    { sig := { a64 := false, params := [.pointers 8 8 [] false 0 1 (0, 0)], status := true }, pre _ := False, post _ _ := True } := ⟨fun _ _ _ => 0, fun m args v n _ h => by
  dsimp only at h
  split at h <;> cases h
  refine ⟨fun _ _ => nofun, fun m' _ _ _ h t _ => ?_⟩
  cases h
  simp only [Sig.touched, List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Param.areas] at t
  simp [plus] at t
  exact ⟨by simp [Sig.outCells, plus, t.2], fun _ _ => .inr ⟨rfl, rfl⟩⟩⟩

/-! ## Valid calls with buffers at the start of objects -/

/-- The inputs lie in their buffers. -/
def inside : Param → Prop
  | .buffer n a i .. => 0 < a ∧ ∀ s ∈ i, s.2 ≤ n ∨ s.2 ≤ s.1
  | .pointers .. => False
  | _ => True

def held (m : Mem) : List Param → List Val → List (List Cell)
  | .buffer n .. :: l, .ptr p :: a => m.read p n :: held m l a
  | _ :: l, v :: a => (encode 8 v).getD [] :: held m l a
  | _, _ => []

theorem held_ready {m : Mem} {g : Sig} : ∀ {l a A}, a.length = l.length → (l.zip a).mapM (fun x : Param × Val => x.1.areas m x.2) = some A → (∀ x ∈ l, inside x) →
    Sig.Plain { g with params := l } m a → Ready l (held m l a) ∧ PQ.given l (held m l a) = Sig.inCells { g with params := l } m a
  | [], [], _, _, _, _, _ => ⟨trivial, rfl⟩
  | x :: l, v :: a, _, len, e, ok, pl => by
    simp only [List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, e1, _, e2, -⟩ := e
    obtain ⟨r, i⟩ := held_ready (g := g) (Nat.succ.inj len) e2 (fun y h => ok y (List.mem_cons_of_mem _ h))
      fun _ _ _ _ _ _ _ h => pl _ _ _ _ _ _ _ (List.mem_cons_of_mem _ h)
    have o := ok x (List.mem_cons_self ..)
    simp only [Sig.inCells] at i ⊢
    cases x <;> cases v <;> simp only [Param.areas, reduceCtorEq] at e1 <;> try exact o.elim
    · exact ⟨⟨⟨_, by simp [Top.word], Top.encode_word _⟩, r⟩, by simp [held, PQ.given, i]⟩
    · exact ⟨r, by simp [held, PQ.given, i]⟩
    · refine ⟨⟨⟨o.1, by simp, fun y hy => ?_⟩, r⟩, ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
        exact pl _ _ _ _ _ _ _ (List.mem_cons_self ..) k (List.mem_range.1 hk)
      · simp only [held, PQ.given, i, List.zip_cons_cons, List.flatMap_cons]
        refine congrArg (· ++ _) (List.map_congr_left fun s hs => List.map_congr_left fun k hk => ?_)
        have := o.2 s hs
        have := List.mem_range.1 hk
        simp [Mem.read, plus, Nat.add_assoc]
        rw [List.getElem?_range (by omega)]; rfl

theorem tight_first {m : Mem} {g : Sig} : ∀ {l a c}, Tight m l a c → Sig.First { g with params := l } a
  | [], [], [], _ => nofun
  | .word _ :: _, _ :: _, _ :: _, h => fun _ _ _ _ _ _ _ k => tight_first (g := g) h.2 _ _ _ _ _ _ _ (by simpa using k)
  | .const _ :: l, _ :: a, _ :: c, h => fun _ _ _ _ _ _ _ k => tight_first (g := g) (show Tight m l a c from h) _ _ _ _ _ _ _ (by simpa using k)
  | .buffer .. :: _, .ptr _ :: _, _ :: _, h => fun _ _ _ _ _ _ _ k => (List.mem_cons.1 k).elim (fun e _ => by cases e; exact h.1.2.2.1) (tight_first (g := g) h.2 _ _ _ _ _ _ _)

/-- A contract with a valid call has one with the buffers at the start of objects, and the same inputs. -/
theorem at_start {P : Program} {μ : Meaning} (h : μ.Valid P) (ok : ∀ x ∈ μ.sig.params, inside x) :
    ∃ g m args ins, Like μ.sig g ∧ Meaning.Admits { μ with sig := g } P m args ins ∧ g.First args := by
  obtain ⟨g, m, args, ins, like, -, ⟨len, _, e, -⟩, pl, hi, pre⟩ := h
  obtain ⟨r, i⟩ := held_ready (g := g) len e (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨_, u, k⟩ := Top.like_get like (List.getElem?_eq_getElem (like.2.1 ▸ hj))
    cases u.symm.trans (List.getElem?_eq_getElem hj)
    split at k
    · obtain ⟨n, k⟩ := k; rw [k]; simp [inside, Param.input]
    · exact k ▸ ok _ (List.getElem_mem _)) pl
  obtain ⟨m, args, a, b, d, t, c⟩ := r.call P
  exact ⟨g, m, args, ins, like, ⟨a, b, d, (t.sees (g := g)).1.trans (c.symm ▸ i.trans hi), pre⟩, tight_first t⟩

/-- Signing with an empty context that points to `rnd`, as `api.c` passes it. -/
theorem empty_context [Perm] : let μ := Dsa.signC Spec.Dsa.mldsa44
    let g : Sig := { μ.sig with params := (μ.sig.params.set 2 (.input 1)).set 4 (.input 0) }
    let block (n : Nat) : Block := ⟨.replicate n (.byte 0), true, 1, none, 0⟩
    let args : List Val := [.ptr ⟨0, 0, 2420, 0⟩, .ptr ⟨1, 0, 2560, 0⟩, .ptr ⟨2, 0, 1, 0⟩, .int 1, .ptr ⟨3, 0, 32, 0⟩, .int 0, .ptr ⟨3, 0, 32, 0⟩]
    ∃ ins, Like μ.sig g ∧ Meaning.Admits { μ with sig := g } ⟨[], []⟩ #[block 2420, block 2560, block 1, block 32] args ins ∧ g.First args := by
  intro μ g block args
  have p : μ.sig.params = [.output 2420, .input 2560, .free, .word true, .free, .word true, .input 32] := rfl
  have e : g.params = [.output 2420, .input 2560, .input 1, .word true, .input 0, .word true, .input 32] := rfl
  have at' {b n o} (h : #[block 2420, block 2560, block 1, block 32][b]? = some (block n)) (k : o < n) :
      Mem.cell #[block 2420, block 2560, block 1, block 32] b o = .byte 0 := by rw [Mem.cell, h]; simp [block, k]
  have read {b n k} (h : #[block 2420, block 2560, block 1, block 32][b]? = some (block n)) (le : k ≤ n) :
      spanCells #[block 2420, block 2560, block 1, block 32] ⟨b, 0, n, 0⟩ (0, k) = cells (.replicate k 0) :=
    List.ext_getElem (by simp [spanCells, cells]) fun i a _ => by
      have : i < k := by simpa [spanCells] using a
      simp [spanCells, Mem.read, plus, cells, at' h (show i < n by omega)]
  refine ⟨[.replicate 2560 0, .replicate 1 0, Top.word 1, .replicate 0 0, Top.word 0, .replicate 32 0], ⟨rfl, rfl, ?_⟩, ⟨nofun, ⟨rfl, _, rfl, ?_, ?_⟩, ?_, ?_, by decide, by decide⟩,
    first_ok rfl⟩
  · rw [p, e]; simp [isFree, Param.free, Param.input, Param.output]
  · simp [Mem.ok, Mem.room, widen, block, Block.aligned]; decide
  · simp [Ptr.apart]
  · intro _ _ _ _ _ _ _ h k hk
    simp only [e, args, Param.input, Param.output, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or,
      Param.buffer.injEq, Val.ptr.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ <;> first | omega | exact .inr ⟨_, at' rfl ((Nat.zero_add k).symm ▸ hk)⟩
  · simp only [List.map, ← Top.encode_word, ← read (b := 1) rfl (Nat.le_refl _), ← read (b := 2) rfl (Nat.le_refl _), ← read (b := 3) rfl (Nat.le_refl _),
      ← read (b := 3) rfl (Nat.zero_le _)]
    rfl

/-- Absorbing into a state that lies at the start of an object of 256 bytes. -/
theorem larger_object [Perm] {Is} (h : Sha3.Proper Is) : let μ := Sha3.absorbing Is
    let g : Sig := { μ.sig with params := μ.sig.params.set 1 (.input 1) }
    let args : List Val := [.ptr ⟨0, 0, 256, 0⟩, .ptr ⟨1, 0, 1, 0⟩, .int 1]
    ∃ m ins, m.extent 0 = 256 ∧ Like μ.sig g ∧ Meaning.Admits { μ with sig := g } ⟨[], []⟩ m args ins ∧ g.First args := by
  intro μ g args
  let i := Sha3.fresh (136, 6)
  let c : Case := ⟨#[⟨(cells (i[0]! ++ (List.replicate 4 0 : Bytes) ++ i[1]! ++ (List.replicate 36 0 : Bytes))).toArray, true, 8, none, 0⟩, ⟨#[.byte 7], true, 1, none, 0⟩], args, i ++ [[7], Top.word 1]⟩
  have k : (valid ⟨[], []⟩ g c && first g args) = true := by kernel_rfl
  rw [Bool.and_eq_true] at k
  exact ⟨c.mem, _, by decide +kernel, ⟨rfl, rfl, by simp [μ, g, Sha3.absorbing, Sha3.object, isFree, Param.free, Param.input]⟩,
    valid_ok (μ := { μ with sig := g }) k.1 ⟨⟨_, by decide, _, h.1 (136, 6) (by decide)⟩, by decide⟩, first_ok k.2⟩

/-- Spans that hold bytes lie in their buffer. -/
theorem holds_inside {n l x o} (h : Holds n l x o) : ∀ s ∈ l, s.2 ≤ n ∨ s.2 ≤ s.1 := fun s hs => by
  obtain ⟨b, -, e⟩ := List.mem_map.1 (h.2.2.1 ▸ List.mem_map_of_mem hs : view x s ∈ o.map cells)
  refine Classical.byContradiction fun c => ?_
  have : Cell.unset ∈ cells b := e ▸ List.mem_map.2 ⟨s.2 - s.1 - 1, List.mem_range.2 (by omega), by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by have := h.1; omega)]; rfl⟩
  obtain ⟨_, -, q⟩ := List.mem_map.1 this
  cases q

variable [Perm] in
theorem kem_inside {K : Kem.Keys} {t f μ} (a : Kem.api K t f μ)
    (k : ∀ s ∈ [Spec.Kem.p512, Spec.Kem.p768, Spec.Kem.p1024], inside (Kem.reads (Kem.ekRoom s) (K.ek s)) ∧ inside (Kem.reads (Kem.dkRoom s) (K.dk s))) :
    ∀ x ∈ μ.sig.params, inside x := by
  obtain ⟨s, hs, e, he, -, rfl⟩ := a
  have := k s.2 (List.mem_map_of_mem (f := Prod.snd) hs)
  simp only [Kem.functions, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Kem.keygen, Kem.encaps, Kem.decaps, Kem.prepareEk, Kem.prepareDk, Kem.keygenPrepared, Kem.encapsPrepared, Kem.decapsPrepared, Kem.sig, this] <;>
    simp [inside, Param.input, Param.output, Kem.fills]

variable [Perm] in
theorem dsa_inside {K : Dsa.Keys} {t f μ} (a : Dsa.api K t f μ) (k : ∀ s ∈ [Spec.Dsa.mldsa44, Spec.Dsa.mldsa65, Spec.Dsa.mldsa87],
    inside (Dsa.kept (Dsa.signerBytes s) (K.signer s)) ∧ inside (Dsa.kept (Dsa.verifierBytes s) (K.verifier s))) : ∀ x ∈ μ.sig.params, inside x := by
  obtain ⟨-, rfl⟩ | ⟨s, hs, e, he, -, rfl⟩ := a
  · simp [Dsa.muC, Dsa.fn, inside, Param.input, Param.output, Param.free]
  have := k s.2 (List.mem_map_of_mem (f := Prod.snd) hs)
  simp only [Dsa.functions, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Dsa.keygen, Dsa.signC, Dsa.signMuC, Dsa.verifyMessage, Dsa.verifyMuC, Dsa.prepareSk, Dsa.keygenPrepared, Dsa.signPrepared, Dsa.signPreparedMu,
      Dsa.preparePk, Dsa.verifyPrepared, Dsa.verifyPreparedMu, Dsa.fn, this] <;>
    simp [inside, Param.input, Param.output, Param.free, Dsa.made]

variable [Perm] in
theorem sha3_inside {Is t f μ} (a : Sha3.api Is t f μ) : ∀ x ∈ μ.sig.params, inside x := by
  obtain ⟨-, rfl⟩ | ⟨-, n, -, rfl⟩ := a <;> simp [Sha3.absorbing, Sha3.squeezing, Sha3.object, inside, Param.output, Param.free] <;> omega

/-! ## The open parts hold no secret -/

/-- Argument, first byte and end. -/
abbrev Secret := Nat × Nat × Nat
def all (j : Nat) : Secret := (j, 0, 2 ^ 64)

def avoids (l : List Part) (s : List Secret) : Bool := l.all fun a => s.all fun x => a.j != x.1 || x.2.2 ≤ a.lo || a.hi.any (· ≤ x.2.1)

/-- For each function, what must not be open before the call and after it. -/
def secrets : List (String × List Secret × List Secret) :=
  ([("512", 2), ("768", 3), ("1024", 4)].flatMap fun (s, k) =>
    let dk (j : Nat) : List Secret := [(j, 0, 384 * k), (j, 768 * k + 64, 2 ^ 64)]
    [("keygen", [all 0, all 1, all 2], [all 1, all 2]), ("encaps", [all 0, all 1, all 3], [all 1, all 3]), ("decaps", all 0 :: dk 2, all 0 :: dk 2),
      ("prepare_ek", [all 0], []), ("prepare_dk", all 0 :: dk 1, all 0 :: dk 1), ("keygen_prepared", [all 0, all 1, all 2], [all 1, all 2]),
      ("encaps_prepared", [all 0, all 1, all 3], [all 1, all 3]), ("decaps_prepared", [all 0, all 2], [all 0, all 2])].map fun e => ("fastpq_mlkem" ++ s ++ "_" ++ e.1, e.2)) ++
  (["44", "65", "87"].flatMap fun s =>
    let sk : List Secret := [(1, 32, 64), (1, 128, 2 ^ 64)]
    let kept : List Secret := (1, 0, 32) :: sk
    [("keygen", [all 0, all 1, all 2], [all 1, all 2]), ("sign", all 0 :: all 6 :: sk, all 0 :: all 6 :: sk), ("sign_mu", all 0 :: all 3 :: sk, all 0 :: all 3 :: sk),
      ("prepare_sk", all 0 :: sk, all 0 :: sk), ("keygen_prepared", [all 0, all 1, all 2], [all 1, all 2]),
      ("sign_prepared", all 0 :: all 6 :: kept, all 0 :: all 6 :: kept), ("sign_prepared_mu", all 0 :: all 3 :: kept, all 0 :: all 3 :: kept),
      ("prepare_pk", [all 0], [])].map fun e => ("fastpq_mldsa" ++ s ++ "_" ++ e.1, e.2)) ++
  ("fastpq_mldsa_mu", [all 0], []) :: ["fastpq_sha3_absorb", "fastpq_sha3_squeeze"].map fun f =>
    let state : List Secret := [(0, 0, 200), (0, 220, 2 ^ 64), all 1]
    (f, state, state)

theorem any_target (t f : String) : remaining t (f ++ t) = remaining "" f := by
  have (s : String) : ∀ l : List (String × Open), (l.map fun e => (s ++ "_" ++ e.1 ++ "_" ++ t, e.2)).lookup (f ++ t) =
      (l.map fun e => (s ++ "_" ++ e.1 ++ "_" ++ "", e.2)).lookup f := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.lookup_cons, ih, String.append_empty, show ∀ g, (f ++ t == g ++ t) = (f == g) by simp [Bool.beq_eq_decide_eq]]
  simp only [remaining, List.lookup_append, this]

theorem closed (t : String) : ∀ e ∈ secrets,
    (avoids (remaining t (e.1 ++ "_" ++ t)).before e.2.1 && avoids (remaining t (e.1 ++ "_" ++ t)).after e.2.2) = true := by
  simp only [any_target]
  decide +kernel

theorem unnamed : (remaining "avx2" "other").before.isEmpty = true := by decide +kernel

/-- Under `HoldsTr`, prepared keys that agree on their first span come from keys with the same tr, and the span covers the open part. -/
theorem tr_held [Perm] {K : MlDsa.Keys} (h : K.HoldsTr) {P sk sk' i} (a : K.Signer P sk i) (b : K.Signer P sk' i) :
    MlDsa.part sk 64 64 = MlDsa.part sk' 64 64 ∧ i[0]!.drop 32 = MlDsa.part sk 64 64 ∧ (K.signer P).head? = some (32, 128) :=
  ⟨(h P sk i a).2.symm.trans (h P sk' i b).2, (h P sk i a).2, (h P sk i a).1⟩

/-! ## Functions that leave bytes of a secret -/

open Tells Spec Spec.Keccak

/-- The function copies 16 bytes from offset `o` of argument `j` into an object that it does not clear, and then does anything. -/
def leaky (n j o k : Nat) (rest : Code) : Func :=
  ⟨n, n + (k + 1), .seq (.scope n (.num 16) 1 (.copy false (.get n) (.step 1 Top.u64 (.get j) (.num o)) (.num 16))) rest⟩

theorem leaky_leaves {P : Program} {X Λ f j o k rest m args e n l r} {p : Ptr} {c : List UInt8} (hf : P.funcs.lookup f = some (leaky args.length j o k rest))
    (hj : args[j]? = some (.ptr p)) (ho : o < 2 ^ 64) (lo : p.lo ≤ p.off) (ok : m.ok (plus p o) 16 1 = true) (hc : m.read (plus p o) 16 = bytes c)
    (h : Run P X Λ (.call f args) #[] m e #[] n l r) : (large r).getLast? = some (bytes c).toArray := by
  have lt := Api.blk_lt ok
  have len : (bytes c).length = 16 := by rw [← hc]; simp
  have hi := ((Mem.ok_iff ..).1 ok).2.2.1
  have jn := (List.getElem?_eq_some_iff.1 hj).1
  cases h with
  | outside q => cases q.symm.trans hf
  | inside q _ _ h =>
    cases q.symm.trans hf
    let v0 := args.toArray ++ Array.replicate (args.length + (k + 1) - args.length) Val.unset
    let v := v0.setIfInBounds args.length (.ptr ⟨m.size, 0, 16, 0⟩)
    obtain ⟨r1, body⟩ := (Api.ev_copy (A := P) (X := X) (Λ := Λ) (v := v) (m := m.push ⟨.replicate 16 .unset, true, 1, none, 0⟩) (p := ⟨m.size, 0, 16, 0⟩)
      (Api.ev_get (x := args.length) (by simp [v, v0]) nofun) (Api.ev_step (Api.ev_get (x := j) (by
        rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact frame_at hj) nofun) lo (by simp only [plus] at hi; omega) ho)
      (Nat.ne_of_gt lt) (Api.room_new rfl) (Api.ok_push ok) ((Mem.read_push_ne _ _ _ _ (Nat.ne_of_lt lt)).trans hc)).run
    have size : Run P X Λ (.code (.num 16)) v0 m (.ok [.int 16]) _ m ([] ++ []) [] := .op (e := .ok _) rfl .nil rfl
    have first := Run.scope (x := args.length) size (by simp [v0]) body
    rw [body.flat rfl, Api.freed_written m 1 len] at first
    cases h with
    | seq u => obtain ⟨-, -, -, -, rfl⟩ := first.det u; simp [large, len]
    | op o | opJump o => cases o
    | jump z u => rcases z with ⟨_, z⟩ | ⟨_, _, z⟩ | ⟨_, _, _, z⟩ | ⟨_, z⟩ <;> cases z; cases (first.det u).1

/-- The part of the claims on what is left. -/
def Claimed (P : Program) (api : Perm → String → Meaning → Prop) (opened : String → Open) : Prop := ∃ R, Blind P R api ∧ Clears P R api opened

theorem claimed {B : Build} {api opened} (h : B.Cleared api opened) : Claimed (Top.linked B.text) api opened ∧ B.Proved api :=
  let ⟨P, C, R, a, b, c, d, e⟩ := h; ⟨⟨R.at, d, e⟩, P, C, R, a, b, c, d⟩

theorem tidy {B : Build} {t} (h : B.Tidy t) : (∃ K, Claimed (Top.linked B.text) (fun _ => MlKem.api K t) (remaining t)) ∧
    (∃ K, K.HoldsTr ∧ Claimed (Top.linked B.text) (fun _ => MlDsa.api K t) (remaining t)) ∧
    ∃ Is, Sha3.Proper Is ∧ Claimed (Top.linked B.text) (fun _ => Sha3.api Is t) (remaining t) :=
  ⟨h.1.imp fun _ x => (claimed x).1, h.2.1.imp fun _ x => ⟨x.1, (claimed x.2).1⟩, h.2.2.imp fun _ x => ⟨x.1, (claimed x.2).1⟩⟩

/-- What is refuted below for the contracts on lists is refuted for the claims. -/
theorem on_lists {P t o} : ((∃ K, Claimed P (fun _ => MlKem.api K t) o) → ∃ K, Claimed P (fun _ => Kem.api K t) o) ∧
    ((∃ K, Claimed P (fun _ => MlDsa.api K t) o) → ∃ K, Claimed P (fun _ => Dsa.api K t) o) :=
  ⟨fun ⟨K, R, a, b⟩ => ⟨_, R, a.matches (Twin.Kem.lowered K t), b.matches (Twin.Kem.lowered K t)⟩,
    fun ⟨K', R, a, b⟩ => let ⟨K, h⟩ := Twin.Dsa.keys_down K'; ⟨K, R, a.matches (Twin.Dsa.matching h t).2, b.matches (Twin.Dsa.matching h t).2⟩⟩

def hide : Param → Param
  | .buffer n a i o j _ => .buffer n a i o j false
  | a => a

theorem hidden_call {g : Sig} {P : Program} {m args ins} (a : P.Loaded m ∧ Sig.Fits { g with params := g.params.map hide } m args ∧ Sig.Plain { g with params := g.params.map hide } m args ∧
    Sig.inCells { g with params := g.params.map hide } m args = ins) : P.Loaded m ∧ g.Fits m args ∧ g.Plain m args ∧ g.inCells m args = ins := by
  obtain ⟨a, ⟨len, l, e, b⟩, c, d⟩ := a
  simp only [List.zip_map_left, List.mapM_map, Sig.inCells, List.flatMap_map, List.length_map] at len e d
  refine ⟨a, ⟨len, l, ?_, b⟩, fun n al i o j pub p h => c n al i o j false p ?_, ?_⟩
  · rw [← e]; congr; funext ⟨x, y⟩; cases x <;> cases y <;> rfl
  · rw [List.zip_map_left]; exact List.mem_map_of_mem (f := Prod.map hide id) h
  · rw [← d, Sig.inCells]; congr; funext ⟨x, y⟩; cases x <;> cases y <;> rfl

/-- Two calls that agree on the leakage and the open parts, and differ in the bytes that are copied. -/
theorem left {P api opened f j o k rest} {μ : Meaning} {b b' : List (Bytes × Bool)} (claim : Claimed P api opened) (hf : P.funcs.lookup f = some (leaky b.length j o k rest))
    (m : api nought f μ) (hg : μ.sig.params.map hide = b.map param) (len : b'.map (fun x => (x.1.length, x.2)) = b.map fun x => (x.1.length, x.2))
    (pre : μ.pre (inputs b)) (pre' : μ.pre (inputs b')) (seen : μ.seen (inputs b) = μ.seen (inputs b'))
    (before : ∀ x ∈ (opened f).before, ∀ i, x.lo ≤ i → x.hi.all (i < ·) = true → b[x.j]!.1[i]? = b'[x.j]!.1[i]?)
    (after : ∀ x ∈ (opened f).after, x.j = 0 ∧ b[0]!.2 = true ∧ ¬μ.fails (inputs b) ∧ ¬μ.fails (inputs b') ∧
      ∀ u u', μ.post (inputs b) u → μ.post (inputs b') u' → u[0]! = u'[0]!)
    (hj : j < b.length) (ho : o + 16 ≤ b[j]!.1.length ∧ o < 2 ^ 64) (differ : (b[j]!.1.drop o).take 16 ≠ (b'[j]!.1.drop o).take 16) : False := by
  obtain ⟨R, ⟨_, blind⟩, clears⟩ := claim
  obtain ⟨⟨X, Λ, ok⟩, clears⟩ := clears nought
  have at' {c : List (Bytes × Bool)} (len : c.map (fun x => (x.1.length, x.2)) = b.map fun x => (x.1.length, x.2)) :
      c.length = b.length ∧ c.map param = b.map param ∧ ∀ i : Nat, c[i]!.1.length = b[i]!.1.length ∧ c[i]!.2 = b[i]!.2 := by
    have l : c.length = b.length := by simpa using congrArg List.length len
    refine ⟨l, by
      unfold param; simpa [Function.comp_def] using congrArg (List.map fun x : Nat × Bool => if x.2 then Param.output x.1 else .input x.1) len, fun i => ?_⟩
    have := congrArg (·[i]?) len
    by_cases c : i < b.length
    · simpa [c, l ▸ c] using this
    · simp [c, l ▸ c]
  have cellAt {c : List (Bytes × Bool)} {i} (h : i < c.length) (k) : (memory P c).cell (P.data.length + i) k = (cells c[i]!.1).getD k .unset := by
    simp [Mem.cell, block h, -List.getElem!_eq_getElem?_getD]
  have arg {i n al u v w pub p} (e : (μ.sig.params.zip (pointers P b))[i]? = some (.buffer n al u v w pub, .ptr p)) : i < b.length ∧ p = place P b i := by
    have := (List.getElem?_zip_eq_some.1 e).2
    have lt : i < b.length := by simpa [pointers] using (List.getElem?_eq_some_iff.1 this).1
    exact ⟨lt, by simpa [pointers, lt] using this.symm⟩
  have run {c : List (Bytes × Bool)} (len : c.map (fun x => (x.1.length, x.2)) = b.map fun x => (x.1.length, x.2)) (pre : μ.pre (inputs c)) :
      ∃ e m' l r, μ.Admits P (memory P c) (pointers P b) (inputs c) ∧ Run P X Λ (.call f (pointers P b)) #[] (memory P c) e #[] m' l r ∧
      (large r).getLast? = some (cells ((c[j]!.1.drop o).take 16)).toArray ∧
      (b[0]!.2 = true → ¬μ.fails (inputs c) → ∃ u, μ.post (inputs c) u ∧ ∀ i, m'.cell P.data.length i = (cells u[0]!).getD i .unset) := by
    obtain ⟨l, hp, sz⟩ := at' len
    rw [show pointers P b = pointers P c by simp only [pointers, place, l, sz]]
    obtain ⟨c1, c2, c3, c4⟩ := hidden_call (called (P := P) (g := { μ.sig with params := μ.sig.params.map hide }) (hg.trans hp.symm))
    obtain ⟨v, m', t, ev, -, res, -, fm, -⟩ := blind nought X Λ (fun f μ r => ⟨(ok f μ r).1, (ok f μ r).2.1⟩) f μ m μ.sig (like_refl _) _ _ _ c1 c2 c3 c4 pre
    obtain ⟨r, h⟩ := ev.run
    have room' : o + 16 ≤ c[j]!.1.length := (sz j).1 ▸ ho.1
    refine ⟨_, m', t, r, ⟨c1, c2, c3, c4, pre⟩, h, ?_, fun out good => ?_⟩
    · have := leaky_leaves (c := ((c[j]!.1.drop o).take 16).map UInt8.ofBitVec) (by simpa [pointers, l] using hf) (by simp [pointers, l, hj]) ho.2 (Nat.le_refl _)
        ((Mem.room_iff ..).1 (room (P := P) (l ▸ hj) room')).1 (List.ext_getElem (by simp [-List.getElem!_eq_getElem?_getD]; omega) fun i h1 _ => by
          have lt : o + i < c[j]!.1.length := by simp at h1; omega
          simpa [Mem.read, plus, place, bytes, -List.getElem!_eq_getElem?_getD] using cell (P := P) (l ▸ hj) lt) h
      simpa only [bytes, cells, List.map_map, Function.comp_def] using this
    · obtain ⟨outs, p, q, -⟩ := res.resolve_right fun x => good x.2.1
      refine ⟨outs, p, fun i => ?_⟩
      obtain ⟨x, c, rfl⟩ := List.exists_cons_of_length_pos (show 0 < c.length by omega)
      have out : x.2 = true := (sz 0).2.trans out
      have ex : m'.extent P.data.length = x.1.length := by
        have := congrArg (Option.map (·.1)) (fm P.data.length)
        have z := block (P := P) (b := x :: c) (i := 0) (by simp)
        simp only [form, Nat.add_zero, Option.map_map] at this z
        rw [z] at this
        exact (congrArg (·.getD 0) this).trans (show (cells x.1).toArray.size = x.1.length by simp [cells])
      obtain ⟨a, s, e, ha, -⟩ := List.map_eq_cons_iff.1 (hg.trans hp.symm)
      cases a <;> simp only [hide, param, out, ite_true, Param.output, reduceCtorEq, Param.buffer.injEq] at ha
      obtain ⟨-, -, -, rfl, -⟩ := ha
      have : (outs.map cells).head? = some (m'.read ⟨P.data.length, 0, x.1.length, 0⟩ x.1.length) := by
        rw [← q]; simp [Sig.outCells, e, pointers, List.range_succ_eq_map, place, spanCells, plus]
      cases outs with
      | nil => cases this
      | cons y _ =>
        rw [List.getElem!_cons_zero, show cells y = _ from Option.some.inj this]
        by_cases c : i < x.1.length
        · simp [Mem.read, c]
        · rw [cell_outside (by omega)]; simp [Mem.read, c]
  obtain ⟨_, _, _, _, ad, h, g, c⟩ := run rfl pre
  obtain ⟨_, _, _, _, ad', h', g', c'⟩ := run len pre'
  have := clears X Λ ok f μ m μ.sig (like_refl _) _ _ _ _ _ _ _ _ _ _ _ _ _ ad ad'
    (fun _ _ _ _ _ _ _ z _ => let ⟨_, e⟩ := List.mem_iff_getElem?.1 z; (arg e).2 ▸ rfl) (by simp [memory, (at' len).1]) seen
    (fun x hx _ _ _ _ _ _ _ e _ i lo hi => by
      obtain ⟨lt, rfl⟩ := arg e
      simp only [place, cellAt lt, cellAt ((at' len).1 ▸ lt), cells, List.getD_eq_getElem?_getD, List.getElem?_map, before x hx i lo hi])
    (fun x hx _ _ _ _ _ _ _ e _ i _ _ => by
      obtain ⟨z, out, a, a', same⟩ := after x hx
      obtain ⟨u, p, k⟩ := c out a
      obtain ⟨u', p', k'⟩ := c' out a'
      obtain ⟨-, rfl⟩ := arg e
      simp only [place, z, Nat.add_zero, k, k', same _ _ p p']) h h'
  rw [this, g'] at g
  exact differ (cells_inj (by simpa using g)).symm

variable {P : Program} {k : Nat} {rest : Code} {t : String}

def kems : List (String × Kem.Params) := [("512", Kem.p512), ("768", Kem.p768), ("1024", Kem.p1024)]
def dsas : List (String × Dsa.Params) := [("44", Dsa.mldsa44), ("65", Dsa.mldsa65), ("87", Dsa.mldsa87)]

/-- The buffers agree on the parts. -/
def agree (l : List Part) (b b' : List (Bytes × Bool)) : Bool := l.all fun x =>
  let cut (s : Bytes) := (x.hi.elim s s.take).drop x.lo
  cut b[x.j]!.1 == cut b'[x.j]!.1

theorem agree_ok {l b b'} (h : agree l b b' = true) : ∀ x ∈ l, ∀ i, x.lo ≤ i → x.hi.all (i < ·) = true → b[x.j]!.1[i]? = b'[x.j]!.1[i]? := fun x hx i lo hi => by
  have := congrArg (·[i - x.lo]?) (eq_of_beq (List.all_eq_true.1 h x hx))
  cases e : x.hi <;> simp only [e, Option.elim, List.getElem?_drop, Nat.add_sub_cancel' lo, Option.all_some, decide_eq_true_eq] at this hi
  · exact this
  · simpa only [List.getElem?_take, hi, ite_true] using this

theorem ends (s : Kem.Params) (ρ) : @Kem.Ends nought s ρ := ⟨fun _ _ => (Math.Kem.accepted (fun _ => 0) 256).take 256, fun _ _ _ _ => by
  unfold Kem.SampleNTT shake128
  rw [sponge_nought]
  exact Math.Kem.sample_of (by decide +kernel)⟩

/-- Key generation leaves the first bytes of the seed. -/
theorem kem_keygen {K} : ∀ s ∈ kems, P.funcs.lookup ("fastpq_mlkem" ++ s.1 ++ "_" ++ "keygen" ++ "_" ++ t) = some (leaky 3 2 0 k rest) →
    ¬Claimed P (fun _ : Perm => Kem.api K t) (remaining t) := by
  intro s hs hf claim
  have z : ∀ d, @Kem.seeds nought s.2 d = @Kem.seeds nought s.2 [] := fun _ => by simp only [Kem.seeds, Kem.G, sha3, sponge_nought]
  have o : let o := remaining "" ("fastpq_mlkem" ++ s.1 ++ "_" ++ "keygen" ++ "_"); o.before.isEmpty = true ∧ ∀ x ∈ o.after, x.j = 0 := by clear * - hs; revert s; decide +kernel
  refine left (μ := @Kem.keygen nought s.2) (b := seeded (Kem.ekSize s.2) (Kem.dkSize s.2) 64 0) (b' := seeded (Kem.ekSize s.2) (Kem.dkSize s.2) 64 1) claim hf
    ⟨s, hs, _, List.mem_cons_self .., rfl, rfl⟩ (by simp [Kem.keygen, Kem.sig, seeded, param, zeros, hide, Param.output, Param.input]) (by simp [seeded]) (ends ..) (ends ..)
    (by simp [Meaning.seen, Sig.inPublic, Kem.keygen, Kem.sig, Param.output, Param.input, inputs, seeded, z]) (by simp [any_target, List.isEmpty_iff.1 o.1])
    (fun x hx => ⟨o.2 x (any_target .. ▸ hx), rfl, id, id, fun u u' ⟨A, a, e⟩ h' => ?_⟩) (by simp [seeded]) (by simp [seeded, zeros]) (show ((zeros _).set 0 1).take 16 ≠ ((zeros _).set 1 1).take 16 by decide)
  refine (@Kem.Tight.KeyGen.unique nought _ _ _ u[0]! _ _ _ ⟨A, by rwa [z] at a ⊢, Prod.ext ?_ rfl⟩ h').1
  rw [show u[0]! = _ from congrArg Prod.fst e]
  simp only [Kem.keyGenWith, Kem.pkeKeyGen, z]

def encapsulating (s : Kem.Params) (o : Nat) : List (Bytes × Bool) :=
  [(zeros (Kem.ctSize s), true), (zeros 32, true), (zeros (Kem.ekSize s), false), ((zeros 32).set o 1, false)]

/-- Encapsulation leaves the first bytes of the message. -/
theorem kem_encaps {K} : ∀ s ∈ kems, P.funcs.lookup ("fastpq_mlkem" ++ s.1 ++ "_" ++ "encaps" ++ "_" ++ t) = some (leaky 4 3 0 k rest) →
    ¬Claimed P (fun _ : Perm => Kem.api K t) (remaining t) := by
  intro s hs hf claim
  have o : let o := remaining "" ("fastpq_mlkem" ++ s.1 ++ "_" ++ "encaps" ++ "_"); agree o.before (encapsulating s.2 0) (encapsulating s.2 1) = true ∧ o.after.isEmpty = true := by
    clear * - hs; revert s; decide +kernel
  exact left (μ := @Kem.encaps nought s.2) (b := encapsulating s.2 0) (b' := encapsulating s.2 1) claim hf ⟨s, hs, _, .tail _ (.head _), rfl, rfl⟩
    (by simp [Kem.encaps, Kem.sig, encapsulating, param, zeros, hide, Param.output, Param.input]) (by simp [encapsulating]) (ends ..) (ends ..)
    (by simp [Meaning.seen, Sig.inPublic, Kem.encaps, Kem.sig, Param.output, Param.input, inputs, encapsulating]) (any_target .. ▸ agree_ok o.1)
    (by simp [any_target, List.isEmpty_iff.1 o.2]) (by simp [encapsulating]) (by simp [encapsulating, zeros]) (show ((zeros 32).set 0 1).take 16 ≠ ((zeros 32).set 1 1).take 16 by decide)

def decapsulating (s : Kem.Params) (o : Nat) : List (Bytes × Bool) :=
  [(zeros 32, true), (zeros (Kem.ctSize s), false), ((zeros (Kem.dkSize s)).set o 1, false)]

/-- Decapsulation leaves the first bytes of the key, or of z. -/
theorem kem_decaps {K} : ∀ s ∈ kems, ∀ o ∈ [0, 768 * s.2.k + 64], P.funcs.lookup ("fastpq_mlkem" ++ s.1 ++ "_" ++ "decaps" ++ "_" ++ t) = some (leaky 3 2 o k rest) →
    ¬Claimed P (fun _ : Perm => Kem.api K t) (remaining t) := by
  intro s hs o ho hf claim
  have h : let r := remaining "" ("fastpq_mlkem" ++ s.1 ++ "_" ++ "decaps" ++ "_"); agree r.before (decapsulating s.2 o) (decapsulating s.2 (o + 1)) = true ∧ r.after.isEmpty = true ∧
      Kem.publicPart s.2 ((zeros (Kem.dkSize s.2)).set o 1) = Kem.publicPart s.2 ((zeros (Kem.dkSize s.2)).set (o + 1) 1) ∧
      (o + 16 ≤ (decapsulating s.2 o)[2]!.1.length ∧ o < 2 ^ 64) ∧ ((decapsulating s.2 o)[2]!.1.drop o).take 16 ≠ ((decapsulating s.2 (o + 1))[2]!.1.drop o).take 16 := by
    clear * - hs ho; revert o; revert s; decide +kernel
  exact left (μ := @Kem.decaps nought s.2) (b := decapsulating s.2 o) (b' := decapsulating s.2 (o + 1)) claim hf ⟨s, hs, _, .tail _ (.tail _ (.head _)), rfl, rfl⟩
    (by simp [Kem.decaps, Kem.sig, decapsulating, param, zeros, hide, Param.output, Param.input]) (by simp [decapsulating]) (ends ..) (ends ..)
    (congrArg ([_] ++ [·]) h.2.2.1) (any_target .. ▸ agree_ok h.1)
    (by simp [any_target, List.isEmpty_iff.1 h.2.1]) (by simp [decapsulating]) h.2.2.2.1 h.2.2.2.2

theorem dsa_keygen {K} : ∀ s ∈ dsas, P.funcs.lookup ("fastpq_mldsa" ++ s.1 ++ "_" ++ "keygen" ++ "_" ++ t) = some (leaky 3 2 0 k rest) →
    ¬Claimed P (fun _ : Perm => Dsa.api K t) (remaining t) := by
  intro s hs hf claim
  have full (x) : ¬@Dsa.FallsShort nought s.2 x := fun p => p ⟨fun _ _ _ _ => by unfold shake128; rw [sponge_nought]; decide +kernel, fun _ _ => by
    unfold shake256; rw [sponge_nought]
    exact (by decide +kernel : ∀ s ∈ dsas, 256 ≤ (Math.Dsa.halves s.2.η (take (fun _ => 0) 544)).length) s hs⟩
  have o : let o := remaining "" ("fastpq_mldsa" ++ s.1 ++ "_" ++ "keygen" ++ "_"); o.before.isEmpty = true ∧ ∀ x ∈ o.after, x.j = 0 := by clear * - hs; revert s; decide +kernel
  refine left (μ := @Dsa.keygen nought s.2) (b := seeded (Dsa.pkBytes s.2) (Dsa.skBytes s.2) 32 0) (b' := seeded (Dsa.pkBytes s.2) (Dsa.skBytes s.2) 32 1) claim hf
    (.inr ⟨s, hs, _, List.mem_cons_self .., rfl, rfl⟩) (by simp [Dsa.keygen, Dsa.fn, seeded, param, zeros, hide, Param.output, Param.input]) (by simp [seeded]) trivial trivial
    (by simp [Meaning.seen, Sig.inPublic, Dsa.keygen, Dsa.fn, Param.output, Param.input, inputs, seeded, Dsa.generating, Dsa.seeds, Dsa.H, shake256Take, shake256, sponge_nought])
    (by simp [any_target, List.isEmpty_iff.1 o.1]) (fun x hx => ⟨o.2 x (any_target .. ▸ hx), rfl, id, id, fun u u' h h' => ?_⟩) (by simp [seeded]) (by simp [seeded, zeros])
    (show ((zeros _).set 0 1).take 16 ≠ ((zeros _).set 1 1).take 16 by decide)
  have a := (h.resolve_right fun p => full _ p.2.1).2
  have b := (h'.resolve_right fun p => full _ p.2.1).2
  have : ∀ x y, @Dsa.keyGenInternal nought s.2 x = @Dsa.keyGenInternal nought s.2 y := fun _ _ => by
    simp only [Dsa.keyGenInternal, Dsa.H, shake256Take, shake256, sponge_nought]
  exact congrArg Prod.fst (Option.some.inj (a.symm.trans ((this ..).trans b)))

def sk (s : Dsa.Params) (o : Nat) : Bytes := (zeros (Dsa.skBytes s)).set o 1
def signing (s : Dsa.Params) (o : Nat) : List (Bytes × Bool) :=
  [(zeros (Dsa.sigBytes s), true), (sk s o, false), (zeros 64, false), (zeros 32, false)]

/-- Signing leaves the first bytes of K. -/
theorem dsa_sign {K} : ∀ s ∈ dsas, P.funcs.lookup ("fastpq_mldsa" ++ s.1 ++ "_" ++ "sign_mu" ++ "_" ++ t) = some (leaky 4 1 32 k rest) →
    ¬Claimed P (fun _ : Perm => Dsa.api K t) (remaining t) := by
  intro s hs hf claim
  have h : let r := remaining "" ("fastpq_mldsa" ++ s.1 ++ "_" ++ "sign_mu" ++ "_"); agree r.before (signing s.2 32) (signing s.2 33) = true ∧ r.after.isEmpty = true ∧
      (32 + 16 ≤ (signing s.2 32)[1]!.1.length ∧ 32 < 2 ^ 64) ∧ ((signing s.2 32)[1]!.1.drop 32).take 16 ≠ ((signing s.2 33)[1]!.1.drop 32).take 16 ∧
      Math.Dsa.part (sk s.2 32) 0 32 = Math.Dsa.part (sk s.2 33) 0 32 ∧ (sk s.2 32).drop 128 = (sk s.2 33).drop 128 := by
    clear * - hs; revert s; decide +kernel
  have d (n : Nat) : (sk s.2 32).drop (128 + n) = (sk s.2 33).drop (128 + n) := by rw [← List.drop_drop, ← List.drop_drop, h.2.2.2.2.2]
  have short : Dsa.shortOf s.2 (sk s.2 32) = Dsa.shortOf s.2 (sk s.2 33) := funext fun _ => by simp only [Dsa.shortOf, Math.Dsa.part, d]
  have range : Dsa.InRange s.2 (sk s.2 32) = Dsa.InRange s.2 (sk s.2 33) := by unfold Dsa.InRange; rw [short]
  have keys {a b : Dsa.SecretKey} (h1 : a.s1 = b.s1) (h2 : a.s2 = b.s2) (h3 : a.t0 = b.t0) :
      @Dsa.attempt nought s.2 a = @Dsa.attempt nought s.2 b ∧ @Dsa.firstRefused nought s.2 a = @Dsa.firstRefused nought s.2 b := by
    cases a; cases b; cases h1; cases h2; cases h3; exact ⟨rfl, rfl⟩
  obtain ⟨tried, refused⟩ := keys (a := Dsa.skDecode s.2 (sk s.2 32)) (b := Dsa.skDecode s.2 (sk s.2 33)) (by simp only [Dsa.skDecode, h.2.2.2.2.2])
    (by simp only [Dsa.skDecode, d]) (by simp only [Dsa.skDecode, d])
  have hash (x y) : @Dsa.H nought x 64 = @Dsa.H nought y 64 := by simp only [Dsa.H, shake256Take, shake256, sponge_nought]
  refine left (μ := @Dsa.signMuC nought s.2) (b := signing s.2 32) (b' := signing s.2 33) claim hf (.inr ⟨s, hs, _, .tail _ (.tail _ (.head _)), rfl, rfl⟩)
    (by simp [Dsa.signMuC, Dsa.fn, signing, sk, param, zeros, hide, Param.output, Param.input]) (by simp [signing, sk]) trivial trivial ?_ (any_target .. ▸ agree_ok h.1)
    (by simp [any_target, List.isEmpty_iff.1 h.2.1]) (by simp [signing]) h.2.2.1 h.2.2.2.1
  refine congrArg ([] ++ ·) (show @Dsa.opening s.2 (sk s.2 32) ++ @Dsa.attempts nought s.2 (sk s.2 32) _ _ = @Dsa.opening s.2 (sk s.2 33) ++ @Dsa.attempts nought s.2 (sk s.2 33) _ _ from ?_)
  unfold Dsa.opening Dsa.attempts
  dsimp only
  rw [short, range, tried, refused, h.2.2.2.2.1, hash _ (Math.Dsa.part (sk s.2 33) 32 32 ++ zeros 32 ++ zeros 64)]
  rfl

end PQ.Leaving
