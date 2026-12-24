import NistP.Cores.A64P384.Base
import NistP.Kernel.For.ArmLanes
/-! # The look-ups in two steps: for each row an index and a sign, a byte each, and then the entry of its table -/
namespace NistP.Routines.A64.Base384
open Isa Isa.Sym NistP.Word Isa.Word NistP.Arith NistP.Sched NistP.Cores.P384Adx NistP.Models.P384Adx

/-- Function `r` gives the bytes of the 48 rows, and function `b + s` reads table `s`. -/
def rowsFn (r b : Nat) : Fn := ⟨8, .app r (nodes 0 8) 96 :: (List.range 48).map fun i => .app (b + i % 4) [.n (8 + 2 * i), .n (9 + 2 * i)] 12, nodes 104 576⟩

def sign (neg : Bool) : W := if neg then 255 else 0

/-- Bits 0 to 7 of `v` are the teeth of a row, the top one last, and bit 8 says that the result is negated.  All columns but the highest are negated. -/
def place (v : Nat) : Nat := index v (v.testBit 7) ((List.range 7).map .bit)
def turns (i v : Nat) : Bool := (!v.testBit 7 ^^ v.testBit 8) ^^ decide (11 - i / 4 ≠ 11)

def bytesOk (f : Fn) : Bool := f.nIn == 8 && rowsOk f 48 (fun i => [2 * i, 2 * i + 1]) largeForm.bits largeForm.vals fun i v => ⟨8, [], [.c (.ofNat 64 (place v)), .c (sign (turns i v))]⟩

def entry (L : List (Int × Int)) (neg : Bool) (i : Nat) : List W := limbsOf (stored (L.getD i (0, 0)) neg).1 6 ++ limbsOf (stored (L.getD i (0, 0)) neg).2 6

/-- On an index below 128 and a sign, `b` gives the entry. -/
def readOk (b : Fn) (L : List (Int × Int)) (neg : Bool) : Bool :=
  (normAt false .nil 0 b 1 [[⟨.n 0, 0, 8⟩], whole (.c (sign neg))]).any fun g => g.outs.length == 12 && Lanes.constAll g [⟨0, 0, 8⟩] (List.range 12) fun i ws => 128 ≤ i || ws == entry L neg i

theorem read_sound {F b L neg i} (h : readOk b L neg = true) (hi : i < 128) : (List.range 12).map ((b.eval F [.ofNat 64 i, sign neg]).getD · 0) = entry L neg i := by
  obtain ⟨g, hg, h⟩ := (Option.any_eq_true ..).1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have d := Lanes.constAll_sound (F := F) h.2 [.ofNat 64 i]
  have m : i % 2 ^ 64 % 2 ^ 8 = i := by omega
  rw [normAt_sound (Inlines.nil F) hg] at d
  simp only [List.map_cons, List.map_nil, Arg.val, catEval_whole] at d
  simp only [List.map_cons, List.map_nil, Atom.eval, catEval, catNat, Bits.slice, List.getD_cons_zero, BitVec.toNat_ofNat, Nat.shiftRight_zero, m, Nat.mul_zero, Nat.add_zero] at d
  simpa only [Nat.not_le.2 hi, decide_false, Bool.false_or, beq_iff_eq] using d

theorem rows_sound {F : Calls} {r b f ls} {g : Nat → Fn} (hr : ∀ x, F.fn r x = f.eval F x) (hf : bytesOk f = true) (hb : ∀ s < 4, ∀ x, F.fn (b + s) x = (g s).eval F x)
    (hg : ∀ s < 4, ∀ neg, readOk (g s) (ls.getD s []) neg = true) : largeForm.Selects ls F (rowsFn r b) := fun x i hi hv => by
  change i < 48 at hi
  simp only [bytesOk, Bool.and_eq_true, beq_iff_eq] at hf
  have two := rowsOk_sound (F := F) hf.2 x i hi hv
  have hs := (rowsFn r b).nodes_sat F x (by simp only [rowsFn, wfBody]; rfl)
  have hin : ∀ i, i < 8 → _ := (rowsFn r b).nodes_in F x
  generalize bitsVal x (largeForm.bits i) = v at two ⊢
  rw [Fn.eval]
  generalize (rowsFn r b).nodes F.fn x = σ at hs hin
  obtain ⟨h1, h2⟩ := hs
  have each : ∀ {l : List Nat} {k : Nat}, Sat F σ k (l.map fun i => .app (b + i % 4) [.n (8 + 2 * i), .n (9 + 2 * i)] 12) → ∀ j (hj : j < l.length),
      (Stmt.app (b + l[j] % 4) [.n (8 + 2 * l[j]), .n (9 + 2 * l[j])] 12).Sat F σ (k + 12 * j) := fun {l} => by
    induction l with
    | nil => exact fun _ _ h => nomatch h
    | cons a l ih =>
      rintro k ⟨h1, h⟩ (_ | j) hj
      · exact h1
      · have := ih h j (by simpa using hj)
        rwa [show k + Stmt.width _ + 12 * j = k + 12 * (j + 1) from by show k + 12 + 12 * j = _; omega] at this
  have c := each (k := 104) h2 i (by simpa using hi)
  rw [List.getElem_range] at c
  have a : f.eval F ((nodes 0 8).map (·.eval σ)) = f.eval F x := by
    have : (List.range f.nIn).map ((List.map (·.eval σ) (nodes 0 8)).getD · 0) = (List.range f.nIn).map (x.getD · 0) := by
      rw [hf.1]; simp [nodes, List.range', List.range_succ, Atom.eval, hin 0 (by decide), hin 1 (by decide), hin 2 (by decide), hin 3 (by decide), hin 4 (by decide), hin 5 (by decide), hin 6 (by decide), hin 7 (by decide)]
    simp only [Fn.eval, Fn.nodes, this]
  simp only [Stmt.Sat, hr, a] at h1
  replace h1 : ∀ j < 96, σ (8 + j) = (f.eval F x).getD j 0 := h1
  obtain two := List.cons.inj two
  replace two : (f.eval F x).getD (2 * i) 0 = .ofNat 64 (place v) ∧ (f.eval F x).getD (2 * i + 1) 0 = sign (turns i v) := ⟨two.1, (List.cons.inj two.2).1⟩
  simp only [Stmt.Sat, List.map_cons, List.map_nil, Atom.eval, h1 (2 * i) (by omega), show 9 + 2 * i = 8 + (2 * i + 1) by omega, h1 (2 * i + 1) (by omega), hb _ (Nat.mod_lt i (by decide : 0 < 4))] at c
  rw [two.1, two.2] at c
  have e := read_sound (F := F) (hg _ (Nat.mod_lt i (by decide : 0 < 4)) (turns i v)) (i := place v) (by simpa [place] using Sched.index_lt v (v.testBit 7) ((List.range 7).map .bit))
  refine Eq.trans (List.ext_getElem (by simp [entryOuts]) fun j h _ => ?_) (e.trans ?_)
  · have hj : j < 12 := by simpa [entryOuts] using h
    simp only [entryOuts, rowsFn, nodes, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (show 12 * i + j < 576 by omega), Option.map_some, Option.getD_some, Atom.eval, Nat.one_mul]
    rw [← Nat.add_assoc, c j hj, List.getD_eq_getElem?_getD]
  · simp only [Form.caseFn, Fn.eval, List.map_map]
    exact (List.map_id'' (fun _ => rfl) _).symm

/-- Not trusted: the reader of one entry, from what the look-up does for its first column. -/
def readOf (f : Fn) : Fn := ((normAt true .nil 0 (f.pick (List.range 12)) 2 [[⟨.n 0, 0, 8⟩], whole (.c 0), [⟨.n 1, 0, 8⟩], whole (.c 0)]).bind (flatten .nil 0)).getD f

def quiet (f : Fn) : Bool := f.body.all fun | .op .. | .cat _ | .sel .. => true | _ => false

theorem pre_of_quiet {F : Calls} {f : Fn} (h : quiet f = true) (x : List W) : f.Pre F x := fun s hs => by
  have := List.all_eq_true.1 h s hs
  cases s <;> first | trivial | cases this

end NistP.Routines.A64.Base384
