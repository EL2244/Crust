import Cost.Statement.Circuit
/-! # Queries on a kept state of the sponge

An adversary can absorb the first blocks of a string once, keep the state of the sponge, and pay one permutation for each query
that goes on from there. `Wired` prices a query as if each block were absorbed anew. `Kept` prices the two events apart. A *step*
takes in one more block of 1,088 bits. An *end* takes the last part of a string and gives the answer.

The reduction follows each event by a circuit, which runs twice as in `Wired`. It keeps a state of the sponge below, which absorbs the
same blocks, and a *carry* of its own. The circuit for a step sees the new block and the carry. The circuit for an end sees the last
part, the carry and the reduction's state, and each of its calls goes on from the kept state. Together they give the value of `ans`.
A claim has three duties, since the lent shapes `L`, the code of queries `q` and the chain `C` are free here. It fixes shapes that hold the
answers, the true code of queries, and a short closed chain (under 200 symbols in `Ladder.KeptTable`).

Premises, beside those of `Cost.Statement.Circuit`. No theorem covers them.
* The reduction may hold its state of the sponge and its carry in superposition beside the adversary's, with no change to the output.
* The number of kept blocks and a bound on the last part are classical.
* A kept state is a name for its blocks. The adversary does not read it, and finds no two prefixes that reach one state (a loss that is
  not priced). It absorbs further, ends,
  or undoes a step with the same block, which the reduction follows by running its step backwards at the same price. Earlier carries
  stay until then, and their memory is free. A move of a kept state moves the state below and the carry too, and is not priced
  here (about 6 times the adversary's 1,600 wires for the table, and 16 times with the earlier carries).
* The oracle below is a sponge of the same rate, whose state the reduction can keep and copy.
* Classical steps and ends are charged the same units. `Quick` alone charges all blocks again. -/
noncomputable section
namespace Cost.Ladder
open Common Val Circuit Shape
open Data (code)

/-- The result of code on a value, where `w` answers the calls below. There is none if the run draws, calls the private oracle, or
calls where `w` gives nothing. -/
def answered {β : Type} (w : Val → Option Val) : Run β → Option β
  | .ret b => some b | .ask (.inl v) k => (w v).bind fun r => answered w (k r) | _ => none
def value (E : Library) (w : Val → Option Val) (c : Code) (v : Val) : Option Val := (answered w (run E c v)).map (·.1)
/-- After `m` blocks of the number `y`, a call on the tag 0 and a number above 0 is the call on these blocks followed by that number. No other
call is answered. -/
def resume (m y : ℕ) (w : Val → Option Val) : Val → Option Val
  | pair (num 0) (num (z + 1)) => w (pair (num 0) (num (y % 2 ^ (1088 * m) + 2 ^ (1088 * m) * (z + 1)))) | _ => none
/-- A step calls nothing. A call at an end also pays for a copy of the kept state, 1,600 wires. -/
def silent : Lent := ⟨fun _ _ => none, fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩
def _root_.Cost.Circuit.Lent.resumed (L : Lent) : Lent := { L with fee := fun j t u d => L.fee j t u d + 1600 }
/-- The code for a step and for an end. A claim fixes it before the oracles, the adversary and the instance, as a short closed term, since it lies
outside the length of the reduction. -/
structure Chain where (step fin : Code)
/-- The carry after `m` blocks of `y`. -/
def Chain.carry (C : Chain) (E : Library) (y : ℕ) : ℕ → Option Val
  | 0 => some (num 0)
  | m + 1 => (C.carry E y m).bind fun u => value E (fun _ => none) C.step (pair (pair (num m) (num (y / 2 ^ (1088 * m) % 2 ^ 1088))) u)
/-- In the state `s` of the form `φ`, a step after `m` blocks takes at most `n m` units. They cover the circuit, a copy of the new carry, and
below a copy of the state and of the block (2,688 wires) and the permutation. An end after `m` blocks, on a last part of at most `k` bits (135 bytes and the bit that marks the length), takes at
most `n' m k d` units if `d` is read. Under all answers from below, the end gives the value of `ans` on the query `q x`. -/
def Kept (L : Lent) (a g : ℕ) (E : Library) (M : Reduction) (φ : Shape) (C : Chain) (q : Bytes → Val) (n : ℕ → ℕ) (n' : ℕ → ℕ → Need → ℕ)
    (s : Val) : Prop := (φ.fill s).Holds s ∧ ∃ c : ℕ → Shape, c 0 = known (num 0) ∧ ∀ m,
  (∃ z ∈ lay silent a g C.step (node (node (known (num m)) (bits 1088)) (c m)),
    z.out = c (m + 1) ∧ z.pre + (z.back .all).1 + z.out.whole + 2688 + g ≤ n m) ∧
  ∀ k ∈ Finset.Icc 1 1081,
    (∃ z ∈ lay L.resumed a g C.fin (node (node (known (num m)) (bits k)) (node (c m) (φ.fill s))), ∀ d, z.pre + (z.back d).1 ≤ n' m k d) ∧
    ∀ (w : Val → Val) (x : Bytes), let y := (code x).nat; 1088 * m < y.size → y.size ≤ 1088 * m + k → ∃ u ∈ C.carry E y m,
      ∃ r ∈ value E (w ·) M.ans (pair (q x) s), r ∈ value E (resume m y (w ·)) C.fin (pair (pair (num m) (num (y / 2 ^ (1088 * m)))) (pair u s))

/-! ## Controls -/
/-- The carry follows from the blocks that were absorbed. -/
def NoLookAhead : Prop := ∀ (C : Chain) E m y y', y % 2 ^ (1088 * m) = y' % 2 ^ (1088 * m) → C.carry E y m = C.carry E y' m
/-- A step pays the permutation below and each bit of the carry that it hands on. -/
def CarryPaid : Prop := ∀ L a g E M φ C q n n' s, Kept L a g E M φ C q n n' s → ∀ y m, ∀ u ∈ C.carry E y (m + 1), u.size + 2688 + g ≤ n m
/-- An end learns kept blocks through the carry and its calls alone. Where all calls get one answer, two strings with the same last part and
the same carry get the same value. -/
def ThroughCarry : Prop := ∀ L a g E M φ C q n n' s, Kept L a g E M φ C q n n' s → ∀ (x x' : Bytes) m (r : Val),
  let y := (code x).nat; let y' := (code x').nat; 1088 * m < y.size → y.size ≤ 1088 * m + 1081 → y'.size = y.size →
  y / 2 ^ (1088 * m) = y' / 2 ^ (1088 * m) → C.carry E y m = C.carry E y' m →
  value E (fun _ => r) M.ans (pair (q x) s) = value E (fun _ => r) M.ans (pair (q x') s)
/-- The calls of an end cannot start afresh. So a routine that hashes the string behind another first byte has no chain at any price, which is
also a limit of the clause. One that passes the query on has a chain with no carry. -/
def Rehashing : Prop := let on (c : Code) : Reduction := ⟨.id, .comp .ask (.pair (.num 0) c), .id, .id⟩
  (∀ L a g E φ C n n' s, ¬ Kept L a g E (on (.comp (.op .shl) (.pair .fst (.num 8)))) φ C code n n' s) ∧
  ∀ a g E s, Kept ⟨fun _ _ => some (bits 2049), fun _ _ _ _ => 1, fun _ _ _ _ => 0⟩ a g E (on .fst) (known s)
    ⟨.num 0, .comp .ask (.pair (.num 0) (.comp .snd .fst))⟩ code (fun _ => g + 2690) (fun _ k _ => g + k + 1620) s
end Cost.Ladder
