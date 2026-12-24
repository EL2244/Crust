import Common.Layer
/-! # A machine that counts steps, and the reductions that it runs

A security theorem in Lean compares advantages, and any function may serve as a reduction, one that searches for the
secret too. This file says what a cheap reduction is: four finite programs of a small pointer machine, with a bound on
their length and on the steps that they take. A theorem then states that such programs exist, and the reader need not
read them.

* Values are binary trees of natural numbers. Trees share parts, so a pair, a projection or a copy costs one step.
* Arithmetic costs the bits that it reads or writes. A product, quotient or remainder costs the product of the lengths.
* A table is a tree, and the bits of a key give the path to its cell. A read or a write costs twice the key's length.
* A constant, a table or any other advice counts in the length of the program by its number of bits.
* The machine meets the outside through codes of values, which the instances of `Data` fix part by part.
* A reduction pays for the bits of its input, of each message from the adversary, and of each call and output that it
  sends below. A reply from below arrives by pointer and is not charged, and the reduction pays for what it reads of it.
  It hands values to the adversary by pointer, and the adversary pays for the bits that it reads.
* The adversary's own cost is not counted here. It is to be read as its worst case over inputs and replies of the stated
  lengths.

These definitions have free parameters, and a theorem means something only if it ties them down. A reader checks five
points in each claim. `Cost.Statement.Ladder` shows a claim that meets them, and `Cost.Statement.Controls` the cheats that
they stop.
1. The claim bounds `Reduction.size`, since `Costs` does not, and constants can carry advice.
2. It names its library in full. A distribution or subroutine is any Lean function at the stated fee, so each is trusted.
3. It picks the programs before the oracles, the adversary and the instance. A program picked after a fixed hash function
   could hold a collision as a constant.
4. The codes that the programs read are the instances below, or tuples of them. A free instance of `Data` could store
   `f x` beside `x`, so a claim that allows one must hold for all of them with the same programs.
5. Every input fits the bound `ι` and every reply fits `ρ`, since longer ones are outside the count. -/
noncomputable section
namespace Cost
open Classical Common

/-! ## Values -/
/-- A natural number or a pair of values. -/
inductive Val | num (n : ℕ) | pair (a b : Val)
namespace Val
def fst : Val → Val | pair a _ => a | _ => num 0
def snd : Val → Val | pair _ b => b | _ => num 0
def nat : Val → ℕ | num n => n | _ => 0
/-- The number of bits of the tree, written out with no sharing. -/
def size : Val → ℕ | num n => n.size + 1 | pair a b => a.size + b.size + 1
/-- The number of passes of a loop that a value allows: a number, or the length of a list. -/
def rounds : Val → ℕ | num n => n | pair _ b => b.rounds + 1
/-- A key as a path of at most `2 size` turns. No key's path is a prefix of another's. -/
def path : Val → List Bool
  | num n => false :: n.bits.flatMap (fun b => [true, b]) ++ [false] | pair a b => true :: a.path ++ b.path
/-- The part of a tree at the end of a path. -/
def get : Val → List Bool → Val | t, [] => t | t, b :: p => (if b then t.snd else t.fst).get p
/-- The tree with the part at the end of a path replaced. -/
def put : Val → List Bool → Val → Val
  | _, [], x => x | t, b :: p, x => if b then pair t.fst (t.snd.put p x) else pair (t.fst.put p x) t.snd
end Val
open Val

/-! ## Code and its steps -/
/-- The twelve operations on a pair of values. `low` keeps the low bits, and `bits` gives the length of a number. -/
inductive Op | add | sub | mul | div | mod | shl | shr | low | bits | eq | get | put
/-- The result on the two parts `a` and `b` of the input, and the steps that it takes. -/
def Op.run (o : Op) (a b : Val) : Val × ℕ :=
  let x := a.nat; let y := b.nat; let both := x.size + y.size + 1; let grid := (x.size + 1) * (y.size + 1)
  match o with
  | add => (num (x + y), both) | sub => (num (x - y), both)
  | mul => (num (x * y), grid) | div => (num (x / y), grid) | mod => (num (x % y), grid)
  | shl => (num (x * 2 ^ y), both + y) | shr => (num (x / 2 ^ y), both) | low => (num (x % 2 ^ y), both)
  | bits => (num x.size, both) | eq => (num (if a = b then 1 else 0), a.size + b.size)
  | get => (a.get b.path, 2 * b.size) | put => (a.put b.fst.path b.snd, 2 * b.fst.size)
/-- The fourteen forms of code. `comp f g` runs `g` first. `ite c t e` takes `e` if `c` gives the number 0. `loop b` repeats `b`
on the second part of its input, until the first part of the result is 0 or the passes that the first part of its input
allows are spent. `ask` calls what lies below. `draw j` draws from distribution `j` of the library, `keep j` calls the
reduction's private random oracle with that distribution, and `box j` runs subroutine `j` of the library. `serve e h` runs
`e` and answers its calls by `h`, which keeps a state. Calls of the private oracle are not served. -/
inductive Code
  | id | fst | snd | num (n : ℕ) | op (o : Op) | pair (f g : Code) | comp (f g : Code) | ite (c t e : Code)
  | loop (b : Code) | ask | draw (j : ℕ) | keep (j : ℕ) | box (j : ℕ) | serve (e h : Code)
/-- The length of the text, in which a constant counts by its bits. -/
def Code.size : Code → ℕ
  | num n | draw n | keep n | box n => n.size + 1 | pair f g | comp f g | serve f g => f.size + g.size + 1
  | ite c t e => c.size + t.size + e.size + 1 | loop b => b.size + 1 | _ => 1
/-- What a theorem lends to its reductions, each at a stated price: distributions and subroutines by number. `fee j v` covers
a draw with the reading of its input, or a subroutine's steps with the reading of the replies that it gets and the tests
that values are codes. `toll` is the price of a call that leaves the reduction, to go below or to its private oracle. -/
structure Library where
  (law : ℕ → Val → PMF Val) (box : ℕ → Val → Prog Val (fun _ => Val) Val) (fee : ℕ → Val → ℕ) (toll : Val ⊕ ℕ × Val → ℕ)
/-- A run of the machine: its calls go below, or to a point of the private oracle. -/
abbrev Run := Prog (Val ⊕ ℕ × Val) fun _ => Val
/-- The passes of a loop. Each pass also pays for its counter. -/
def again (f : Val → Run (Val × ℕ)) : ℕ → Val → Run (Val × ℕ)
  | 0, s => pure (s, 1)
  | n + 1, s => do
    let (r, a) ← f s
    let (w, b) ← (if r.fst = num 0 then pure (r.snd, 0) else again f n r.snd)
    pure (w, a + b + (n + 1).size)
/-- The result and the number of steps. -/
def run (E : Library) : Code → Val → Run (Val × ℕ)
  | .id, v => pure (v, 1) | .fst, v => pure (v.fst, 1) | .snd, v => pure (v.snd, 1)
  | .num n, _ => pure (num n, n.size + 1)
  | .op o, v => pure (o.run v.fst v.snd)
  | .pair f g, v => do let (a, m) ← run E f v; let (b, n) ← run E g v; pure (pair a b, m + n + 1)
  | .comp f g, v => do let (a, m) ← run E g v; let (b, n) ← run E f a; pure (b, m + n + 1)
  | .ite c t e, v => do
    let (a, m) ← run E c v; let (b, n) ← (if a = num 0 then run E e v else run E t v); pure (b, m + n + 1)
  | .loop b, v => again (run E b) v.fst.rounds v.snd
  | .ask, v => (·, v.size) <$> call (Sum.inl v)
  | .draw j, v => (·, E.fee j v + 1) <$> sample (E.law j v)
  | .keep j, v => (·, E.fee j v + 2 * v.size) <$> call (Sum.inr (j, v))
  | .box j, v => (·, E.fee j v + 1) <$> (E.box j v).via fun x => call (Sum.inl x)
  | .serve e h, v => (fun r => (pair r.1.1 r.2.1, r.1.2 + r.2.2 + 1)) <$> (run E e v.fst).serve (fun
      | .inl x, s => (fun r => (r.1.fst, r.1.snd, s.2 + r.2 + 1)) <$> run E h (pair x s.1)
      | .inr z, s => (·, s) <$> call (Sum.inr z)) (v.snd, 0)

/-! ## Codes of values -/
/-- How a value of a Lean type is written on the machine. -/
class Data (α : Type) where code : α → Val
open Data (code)
variable {I Q α β I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ}
instance : Data ℕ := ⟨num⟩
instance : Data Unit := ⟨fun _ => num 0⟩
instance : Data Bool := ⟨fun b => num b.toNat⟩
instance : Data Prop := ⟨fun p => num (if p then 1 else 0)⟩
instance : Data ℤ := ⟨fun z => pair (num (if z < 0 then 1 else 0)) (num z.natAbs)⟩
instance : Data (Fin n) := ⟨fun i => num i⟩
/-- It is one to one for `n` above 0, and no theorem uses `ZMod 0`. -/
instance : Data (ZMod n) := ⟨fun i => num i.val⟩
instance [Data α] [Data β] : Data (α × β) := ⟨fun x => pair (code x.1) (code x.2)⟩
instance [Data α] [Data β] : Data (α ⊕ β) := ⟨Sum.elim (fun a => pair (num 0) (code a)) fun b => pair (num 1) (code b)⟩
instance [Data α] : Data (Option α) := ⟨fun o => o.elim (num 0) fun a => pair (num 1) (code a)⟩
instance [Data α] [Data β] : Data (Except α β) := ⟨fun | .error a => pair (num 0) (code a) | .ok b => pair (num 1) (code b)⟩
instance [Data α] : Data (List α) := ⟨List.foldr (fun a v => pair (code a) v) (num 0)⟩
instance [Data α] : Data (Fin n → α) := ⟨fun f => code (List.ofFn f)⟩
/-- A string of bytes is one number, low end first, with a byte 1 on top. -/
instance : Data Bytes := ⟨fun y => num (Nat.ofDigits 256 (y.map Fin.val ++ [1]))⟩
/-- A vector of bytes is coded as a string. Instance search tries this before the instance for `Fin n → α`. -/
instance : Data (Fin n → Fin 256) := ⟨fun f => code (List.ofFn f : Bytes)⟩
instance {V : Q → Type} {V' : Q' → Type} [∀ x, Data (V x)] [∀ x, Data (V' x)] : ∀ x, Data (Two V V' x)
  | .inl x => inferInstanceAs (Data (V x)) | .inr x => inferInstanceAs (Data (V' x))
def Codes (α : Type) [Data α] (v : Val) : Prop := ∃ a : α, code a = v
/-- The value with a given code, and one fixed value elsewhere. The definitions of cost below ask for codes. -/
def decode [Data α] [Nonempty α] : Val → α := Function.invFun code
/-- A Lean program as a subroutine on codes. It gives 0 on an input or a reply that is no code. -/
def coded [Data β] [Data Q] [∀ x, Data (R x)] : Prog Q R β → Prog Val (fun _ => Val) Val
  | .ret b => .ret (code b) | .draw l k => .draw l fun b => coded (k b)
  | .ask x k => .ask (code x) fun w => if h : Codes (R x) w then coded (k h.choose) else .ret (num 0)
def boxed [Data α] [Data β] [Data Q] [∀ x, Data (R x)] (f : α → Prog Q R β) (v : Val) : Prog Val (fun _ => Val) Val :=
  if h : Codes α v then coded (f h.choose) else .ret (num 0)

/-! ## Reductions -/
/-- `first` makes the adversary's input and the first state. `ans` answers the oracle queries, which a marker `o` tells from
other calls, and leaves the state as it is. `host` answers the other calls, and `last` makes the output. -/
structure Reduction where (first ans host last : Code)
def Reduction.size (M : Reduction) : ℕ := M.first.size + M.ans.size + M.host.size + M.last.size
variable [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data Q']
  [∀ x, Data (R' x)] [Data α'] [Nonempty α'] (E : Library)
/-- A program that calls what lies below, or the private oracle. -/
abbrev Low (R' : Q' → Type) := Prog (Q' ⊕ ℕ × Val) (Two R' fun _ => Val)
/-- A run of the code `c` on `v`, with its calls decoded and sent below. -/
def link (c : Code) (v : Val) : Low R' (Val × ℕ) := (run E c v).via fun
  | .inl v => if h : Codes Q' v then code <$> call (R := Two R' fun _ => Val) (Sum.inl h.choose) else pure (num 0)
  | .inr z => call (R := Two R' fun _ => Val) (Sum.inr z)
variable (M : Reduction) (o : Q → Bool)
/-- The layer that the four programs make. It runs the adversary once, and sees its calls and output alone. -/
def Reduction.layer : Layer I R α I' R' α' where
  σ := Val
  Z := ℕ × Val
  V _ := Val
  ν z := E.law z.1 z.2
  first i := (fun r => (decode r.1.fst, r.1.snd)) <$> link E M.first (code i)
  host x s := if o x then (fun r => (decode r.1, s)) <$> link E M.ans (pair (code x) s)
    else (fun r => (decode r.1.fst, r.1.snd)) <$> link E M.host (pair (code x) s)
  last a s := (fun r => decode r.1) <$> link E M.last (pair (code a) s)

/-! ## Cost -/
variable (R') (ρ b : ℕ)
/-- Each call is a code, and each path ends in `P`, where replies from below have at most `ρ` bits. The number adds up tolls. -/
def Ends (P : β → ℕ → Prop) : Run β → ℕ → Prop
  | .ret a, m => P a m
  | .draw l k, m => ∀ b ∈ l.support, Ends P (k b) m
  | .ask (.inl v) k, m => Codes Q' v ∧ ∀ x, code x = v → ∀ r : R' x, (code r).size ≤ ρ →
      Ends P (k (code r)) (m + E.toll (.inl v))
  | .ask (.inr z) k, m => ∀ r ∈ (E.law z.1 z.2).support, Ends P (k r) (m + E.toll (.inr z))
/-- The run of `c` on `v` pays its steps, its tolls and the `u` bits that it receives from the budget `n`. Its result and the rest
of the budget meet `P`. -/
def Pays (c : Code) (v : Val) (u n : ℕ) (P : Val → ℕ → Prop) : Prop :=
  Ends R' E ρ (fun r m => r.2 + m ≤ n ∧ P r.1 (n - (r.2 + m))) (run E c v) u
variable (R) in
/-- In the state `s`, `ans` answers each oracle query `y` in at most `τ y` steps, by a code of at most `b` bits. -/
def Reduction.Quick (τ : Q → ℕ) (s : Val) : Prop :=
  ∀ y, o y → Pays R' E ρ M.ans (pair (code y) s) (code y).size (τ y) fun r _ => Codes (R y) r ∧ r.size ≤ b
variable (α')
/-- From the state `s`, the answers to the other calls and the last step take at most `n` steps together, each answer is a
code of at most `b` bits, and each state on the way meets `ok`. -/
def Reduction.Own (ok : Val → Prop) : Prog Q R α → Val → ℕ → Prop := fun a s n => ok s ∧ match a with
  | .ret a => Pays R' E ρ M.last (pair (code a) s) (code a).size n fun r m => Codes α' r ∧ r.size ≤ m
  | .draw l k => ∀ b ∈ l.support, Reduction.Own ok (k b) s n
  | .ask x k => if o x then ∀ r, Reduction.Own ok (k r) s n else
      Pays R' E ρ M.host (pair (code x) s) (code x).size n fun r m =>
        (Codes (R x) r.fst ∧ r.fst.size ≤ b) ∧ Reduction.Own ok (k (decode r.fst)) r.snd m
variable (I') in
/-- On inputs of at most `ι` bits and replies of at most `ρ` bits, the first step, the answers to the other calls of `A` and
the last step take at most `T` steps, and each state meets `ok`. Answers to oracle queries lie outside `T`, and a theorem
bounds each of them by putting `Quick` into `ok`. -/
def Reduction.Costs (A : I → Prog Q R α) (ι T : ℕ) (ok : Val → Prop) : Prop := ∀ i : I', (code i).size ≤ ι →
  Pays R' E ρ M.first (code i) (code i).size T fun r m =>
    (Codes I r.fst ∧ r.fst.size ≤ b) ∧ M.Own α' R' E o ρ b ok (A (decode r.fst)) r.snd m
end Cost
