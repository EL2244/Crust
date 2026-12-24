import Cost.Statement.Machine
/-! # The size of a circuit that answers queries in superposition

A quantum adversary queries its oracles in superposition, so the routine `ans` of a reduction must run as a circuit. A
routine with no loop, draw, subroutine or write on quantum data is one. The function `lay` lays it out and counts its
size in units, where a unit stands for a small fixed number of gates together with the step that lays them.

* A pass forward gives each register a shape, from the code, the classical state and the shape of the query. A pass back
  builds only what the caller reads of the answer. Wires that a value does not use hold 0.
* A part that follows from the state and from constants alone is classical. It takes no wire and pays its steps, but a constant pays one unit at any length.
* A test on quantum data builds both branches. A shift or a cut by a classical amount renames wires.
* A call of an oracle pays `g` for each Keccak permutation that absorbs its input or squeezes what is read of its answer.
* A table is a part of the state that a form marks. A hashed copy of it, with one slot for each cell, lies in memory that
  can be read in superposition (QRACM). A read costs the wires of the key, of what is read and of two addresses, times
  `a`, the bits of an address. `Shape.Writes` counts the bits that a change of state writes to the copy.
* The circuit runs twice, to clear its wires.

A claim must fix the shapes, permutations and fees that it lends (`Lent`), or bound the units by the price of the call itself.
It must hold for all `a` and `g`, which the reader sets to the logarithm of the table's room and to the units of one
permutation. It must also show that its shapes hold the codes of the queries and of each true answer. `Wired` counts one pass,
and a price counts it twice.

That these units describe a real circuit is a premise: a unit is four gates with the step that lays them, private oracles
are sponges under a secret key, memory is read in superposition at the price above, and the kind and length of a query are
classical. proofs/counted-reductions.md lists the premises part by part, with what each is worth. Lean proves
that the shapes hold the values of each run, that what is read follows from what the circuit reads and pays for, and
that known ways to get work for free are refused. -/
noncomputable section
namespace Cost.Circuit
open Common Val
open Data (code)

/-- What is read of a value. `part n a b` reads `n` wires, first the one that tells a number from a pair and then bits from
the low end, and it reads `a` and `b` of the two parts. -/
inductive Need | none | all | part (n : ℕ) (a b : Need)
namespace Need
def fst : Need → Need | part _ a _ => a | d => d
def snd : Need → Need | part _ _ b => b | d => d
def cut : Need → ℕ → ℕ | none, _ => 0 | all, w => w | part n .., w => min n w
def union : Need → Need → Need
  | none, d | d, none => d | part n a b, part m a' b' => part (max n m) (a.union a') (b.union b') | _, _ => all
def low (n : ℕ) : Need := if n ≤ 1 then none else part n none none
end Need
/-- The shape of a register. `known` holds one classical value, `node` a pair, `cell` a number of `w` bits or a pair, and
`table` a classical value whose cells `u` holds. -/
inductive Shape | known (v : Val) | node (a b : Shape) | cell (w : ℕ) (a b : Shape) | table (T : Val) (u : Shape)
namespace Shape
def Holds : Shape → Val → Prop
  | known u, v => v = u | table T u, v => v = T ∧ ∀ k : Val, u.Holds (T.get k.path)
  | node .., .num _ => False | cell w .., .num n => n.size ≤ w | node a b, .pair x y | cell _ a b, .pair x y => a.Holds x ∧ b.Holds y
def value : Shape → Option Val | known v | table v _ => v | _ => none
/-- `size` and `width` are the most bits of a value and of a number in the shape, `text` the steps of a walk through the
shape, and `reads` the wires and nodes that a need reads. -/
def size : Shape → ℕ
  | known v | table v _ => v.size | node a b => a.size + b.size + 1 | cell w a b => max (w + 1) (a.size + b.size + 1)
def width : Shape → ℕ | known v | table v _ => v.nat.size | node .. => 0 | cell w .. => w
def text : Shape → ℕ
  | known v => v.size | table v u => v.size + u.text | node a b => a.text + b.text + 1 | cell w a b => a.text + b.text + 1 + w / 2 ^ 64
def reads : Shape → Need → ℕ
  | _, .none | known _, _ | table .., _ => 0 | node a b, d => a.reads d.fst + b.reads d.snd + 1
  | cell w a b, d => d.cut (w + 1) + a.reads d.fst + b.reads d.snd + 1
/-- A need, cut to the wires of the shape. A cell keeps the wire that tells a number from a pair. -/
def trim : Shape → Need → Need
  | _, .none | known _, _ | table .., _ => .none | node a b, d => .part 0 (a.trim d.fst) (b.trim d.snd)
  | cell w a b, d => .part (max 1 (d.cut (w + 1))) (a.trim d.fst) (b.trim d.snd)
def whole (t : Shape) : ℕ := t.reads .all + t.text
def bits : ℕ → Shape | 0 => known (num 0) | w => cell w (known (num 0)) (known (num 0))
def both : Shape → Shape → Shape | known x, known y => known (pair x y) | a, b => node a b
def left : Shape → Shape | known v | table v _ => known v.fst | node a _ | cell _ a _ => a
def right : Shape → Shape | known v | table v _ => known v.snd | node _ b | cell _ _ b => b
/-- Shapes that also hold a number, a value, or the values of another shape. -/
def orNum (m : ℕ) : Shape → Shape
  | known (.num n) => if n = m then known (num n) else bits (max n.size m.size) | a => cell (max a.width m.size) a.left a.right
def around : Shape → Shape → Shape → Shape | node .., a, b | known (.pair ..), a, b => both a b | t, a, b => cell t.width a b
def orVal : Val → Shape → Shape
  | .num n, b => b.orNum n | v, known (.num m) => (known v).orNum m | .pair x y, b => b.around (orVal x b.left) (orVal y b.right)
def join : Shape → Shape → Shape
  | known v, b | table v _, b => orVal v b | a, known (.num m) => a.orNum m
  | node x y, b => b.around (x.join b.left) (y.join b.right) | cell w x y, b => cell (max w b.width) (x.join b.left) (y.join b.right)
/-- A part of a cell also holds 0, which a projection gives on a number. Only a known number takes new wires for that. -/
def part (t : Shape) (a : Shape) : Shape × ℕ := match t with | cell .. => (a.orNum 0, min a.text a.width) | _ => (a, 0)
/-- The shape of the state `s` under a form that marks its tables. -/
def fill : Shape → Val → Shape | node a b, s => node (a.fill s.fst) (b.fill s.snd) | table _ u, s => table s u | _, s => known s
end Shape
open Shape
/-- A theorem fixes the shape of each answer, from below (`none`) or from the private oracle `j`, the permutations that
squeeze what is read of it, and a fee for any further work. -/
structure Lent where (out : Option ℕ → Shape → Option Shape) (squeeze fee : Option ℕ → Shape → Shape → Need → ℕ)
/-- The shape of the result, the units of the pass forward, and the pass back: for a need on the result, the units that
build it and the need on the input. -/
structure Laid where (out : Shape) (pre : ℕ) (back : Need → ℕ × Need)
def laid (u : Shape) (m : ℕ) (k : Need → ℕ × Need) : Option Laid :=
  some ⟨u, m + 1, fun d => match u.value, d with | some _, _ | _, .none => (0, .none) | _, _ => k d⟩
/-- The most bits of a key that is read in superposition. -/
def keyBits : ℕ := 32768
variable (L : Lent) (a g : ℕ)
/-- An operation with at least one argument in wires. -/
def wired (o : Op) (x y : Shape) : Option Laid :=
  let p := x.width; let q := y.width
  let rule (w m : ℕ) (k : ℕ → ℕ × Need × Need) := laid (bits w) (m + (p + q + w) / 2 ^ 64) fun d =>
    let n := d.cut (w + 1); if n ≤ 1 then (0, .none) else ((k n).1, .part 0 (k n).2.1 (k n).2.2)
  let eager (w m : ℕ) := rule w 0 fun _ => (m, .low (p + 1), .low (q + 1))
  match o, y.value with
  | .add, _ => rule (max p q + 1) 0 fun n => (min n p + min n q, .low n, .low n)
  | .sub, _ => eager p (p + q) | .bits, _ => eager p.size (p + q) | .mul, _ => eager (p + q) ((p + 1) * (q + 1))
  | .div, _ | .mod, _ => eager p ((p + 1) * (q + 1)) | .eq, _ => rule 1 0 fun _ => (x.whole + y.whole, .all, .all)
  | .shl, some v => rule (p + v.nat) q fun n => (0, .low (n - v.nat), .none)
  | .shr, some v => rule (p - v.nat) q fun n => (0, .low (n + v.nat), .none)
  | .low, some v => rule (min p v.nat) q fun n => (0, .low n, .none)
  | .shl, none => rule (p + 2 ^ q) q fun n => (n * (q + 1), .low n, .low (q + 1)) | .shr, none | .low, none => eager p (p * (q + 1))
  | .get, _ => match x with
    | table _ u => if keyBits < y.size then none else laid u y.text fun d => ((y.whole + u.reads d + 2 * a) * a, .part 0 .none .all) | _ => none
  | .put, _ => none
/-- A call pays its input, its fee and its permutations, at the rate of SHAKE256 (1,088 bits). -/
def called (j : Option ℕ) (t : Shape) : Option Laid := (L.out j t).bind fun u => laid u 0 fun d =>
  (t.whole + L.fee j t u d + g * ((t.size - 1) / 1088 + max 1 (L.squeeze j t u d)), .all)
/-- The layout of code on an input of a given shape, or `none` if the code is no circuit. -/
def lay : Code → Shape → Option Laid
  | .id, t => laid t 0 (0, ·)
  | .fst, t => laid (t.part t.left).1 (t.part t.left).2 fun d => (0, .part 1 d .none)
  | .snd, t => laid (t.part t.right).1 (t.part t.right).2 fun d => (0, .part 1 .none d)
  | .num m, _ => laid (known (num m)) 0 (0, ·)
  | .pair f f', t => do
    let x ← lay f t; let y ← lay f' t
    laid (both x.out y.out) (x.pre + y.pre) fun d => let r := x.back d.fst; let r' := y.back d.snd; (r.1 + r'.1, r.2.union r'.2)
  | .comp f f', t => do
    let x ← lay f' t; let y ← lay f x.out
    laid y.out (x.pre + y.pre) fun d => let r := y.back d; let r' := x.back r.2; (r.1 + r'.1, r'.2)
  | .ite b f f', t => do
    let k ← lay b t
    match k.out with
    | cell w .. => do
      let x ← lay f t; let y ← lay f' t; let u := x.out.join y.out
      laid u (k.pre + x.pre + y.pre + u.text + min x.out.text y.out.text) fun d =>
        let r := k.back (.part (w + 1) .none .none); let r₁ := x.back (u.trim d); let r₂ := y.back (u.trim d)
        (r.1 + r₁.1 + r₂.1 + w + 1 + u.reads d, r.2.union (r₁.2.union r₂.2))
    | known (.num 0) | table (.num 0) _ => do let y ← lay f' t; laid y.out (k.pre + y.pre) y.back
    | _ => do let x ← lay f t; laid x.out (k.pre + x.pre) x.back
  | .op o, t => match t, t.left.value, t.right.value with
    | cell .., _, _ => none | _, some x, some y => laid (known (o.run x y).1) (o.run x y).2 (0, ·) | _, _, _ => wired a o t.left t.right
  | .ask, t => called L g none t | .keep j, t => called L g (some j) t | _, _ => none
/-- In the state `s` of the form `φ`, `ans` answers queries of the shape `t`, of whose answer `d` is read, by a circuit of at
most `n d` units. -/
def Wired (M : Reduction) (φ t : Shape) (n : Need → ℕ) (s : Val) : Prop :=
  (φ.fill s).Holds s ∧ ∃ x ∈ lay L a g M.ans (node t (φ.fill s)), ∀ d, x.pre + (x.back d).1 ≤ n d
open Classical in
/-- The turns of the second value at which the two differ. A part that is cleared was counted when it was written, so over
a run the walks that find the changed cells take at most twice the count. -/
def apart : Val → Val → ℕ
  | v, .num n => if v = num n then 0 else 1 | v, .pair x y => if v = pair x y then 0 else apart v.fst x + apart v.snd y + 1
/-- The copies of tables take in at most `n` bits when the state moves from `s` to `s'`. Each node of the form pays one, and
each changed cell with a key of at most `κ` bits pays its key and a whole slot. -/
def Shape.Writes (κ : ℕ) : Shape → Val → Val → ℕ → Prop
  | node x y, s, s', n => ∃ m < n, x.Writes κ s.fst s'.fst m ∧ y.Writes κ s.snd s'.snd (n - m - 1)
  | table _ u, s, s', n => ∃ K : Finset Val, (∀ k ∉ K, k.size ≤ κ → s.get k.path = s'.get k.path) ∧
      apart s s' + ∑ k ∈ K, (2 * k.size + u.whole) ≤ n
  | _, _, _, _ => True
/-- The copies hold at most `D` bits, and an answer of `host` to a call `x` in `X` writes at most `n x` bits of them. -/
def Stays {Q Q' : Type} [Data Q] [Data Q'] (R' : Q' → Type) [∀ x, Data (R' x)] (E : Library) (ρ D : ℕ) (n : Q → ℕ) (M : Reduction)
    (φ : Shape) (X : Set Q) (s : Val) : Prop :=
  φ.Writes keyBits (num 0) s D ∧ ∀ x ∈ X, Ends R' E ρ (fun r _ => φ.Writes keyBits s r.1.snd (n x)) (run E M.host (pair (code x) s)) 0
end Cost.Circuit
