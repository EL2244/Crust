import NistP.Small.Aeneas.Kit
/-! # The values and steps of the shadow: the writers on numbers, failing where a bound is not seen to hold -/
namespace NistP.Small.Aeneas.Shadow
open _root_.Aeneas.Std (ControlFlow)

/-- The events still to come, the words saved, and the room for them. -/
structure St where
  todo : List Event
  saved : List ℕ
  room : ℕ

def M (α : Type) := St → Option (α × St)
def ok {α} (a : α) : M α := fun s => some (a, s)
def M.bind {α β} (x : M α) (f : α → M β) : M β := fun s => match x s with
  | some (a, t) => f a t
  | none => none
instance : Monad M where
  pure := ok
  bind := M.bind
def fail {α} : M α := fun _ => none

/-- Makes the kernel evaluate x before it goes on. -/
def force {β} (x : ℕ) (k : ℕ → β) : β := match x with
  | 0 => k 0
  | n + 1 => k (n + 1)
theorem force_eq {β} (x : ℕ) (k : ℕ → β) : force x k = k x := by cases x <;> rfl
def num (x : ℕ) : M ℕ := force x ok
def when' (c : Bool) (x : ℕ) : M ℕ := cond c (num x) fail
def below (lim x : ℕ) : M ℕ := force x fun v => cond (Nat.blt v lim) (ok v) fail

def add (a b : ℕ) := below 4294967296 (a + b)
def mul (a b : ℕ) := below 4294967296 (a * b)
def sub (a b : ℕ) := when' (Nat.ble b a) (a - b)
def div (a b : ℕ) := when' (Nat.blt 0 b) (a / b)
def rem (a b : ℕ) := when' (Nat.blt 0 b) (a % b)
def divCeil (a b : ℕ) := when' (Nat.blt 0 b) ((a + b - 1) / b)
def shr (a k : ℕ) := when' (Nat.blt k 32) (a >>> k)
def shl (a k : ℕ) : M ℕ := cond (Nat.blt k 32) (below 4294967296 (a <<< k)) fail
def shlI (a : ℕ) (k : ℤ) : M ℕ := if 0 ≤ k ∧ k < 32 then below 4294967296 (a <<< k.toNat) else fail
def shlQ (a : ℕ) (k : ℤ) : M ℕ := if 0 ≤ k ∧ k < 64 then below 18446744073709551616 (a <<< k.toNat) else fail
def shlW (a k : ℕ) : M ℕ := cond (Nat.blt k 64) (below 18446744073709551616 (a <<< k)) fail
def index {α} (l : List α) (i : ℕ) : M α := match l[i]? with
  | some x => ok x
  | none => fail
def update {α} (l : List α) (i : ℕ) (x : α) : M (List α) := cond (Nat.blt i l.length) (ok (l.set i x)) fail

structure Range (α : Type) where
  start : α
  «end» : α
def next (r : Range ℕ) : M (Option ℕ × Range ℕ) := match r with
  | ⟨a, b⟩ => cond (Nat.blt a b) (force (a + 1) fun c => ok (some a, ⟨c, b⟩)) (ok (none, ⟨a, b⟩))
def nextI (r : Range ℤ) : M (Option ℤ × Range ℤ) := if r.start < r.end then ok (some r.start, ⟨r.start + 1, r.end⟩) else ok (none, r)
/-- A loop that has to end within n turns. -/
def loop {α β} (body : α → M (ControlFlow α β)) : ℕ → α → M β
  | 0, _ => fail
  | n + 1, x => M.bind (body x) fun | .cont y => loop body n y | .done y => ok y

structure Run where
  «at» : ℕ
  n : ℕ
structure Shape where
  columns : ℕ
  teeth : ℕ
  count : ℕ
  secret : Bool
  sides : ℕ
  once : Bool
  offset : ℕ
  «at» : List ℕ
  join : ℕ
  shift : ℕ
structure Field where
  routed : Bool
  divides : Bool
  opens : Bool
  unit : ℕ
  entry : ℕ
  last : ℕ
  bits : ℕ
  limbs : ℕ
  passes : ℕ
structure Routine where
  number : ℕ
  stack : ℕ
structure Parameters where
  method : ℕ
  shapes : List Shape
  constants : List ℕ
structure Windows where
  chain : List ℤ
  tables : ℕ
  teeth : ℕ
  columns : ℕ
  width : ℕ
  gap : ℕ
/-- op: the words written, last first. -/
structure Program where
  m : Unit
  op : List ℕ
  field : Field
  live : Bool
  length : ℕ
  top : ℕ

def routed (f : Field) : M Bool := ok f.routed
def divides (f : Field) : M Bool := ok f.divides
def opens (f : Field) : M Bool := ok f.opens
def run (a n : ℕ) : M Run := ok ⟨a, n⟩
def elems (n : ℕ) (p : Run) : M (List Run) := cond (Nat.blt (p.at + n) 4294967296) (ok ((List.range n).map fun i => ⟨p.at + i, 1⟩)) fail
def word : Program → ℕ → M Program
  | ⟨m, op, f, live, n, top⟩, x => cond (Nat.blt n 512) (force (n + 1) fun k => ok ⟨m, x :: op, f, live, k, top⟩) fail
def flush : Program → M Program
  | ⟨m, op, f, live, n, top⟩ => fun
    | ⟨.run q :: l, s, r⟩ => if n < 512 ∧ q = (0 :: op).reverse then some (⟨m, [], f, live, 0, top⟩, ⟨l, s, r⟩) else none
    | _ => none
def take : Program → ℕ → ℕ → M (Run × Program × ℕ)
  | ⟨m, op, f, live, k, top⟩, a, n => M.bind (add a 7) fun b => M.bind (num (cond (Nat.ble 8 n) (b / 8 * 8) a)) fun c => M.bind (add c n) fun e =>
    force (max top e) fun t => ok (⟨c, n⟩, ⟨m, op, f, live, k, t⟩, e)
def save : Program → Unit → ℕ → M (ℕ × Program × Unit)
  | ⟨m, op, f, live, n, top⟩, _, a => fun ⟨l, s, r⟩ =>
    if a = s.length ∧ n ≤ 512 ∧ a + n ≤ r then force (a + n) fun e => some ((e, ⟨m, [], f, live, 0, top⟩, ()), ⟨l, s ++ op.reverse, r⟩) else none
def table (x n : Run) (c : List ℕ) : M Unit := fun
  | ⟨.table a :: l, s, r⟩ => if x.n = 1 ∧ n.n = 1 ∧ a = x.at :: n.at :: 1 :: c then some ((), ⟨l, s, r⟩) else none
  | _ => none

/-! ## For other methods -/

def nat (x : ℤ) : M ℕ := if 0 ≤ x then num x.toNat else fail
def number (w : Windows) (i : ℕ) : M ℕ := M.bind (index w.chain i) nat
def size (x : ℤ) : M ℕ := num x.natAbs
def log (x : ℕ) : M ℕ := when' (Nat.blt 0 x) x.log2
def steps : M (List (ℕ × List ℕ)) := ok (chains.rows.flatten.map fun x => (x % 256, [x >>> 8 % 256, x >>> 16 % 256, x >>> 24 % 256, x >>> 32 % 256]))
def value (l : List ℕ) : ℕ := l.foldr (· + 2 ^ 64 * ·) 0
def nine (x : ℕ) : List ℕ := (List.range 9).map fun i => x / 2 ^ (64 * i) % 2 ^ 64
def addW (x y : List ℕ) : M (List ℕ) := ok (nine (value x + value y))
def subW (x y : List ℕ) : M (List ℕ × ℕ) := ok (nine (value x + 2 ^ 576 - value y), if value x < value y then 1 else 0)
def reduceW (x m : List ℕ) : M (List ℕ) := ok (nine (if value x < value m then value x else value x - value m))
/-- x over 2^k, modulo m -/
def halved (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => force ((x + x % 2 * m) / 2) (halved m k)
def mulW (x y s : List ℕ) (n : ℕ) : M (List ℕ) :=
  let m := value (s.take 9); let r := halved m (64 * n) (value x * value y % m)
  if 10 ≤ s.length ∧ 0 < n ∧ n ≤ 9 ∧ m < 2 ^ (64 * n) ∧ m < 2 ^ 575 ∧ (s.getD 9 0 * m + 1) % 2 ^ 64 = 0 ∧ value x < m ∧ value y < m ∧ r < m ∧ m % 2 = 1 ∧
    r * 2 ^ (64 * n) % m = value x * value y % m then ok (nine r) else fail
def first (l : List ℕ) : M (List ℕ) := cond (Nat.ble 9 l.length) (ok (l.take 9)) fail
def tail (l : List ℕ) (a : ℕ) : M (List ℕ) := cond (Nat.ble (a + 10) l.length) (ok ((l.drop a).take 10)) fail
def flat (l : List (List ℕ)) : M (List ℕ) := ok l.flatten
def putW (_ : Unit) (a : ℕ) (x : List ℕ) : M Unit := fun ⟨l, s, r⟩ => if a = s.length ∧ a + x.length ≤ r then some ((), ⟨l, s ++ x, r⟩) else none

end NistP.Small.Aeneas.Shadow
