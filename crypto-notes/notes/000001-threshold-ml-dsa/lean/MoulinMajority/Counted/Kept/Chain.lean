import Cost.Statement.KeptBlocks
import MoulinMajority.Counted.Forgery
/-! # Majority Moulin: kept states of a sponge, with strings that come before the last one

A query has a last string z, and G and Prf have early strings before it: the label y, and for Prf the key x. An absent
string is the number 0. The code step runs on a block of z and the carry. It reads no state, makes no call, and gives
the next carry and one block for each of r lanes. The first b lanes serve calls below. The others are private lanes,
which first take in the whole blocks of y and x with no code, and lane b + i drops its first i blocks. The code fin
runs on the last part of each string, the carry and the state. Cost.Statement.KeptBlocks has the idea and the shared
terms. -/
open Cost Cost.Kept
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Kept
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val Cost.Circuit Cost.Circuit.Shape
open Cost.Data (code)
open Cost.Kept (Table value poly perms)

/-- The whole blocks of a string under its last part, which holds the top bit. -/
def blocks (x : ℕ) : ℕ := (x.size - 1) / 1088
/-- The last part of a string. -/
def top (x : ℕ) : ℕ := x / 2 ^ (1088 * blocks x)
/-- The n blocks Λ go under the last number of a key, which is not 0. -/
def stacked (Λ n : ℕ) : Val → Option Val
  | num z => if z = 0 then none else num (Λ + 2 ^ (1088 * n) * z) | pair a b => (stacked Λ n b).map (pair a)
/-- The whole blocks of x go under u, if the result has no other whole block. -/
def headed (x u : ℕ) : Option Val := let r := x % 2 ^ (1088 * blocks x) + 2 ^ (1088 * blocks x) * u
  if blocks r = blocks x then num r else none
/-- The key that a private lane gives. The blocks of x and y go under the second and third of four parts. -/
def grown (x y Λ n : ℕ) : Val → Option Val
  | pair t (pair (num u) (pair (num v) z)) => do pair t (pair (← headed x u) (pair (← headed y v) (← stacked Λ n z)))
  | k => if blocks x + blocks y = 0 then stacked Λ n k else none
/-- After m blocks of z, on a named lane: oracle 16 calls below, oracle 17 reads the table T, and oracle 18 calls the
private oracle 1. Oracle 15 gives one polynomial of a private matrix. -/
def through (T : Val) (x y b m : ℕ) (Λ : ℕ → ℕ) (w : Kept.Table) : Kept.Table :=
  let key (n : ℕ) := grown x y (Λ n / 2 ^ (1088 * (n - b))) (m - (n - b)); fun
  | .inr (15, v) => (w (.inr (2, v.snd))).map (poly v.fst)
  | .inr (16, v) => (stacked (Λ v.fst.nat) m v.snd).bind fun k => w (.inl k)
  | .inr (17, v) => ((key v.fst.nat v.snd).filter (·.size ≤ keyBits)).map fun k => T.get k.path
  | .inr (18, v) => (key v.fst.nat v.snd.fst).bind fun k => w (.inr (1, pair k v.snd.snd))
  | u => w u
/-- A lane is named by a classical number, or by one wire where there are two private lanes alone. A call pays 3,200 units
to copy or pick its lane. A read takes one permutation more than the blocks of its short key, for a digest of 640
bits, which is the key of the read. -/
def lanes (below : Bool) (a b r : ℕ) (τ : Shape) : Lent := let L := Forgery.lends below
  let own (n : Shape) := n = bits 1 ∧ b = 0 ∧ r = 2 ∨ ∃ i ∈ Finset.Ico b r, n = known (num i)
  { out := fun
      | some 15, _ => rows 256 (bits 23) | some 16, node (known (num n)) _ => if below ∧ n < min b r then bits 2049 else none
      | some 17, node n _ => (match τ with | table _ u => if own n ∧ 1088 ≤ u.width then u else none | _ => none)
      | some 18, node n t => if own n then L.out (some 1) t else none | i, t => L.out i t
    squeeze := fun | some 15, _ => fun _ d => 2 * perms d | some 17, _ => fun _ _ => 1 | i, t => L.squeeze i t
    fee := fun
      | some 15, _, u, d => 24576 * perms d + u.reads d | some 17, _, u, d => (640 + u.reads d + 2 * a) * a + 3200
      | i, t, u, d => L.fee i t u d + if 16 ≤ i.getD 0 then 3200 else 0 }
/-- No call is laid. -/
def bare : Lent := ⟨fun _ _ => none, fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩
/-- tab finds the table that oracle 17 reads. -/
structure Chain extends _root_.Cost.Kept.Chain where tab : Code
variable (below : Bool) (a g : ℕ) (E : Library) (C : Chain) (T : Kept.Table → Prop) (M : Reduction) (φ : Shape) (X : Set (Val × ℕ × ℕ × ℕ))
/-- A block is taken in for n units, and the carry has at most 1,200 wires and known bits. A query in X with a whole block
ends in n' k ℓ d units, where the last parts have k bits and the strings ℓ, and gives the value of ans. -/
def Chained (n : ℕ) (n' : ℕ → ℕ → Need → ℕ) (s : Val) : Prop :=
  ∃ τ ∈ lay bare a g C.tab (φ.fill s), ∃ c : ℕ → Shape, c 0 = known (num 0) ∧
  (∀ m, (c m).whole ≤ 1200 ∧ ∃ r ∈ lay bare a g C.step (node (node (known (num m)) (bits 1088)) (node (c m) (known (num 0)))),
    r.out = node (c (m + 1)) r.out.right ∧ r.pre + (r.back .all).1 + C.r * (g + 1600) ≤ n) ∧
  ∀ v x y z, (v, x, y, z) ∈ X → let m := blocks z; let ℓ := code (x.size, y.size, z.size); blocks x + blocks y + m ≠ 0 →
    (∃ r ∈ lay (lanes below a C.b C.r τ.out) a g C.fin
        (node (node (known ℓ) (node (bits (top x).size) (node (bits (top y).size) (bits (top z).size)))) (node (c m) (φ.fill s))),
      ∀ d, τ.pre + r.pre + (r.back d).1 ≤ n' ((top x).size + (top y).size + (top z).size) (x.size + y.size + z.size) d) ∧
    ∀ w, T w → ∃ u ∈ C.kept E (fun _ => none) z (num 0) m,
      Kept.value E (through (τ.out.value.getD (num 0)) x y C.b m u.2 w) C.fin (pair (pair ℓ (code (top x, top y, top z))) (pair u.1 s)) =
        Kept.value E w M.ans (pair v s)
/-- On a row and a column of three bits each and a seed z, all in wires, fin gives that polynomial of the value of ans in
n d units. -/
def Picked (n : Need → ℕ) (s : Val) : Prop :=
  (∃ r ∈ lay (lanes below a 0 0 (bits 0)) a g C.fin (node (node (node (bits 3) (bits 3)) (bits 257)) (φ.fill s)),
    ∀ d, r.pre + (r.back d).1 ≤ n d) ∧
  ∀ w, T w → ∀ v x y z, (v, x, y, z) ∈ X → ∀ i : Fin 6 × Fin 5,
    Kept.value E (through (num 0) 0 0 0 0 0 w) C.fin (pair (pair (code i) (num z)) s) = (Kept.value E w M.ans (pair v s)).map (poly (code i))
end MoulinMajority.Counted.Kept
