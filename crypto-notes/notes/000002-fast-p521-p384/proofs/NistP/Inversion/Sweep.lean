import NistP.Inversion.Hull

/-!
# A backward search that the kernel runs fast

A state has at most three predecessors under a step.  The search walks the tree of predecessors depth first.  It keeps
every predecessor that meets the inequalities `|a f + b g| ≤ bound` known for its step number and counter, and drops
most that break one.  If the tree dies out, no run from a start of the given size passes through its root.

The kernel spends about as long on one product of long numerals as on one of short numerals.  So the inequalities
of a counter are packed, 72 bits each, into numerals `U` and `V`, and one test checks them all:
`K + U (F >> s) + V (G >> s)` must have no bit under a mask `H`.  Here `F` and `G` are `2^T + f` and `2^T + g`, or `2^T - f`
and `2^T - g`, so that no sign has to be looked at; `T` is `b + 1` for inputs of `b` bits (and is not the field `T` of a
certificate).  The code for one step number and counter is built once, with its numerals in place, and the kernel
remembers it.

This file imports no library.  `SweepSound.lean` proves the search sound; nothing here has to be trusted.
-/
set_option linter.unusedVariables false

namespace NistP.Inversion
namespace Sweep

/-- `k n`, with `n` evaluated to a numeral first. -/
noncomputable def force {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (k n) (fun m _ => k m) (Nat.add n 1)

/-- `k i`, with `i` evaluated first. -/
noncomputable def forceZ {α : Type} (i : Int) (k : Int → α) : α :=
  Int.rec (motive := fun _ => α) (fun n => force n fun n => k (.ofNat n))
    (fun n => force n fun n => k (.negSucc n)) i

/-- What the search does at one step number and counter: `run F G` is true only when the tree below
the state has died out. -/
structure Code where
  run : Nat → Nat → Bool

/-- What is known at one step number: the kind of the step, and `|a f + b g| ≤ bound` for the pairs `(a, b)` listed
for the counter.  The tests drop the low `shift` bits of `f` and `g`. -/
structure Level where
  kind : Kind
  normals : Int → List (Int × Int)
  bound : Nat
  shift : Nat

/-- The sum of `a_i 2^(72 i)`. -/
def pack (l : List Int) : Int := l.foldr (fun a x => a + 2 ^ 72 * x) 0

/-- The largest `|a| + |b|`. -/
def spread (l : List (Int × Int)) : Nat := l.foldr (fun w z => max z (w.1.natAbs + w.2.natAbs)) 0

/-- The pairs for `(p f + q g, r f + s g)`, written on `(f, g)`. -/
def through (l : List (Int × Int)) (p q r s : Int) : List (Int × Int) :=
  l.map fun w => (w.1 * p + w.2 * r, w.1 * q + w.2 * s)

/-- A list of pairs, packed: first entries, second entries and ones, modulo `N`; and the spread. -/
structure Table where
  U : Nat
  V : Nat
  E : Nat
  N : Nat
  Z : Nat

noncomputable def table (l : List (Int × Int)) : Table :=
  force (2 ^ (72 * l.length)) fun N =>
  force (pack (l.map Prod.fst) % N).toNat fun U => force (pack (l.map Prod.snd) % N).toNat fun V =>
  force (pack (l.map fun _ => 1)).toNat fun E => force (spread l) fun Z => ⟨U, V, E, N, Z⟩

/-- The numerals of one test.  The pairs are scaled, by the larger of their spread and `z`, so that a state within the
bound leaves a value in `[0, 2^67)` in each field of `K + U (F >> s) + V (G >> s)`; `H` masks the five bits above. -/
noncomputable def scaled {α : Type} (t : Table) (z ρ s o : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  Table.rec (motive := fun _ => α) (fun U V E N Z =>
    force ((2 ^ 66 * 2 ^ s - 1) / (ρ + max Z z * (2 ^ s - 1))) fun m =>
    force (m * U % N) fun U => force (m * V % N) fun V =>
    force (2 ^ 66 * E + (N - o * (U + V) % N)) fun K => force (E * (2 ^ 72 - 2 ^ 67)) fun H => k U V K H) t

/-- The same, or a test that nothing passes. -/
noncomputable def optional {α : Type} (b : Bool) (t : Table) (z ρ s o : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  Bool.rec (motive := fun _ => α) (k 0 0 1 1) (scaled t z ρ s o k) b

set_option hygiene false in
/-- One test. -/
local macro "passes%" U:term:max V:term:max K:term:max H:term:max : term =>
  `(Nat.beq 0 (Nat.land $H (Nat.add (Nat.add $K (Nat.mul $U (Nat.shiftRight F s))) (Nat.mul $V (Nat.shiftRight G s)))))

/-- `Bool.rec` into `Bool`: the value for false comes first. -/
local macro "pick%" a:term:max b:term:max c:term:max : term => `(@Bool.rec (fun _ => Bool) $a $b $c)

set_option hygiene false in
/-- The last two predecessors: `g` odd with and without an exchange. -/
local macro "odd%" A:term:max B:term:max : term =>
  `(pick% (pick% true ((next y₂).run (Nat.sub (Nat.add G G) F) $B) (passes% U₃ V₃ K₃ H₃))
      (pick% false (pick% true ((next y₂).run (Nat.sub (Nat.add G G) F) $B) (passes% U₃ V₃ K₃ H₃))
        ((next y₁).run F (Nat.sub (Nat.add G G) $A)))
      (passes% U₂ V₂ K₂ H₂))

set_option hygiene false in
/-- All three predecessors, written out so that the kernel unfolds nothing. -/
local macro "three%" A:term:max B:term:max : term =>
  `(Code.mk fun F G => pick% (odd% $A $B)
      (pick% false (odd% $A $B) ((next y₁).run F (Nat.sub (Nat.add G G) O))) (passes% U₁ V₁ K₁ H₁))

/-- The code for counter `y`, one step after the level `lv`.  Where a halving is the only predecessor it is not
tested; the tests further down catch it. -/
noncomputable def node (T : Nat) (lv : Level) (next : Int → Code) (y : Int) : Code :=
  Level.rec (motive := fun _ => Code) (fun kind Q ρ s =>
  Kind.rec (motive := fun _ => Code) (fun swapAdd keepAdd inc off =>
  force (2 ^ T) fun O => forceZ (y - bit inc) fun y₁ => forceZ (-y - bit off) fun y₂ =>
  Bool.rec (motive := fun _ => Code)
    ⟨fun F G => (next y₁).run F (Nat.sub (Nat.add G G) O)⟩
    (force (min s T) fun s => force (2 * O) fun O₂ => force (2 ^ (T - s)) fun o =>
      scaled (table (through (Q y₁) 1 0 0 2)) (table (through (Q y₁) 1 0 (-sign keepAdd) 2)).Z ρ s o
        fun U₁ V₁ K₁ H₁ =>
      optional (decide (y₁ < 0)) (table (through (Q y₁) 1 0 (-sign keepAdd) 2))
        (table (through (Q y₁) 1 0 0 2)).Z ρ s o fun U₂ V₂ K₂ H₂ =>
      optional (decide (0 ≤ y₂)) (table (through (Q y₂) (-sign swapAdd) (2 * sign swapAdd) 1 0)) 0 ρ s o
        fun U₃ V₃ K₃ H₃ =>
      Bool.rec (motive := fun _ => Code)
        (Bool.rec (motive := fun _ => Code) (three% (Nat.sub O₂ F) (Nat.sub O₂ F)) (three% (Nat.sub O₂ F) F) swapAdd)
        (Bool.rec (motive := fun _ => Code) (three% F (Nat.sub O₂ F)) (three% F F) swapAdd) keepAdd)
    (decide (y₁ < 0) || decide (0 ≤ y₂))) kind) lv

/-- The search through the levels of the list, latest step first; `base` decides about what survives. -/
noncomputable def codes (T : Nat) (base : Int → Code) (l : List Level) : Int → Code :=
  List.rec (motive := fun _ => Int → Code) base (fun lv _ next y => node T lv next y) l

/-- Nothing may survive. -/
def never : Int → Code := fun _ => ⟨fun _ _ => false⟩

/-- Part `i` of `N`: go on only where `|g| mod N = i`.  An odd `N` gives parts of like size. -/
noncomputable def part (T N i : Nat) (c : Int → Code) (y : Int) : Code :=
  force (2 ^ T) fun O => force N fun N => force i fun i =>
  ⟨fun F G => pick% true ((c y).run F G) (Nat.beq i (Nat.mod (Nat.add (Nat.sub G O) (Nat.sub O G)) N))⟩

/-- The trees below all states of the list die out. -/
noncomputable def allDie (T : Nat) (c : Int → Code) (l : List State) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun s _ ih =>
    forceZ s.y fun y => force (2 ^ T + s.f).toNat fun F => force (2 ^ T + s.g).toNat fun G =>
      pick% false ih ((c y).run F G)) l

/-- About the binary logarithm, for numbers below `2^2048`.  Only the sharpness of the tests depends on it. -/
noncomputable def bits (n : Nat) : Nat :=
  [1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1].foldr (fun k c b =>
    Bool.rec (motive := fun _ => Nat) (c b) (force (b + k) c) (Nat.ble (2 ^ (b + k)) n)) id 0

end Sweep

namespace Cert
open Sweep
variable (C : Cert)

/-- The slabs of phase `k` and counter `y` as pairs with `|a x + b z| ≤ C.T`: those with this right side, and those on
an axis scaled to it.  Others are dropped, which only weakens the tests. -/
def normals (k : Nat) (y : Int) : List (Int × Int) :=
  (C.polyAt (C.phase k) y).filterMap fun w =>
    if w.c = C.T then some (w.a, w.b)
    else if w.b = 0 then some ((w.a.natAbs * C.T / w.c : Nat), 0)
    else if w.a = 0 then some (0, (w.b.natAbs * C.T / w.c : Nat))
    else none

/-- The levels `n - 1, .., n - d` for a start in `num / den` times the first sets. -/
noncomputable def levels (num den n d : Nat) : List Level :=
  Nat.rec (motive := fun _ => Nat → List Level) (fun _ => []) (fun _ ih j =>
    force (j - 1) fun j => force (j % C.phases.length) fun k =>
    force (C.T * (C.B ^ j * num) / (C.A ^ j * den)) fun ρ => force (bits ρ - bits C.T - 20) fun s =>
      ⟨(C.phase k).kind, C.normals k, ρ, s⟩ :: ih j) d n

/-- From a start in `num / den` times the first sets: after `n` steps every state with `g ≠ 0` has
`|f|, |g| < k` and `|y| ≤ D`. -/
def endsSmall (num den n k : Nat) : Bool :=
  decide (0 < C.A) &&
  C.excludes (C.phase n) (k * (C.A ^ n * den)) (C.A ^ n * den) (C.B ^ n * num) &&
  C.excludes (C.phase n) (C.A ^ n * den) (k * (C.A ^ n * den)) (C.B ^ n * num) &&
  C.tailExcludes (C.phase n).gp (C.phase n).fp (C.A ^ n * den) (C.A ^ n * den) (C.B ^ n * num) 0 &&
  C.tailExcludes (C.phase n).fm (C.phase n).gm (C.A ^ n * den) (C.A ^ n * den) (C.B ^ n * num) 0

/-- The states with `|y| ≤ D`, odd `q ≤ f < k` and `0 < |g| < k`. -/
def ends (k q : Nat) : List State :=
  (List.range (2 * C.D + 1)).flatMap fun (i : Nat) =>
    ((List.range k).filter fun f => f % 2 = 1 && q ≤ f).flatMap fun (f : Nat) =>
      ((List.range k).filter fun g => g ≠ 0).flatMap fun (g : Nat) =>
        [⟨(i : Int) - C.D, f, g⟩, ⟨(i : Int) - C.D, f, -g⟩]

/-- For inputs of `b` bits: after `n` steps no state has `g ≠ 0` and `|f| ≥ q`, by a search of depth `d`. -/
noncomputable def sweeps (b n k q d : Nat) : Bool :=
  C.endsSmall (2 ^ b) 1 n k && allDie (b + 1) (codes (b + 1) never (C.levels (2 ^ b) 1 n d)) (C.ends k q)

/-- Part `i` of `N` of the search, cut at depth `e` and followed for `d` more levels. -/
noncomputable def sweepsPart (b n k q e d N i : Nat) : Bool :=
  allDie (b + 1) (codes (b + 1) (part (b + 1) N i (codes (b + 1) never (C.levels (2 ^ b) 1 (n - e) d)))
    (C.levels (2 ^ b) 1 n e)) (C.ends k q)

end Cert
end NistP.Inversion
