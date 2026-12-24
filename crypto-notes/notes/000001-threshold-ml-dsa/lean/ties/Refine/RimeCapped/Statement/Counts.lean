import Refine.RimeCapped.Statement.Tests
/-! # Counts (section 7 of specs/rime-capped.md)

A call on the counts gives a result and the counts after it, which can differ from those before it also at a refusal. -/
noncomputable section
namespace Refine.RimeCapped
open Classical Finset Rust Fips204

inductive Way | disk | clock (start stop : ℕ)
/-- The clocks. -/
structure Now where (elapsed late : ℕ)
/-- The commitment hash and the places of an attempt that a response answers. -/
abbrev Pair := Bytes × List ℕ
/-- Gs, and the entries Hs r a b with b at most a. -/
structure Matrices where (Gs : ℕ → ℤ) (Hs : ℕ → ℕ → ℕ → ℤ)
/-- What stands for Qa, Q, B1 and B2. -/
structure Limits where (att res one two : ℕ)
/-- The matrices are none while no pair was folded. slots holds each open slot with its handle cm. unsaved says that the matrices
are newer than the last released record, serial counts the records, and waiting says that the last one is not yet released. By a
clock, made is the date that the process passed when it made the counts. -/
structure Counts where
  (gid : Bytes) (i : ℕ) (ρ : Row) (way : Way) (most : Limits) (att res mark top : ℕ) (U : ℕ → ℕ)
  (matrices : Option Matrices) (pending : List Pair) (slots : Finset (Bytes × ℕ)) (unsaved : Bool) (serial : ℕ) (waiting : Bool)
  (made : ℕ)
/-- The strings to write, and the reply that waits for them. -/
structure Held where (head : Bytes) (matrices : Option Bytes) (check : Bytes) (serial : ℕ) (reply : Bytes)
abbrev Step (α : Type) := Except Why α × Counts
variable (φ : Fns)
/-- The challenge of a commitment hash, or zero if its bytes run out. -/
def Fns.challenge (ctilde : Bytes) : R := (φ.ball ctilde).getD (.replicate _ 0)

namespace Matrices
variable (M : Matrices) (ρ : Row)
def zero : Matrices := ⟨0, 0⟩
def add (x : Pair) : Matrices := let c := φ.challenge x.1
  ⟨fun j => M.Gs j + auto c j, fun r a b => M.Hs r a b + ((inRow x.2 r).map fun i => turn c i a * turn c i b).sum⟩
/-- The entry of bA N(Gs) + (bB - bA) Hs in row r at a and b, for b at most a. -/
def load (r a b : ℕ) : ℤ := let j := a - b
  ρ.bA * (if j < 128 then M.Gs j else if j = 128 then 0 else -M.Gs (256 - j)) + (ρ.bB - ρ.bA) * M.Hs r a b
def Under (mu : ℕ) : Prop := ∀ r < 6,
  let D (a b : ℕ) : ℤ := (if a = b then mu else 0) - M.load ρ r a b
  let d := (range 256).sup fun a => (range (a + 1)).sup fun b => (D a b).natAbs
  d ≠ 0 ∧ (factor (fun a b => 2 ^ Nat.findGreatest (2 ^ · * d ≤ 2 ^ 60) 60 * D a b - if a = b then 2 ^ 39 else 0) 256).isSome
/-- The new top of Reset. The lower end starts at zero if no diagonal entry is above it. -/
def bound (top : ℕ) : ℕ :=
  let lo := (range 1536).sup fun p => (M.load ρ (p / 256) (p % 256) (p % 256)).toNat
  ((fun x : ℕ × ℕ => let mu := (x.1 + x.2) / 2
    if x.1 + 1 < x.2 then (if M.Under ρ mu then (x.1, mu) else (mu, x.2)) else x)^[12] (lo, top)).2
/-- The entries in the order in which they are written. -/
def list : List ℤ := (List.range 128).map M.Gs ++
  (List.range 6).flatMap fun r => (List.range 256).flatMap fun a => (List.range (a + 1)).map (M.Hs r a)
def bytes (M : Option Matrices) : Bytes := (M.elim [] list).flatMap fun x => le 4 (x % 2 ^ 32).toNat
def read (b : Bytes) : Matrices := let x (p : ℕ) : ℤ := Int.bmod (num b (4 * p) 4) (2 ^ 32)
  ⟨x, fun r a b => x (128 + 32896 * r + a * (a + 1) / 2 + b)⟩
end Matrices

def Row.limits (ρ : Row) : Limits := ⟨ρ.Qa, ρ.Q, ρ.B1, ρ.B2⟩
namespace Counts
variable (c : Counts)
/-- The counts at zero. By a clock the four amounts start at zero too. -/
def zero (gid : Bytes) (i : ℕ) (ρ : Row) (way : Way) (made : ℕ := 0) : Counts :=
  ⟨gid, i, ρ, way, if way = .disk then ρ.limits else ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 0, none, [], ∅, false, 0, false, made⟩
/-- The two halves of Holds(x). -/
def Holds₁ (x : ℕ) : Prop := ∀ t < 128, c.U t + (#c.slots + x) * (4 * 490 * 256) ≤ c.most.one
def Holds₂ (x : ℕ) : Prop := c.top + (#c.slots + x) * (4 * 490 * c.ρ.bB) ≤ c.most.two
def Lists (cm : Bytes) : Prop := ∃ s, (cm, s) ∈ c.slots
def close (cm : Bytes) : Counts := { c with slots := {x ∈ c.slots | x.1 ≠ cm} }
def fold : Counts := if c.pending = [] then c else
  { c with matrices := some (c.pending.foldl (Matrices.add φ) (c.matrices.getD .zero)), pending := [], unsaved := true }
def reset : Counts := let c := c.fold φ; { c with top := (c.matrices.getD .zero).bound c.ρ c.top, mark := c.res }
def charge (x : Pair) : Counts := let c := if c.pending.length = 64 then c.fold φ else c
  { c with U := fun t => c.U t + Spec (φ.challenge x.1) t, top := c.top + 490 * c.ρ.bB, pending := c.pending ++ [x] }
/-- (S4) -/
def accrue (now : Now) : Counts := match c.way with
  | .disk => c
  | .clock start stop => if stop < now.late then c else
    let up (old bound : ℕ) := max old (bound * min (min now.elapsed (now.late - start)) (now.late - c.made) / (stop - start))
    { c with most := ⟨up c.most.att c.ρ.Qa, up c.most.res c.ρ.Q, up c.most.one c.ρ.B1, up c.most.two c.ρ.B2⟩ }
/-- (C2), and the raise of att and of the open slots. -/
def «open» (cm : Bytes) (now : Now) : Step Unit :=
  if c.waiting ∨ c.Lists cm then (.error .refused, c) else
  let c := c.accrue now
  if c.most.att < c.att + c.ρ.K ∨ ¬ c.Holds₁ c.ρ.ns then (.error .spent, c) else
  let c := if ¬ c.Holds₂ c.ρ.ns ∧ c.mark < c.res then c.reset φ else c
  if ¬ c.Holds₂ c.ρ.ns then (.error .spent, c) else
  (.ok (), { c with att := c.att + c.ρ.K, slots := c.slots ∪ {cm} ×ˢ range c.ρ.ns })
/-- The tests of (C8) on slots and res for the pairs l, each with its slot, then the raise of res, the charges and the close of
these slots. -/
def answer (cm : Bytes) (l : List (ℕ × Pair)) (now : Now) : Step Unit :=
  if c.waiting ∨ l = [] ∨ ¬ (l.map (·.1)).Nodup ∨ ∃ x ∈ l, (cm, x.1) ∉ c.slots then (.error .refused, c) else
  let c := c.accrue now
  if c.most.res < c.res + l.length then (.error .spent, c) else
  let c := (l.map (·.2)).foldl (charge φ) { c with res := c.res + l.length }
  (.ok (), { c with slots := c.slots \ {cm} ×ˢ (l.map (·.1)).toFinset })

/-! ## On disk -/
def body : Bytes :=
  c.gid ++ le 2 c.i ++ ([c.att, c.res, c.mark, c.top] ++ (List.range 128).map c.U).flatMap (le 8) ++
    φ.H "matrices" [c.gid, le 2 c.i, Matrices.bytes c.matrices] ++ le 1 c.pending.length ++
    c.pending.flatMap fun x => x.1 ++ bitsToBytes ((List.range 1536).map (· ∈ x.2))
def check : Bytes := φ.H "counts" [c.body φ]
/-- (S3) The strings to write, which are empty by a clock, with the reply held back. -/
def hold (reply : Bytes) : Held × Counts :=
  (⟨if c.way = .disk then c.body φ ++ c.check φ else [],
    if c.way = .disk ∧ c.unsaved then some (Matrices.bytes c.matrices) else none, c.check φ, c.serial + 1, reply⟩,
    { c with serial := c.serial + 1, waiting := true })
def release (h : Held) : Step Bytes :=
  if ¬ c.waiting ∨ c.serial ≠ h.serial ∨ c.check φ ≠ h.check then (.error .refused, c) else
  (.ok h.reply, { c with waiting := false, unsaved := false })
/-- (S2) The tests of a load. -/
def read (gid : Bytes) (i : ℕ) (ρ : Row) (head matrices : Bytes) : Except Why Counts := do
  let count := num head 1186 1; let stop := 1187 + 240 * count; let word (a : ℕ) := num head (66 + 8 * a) 8
  need (count ≤ 64 ∧ head.length = stop + 64) .malformed
  need (φ.H "counts" [head.take stop] = head.drop stop) .nobody
  need (head.take 66 = gid ++ le 2 i) .refused
  need (φ.H "matrices" [gid, le 2 i, matrices] = part head 1122 64) .nobody
  let pair (a : ℕ) : Pair := let b := part head (1187 + 240 * a) 240
    (b.take 48, (List.range 1536).filter ((bytesToBits (b.drop 48))[·]!))
  let c : Counts := { zero gid i ρ .disk with
    att := word 0, res := word 1, mark := word 2, top := word 3, U := fun t => word (4 + t), pending := (List.range count).map pair }
  need (c.att ≤ ρ.Qa ∧ c.res ≤ ρ.Q ∧ c.mark ≤ c.res ∧ count ≤ c.res ∧ c.Holds₁ 0 ∧ c.Holds₂ 0 ∧
    ∀ x ∈ c.pending, (∃ y ∈ φ.ball x.1, Passes y) ∧ ∀ r < 6, (inRow x.2 r).length = ρ.m) .nobody
  let n := c.res - count; let M := Matrices.read matrices
  need (matrices.length = if n = 0 then 0 else 4 * 197504) .malformed
  need (n ≠ 0 → M.Gs 0 = 49 * n ∧ ∀ x ∈ M.list, |x| ≤ 49 * n) .nobody
  pure { c with matrices := if n = 0 then none else some M }
/-- What all counts keep: the amounts stay within the row's bounds, and the counts, the sums and the open slots within the
amounts. -/
structure Capped : Prop where
  (most : c.most.att ≤ c.ρ.Qa ∧ c.most.res ≤ c.ρ.Q ∧ c.most.one ≤ c.ρ.B1 ∧ c.most.two ≤ c.ρ.B2)
  (att : c.att ≤ c.most.att) (res : c.res ≤ c.most.res) (one : c.Holds₁ 0) (two : c.Holds₂ 0)
end Counts
end Refine.RimeCapped
