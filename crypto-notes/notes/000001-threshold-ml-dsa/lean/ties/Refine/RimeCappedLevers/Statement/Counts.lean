import Refine.RimeCappedLevers.Statement.Tests
/-! # Counts (section 7)

A call on the counts gives a result and the counts after it, which can differ from those before it also at a refusal. Hs s holds the
matrix of the scored row s + 1. On a row that keeps no ledger Holds is true, and no response is charged. -/
noncomputable section
namespace Refine.RimeCappedLevers
open Classical Finset Rust Fips204 RimeCapped
open RimeCappedAny (KeepsLedger)

/-- The clocks. -/
structure Now where (reading late : ℕ)
/-- The fields of the first file, with the clocks at the making of the counts in the place of its date. Here made counts Commits, and
wraps at 2^64. -/
structure Counts where
  (gid : Bytes) (i : ℕ) (ρ : Row) (way : Way) (most : Limits) (since : Now) (made att res mark top : ℕ) (U : ℕ → ℕ)
  (matrices : Option Matrices) (pending : List Pair) (slots : Finset (Bytes × ℕ)) (unsaved : Bool) (serial : ℕ) (waiting : Bool)
abbrev Step (α : Type) := Except Why α × Counts
variable (φ : Fns)
/-- c' of a value, or zero if it has none. -/
def charged (ctilde : Bytes) : R := (short φ ctilde).getD (.replicate _ 0)

namespace Matrices
variable (M : Matrices) (ρ : Row)
def add (x : Pair) : Matrices := let c := charged φ x.1
  ⟨fun j => M.Gs j + auto c j, fun s a b => M.Hs s a b + ((inRow x.2 (s + 1)).map fun i => turn c i a * turn c i b).sum⟩
def Under (mu : ℕ) : Prop := ∀ s < 5,
  let D (a b : ℕ) : ℤ := (if a = b then mu else 0) - M.load ρ s a b
  let d := (range 256).sup fun a => (range (a + 1)).sup fun b => (D a b).natAbs
  d ≠ 0 ∧ (factor (fun a b => 2 ^ Nat.findGreatest (2 ^ · * d ≤ 2 ^ 60) 60 * D a b - if a = b then 2 ^ 39 else 0) 256).isSome
/-- The new top of Reset. The lower end starts at zero if no diagonal entry is above it. -/
def bound (top : ℕ) : ℕ :=
  let lo := (range 1280).sup fun p => (M.load ρ (p / 256) (p % 256) (p % 256)).toNat
  ((fun x : ℕ × ℕ => let mu := (x.1 + x.2) / 2
    if x.1 + 1 < x.2 then (if Under M ρ mu then (x.1, mu) else (mu, x.2)) else x)^[12] (lo, top)).2
/-- The entries in the order in which they are written. -/
def list : List ℤ := (List.range 128).map M.Gs ++
  (List.range 5).flatMap fun s => (List.range 256).flatMap fun a => (List.range (a + 1)).map (M.Hs s a)
def bytes (M : Option Matrices) : Bytes := (M.elim [] list).flatMap fun x => le 4 (x % 2 ^ 32).toNat
end Matrices
def matricesName (gid : Bytes) (i : ℕ) (b : Bytes) : Bytes := φ.H "matrices" [gid, le 2 i, b]

namespace Counts
variable (c : Counts)
/-- The counts at zero. By a clock the four amounts start at zero too. -/
def zero (gid : Bytes) (i : ℕ) (ρ : Row) (way : Way) (since : Now := ⟨0, 0⟩) : Counts :=
  ⟨gid, i, ρ, way, if way = .disk then ρ.limits else ⟨0, 0, 0, 0⟩, since, 0, 0, 0, 0, 0, 0, none, [], ∅, false, 0, false⟩
/-- (S4) The making of counts by a clock. -/
def byClock (gid : Bytes) (i : ℕ) (ρ : Row) (way : Way) (now : Now) : Except Why Counts := do
  need (∃ start stop, way = .clock start stop ∧ start ≤ now.late) .refused; pure (zero gid i ρ way now)
/-- The two halves of Holds(x). -/
def Holds₁ (x : ℕ) : Prop := KeepsLedger c.ρ → ∀ t < 128, c.U t + (#c.slots + x) * (4 * 490 * 256) ≤ c.most.one
def Holds₂ (x : ℕ) : Prop := KeepsLedger c.ρ → c.top + (#c.slots + x) * (4 * 490 * c.ρ.bB) ≤ c.most.two
def Lists (cm : Bytes) : Prop := ∃ s, (cm, s) ∈ c.slots
def close (cm : Bytes) : Counts := { c with slots := {x ∈ c.slots | x.1 ≠ cm} }
/-- (S6) What the token of a Commit reads, and the raise of made. -/
def stamped : Bytes := [c.att, c.made, c.since.reading, c.since.late].flatMap (le 8)
def stamp : Counts := { c with made := (c.made + 1) % 2 ^ 64 }
def fold : Counts := if c.pending = [] then c else
  { c with matrices := some (c.pending.foldl (Matrices.add φ) (c.matrices.getD .zero)), pending := [], unsaved := true }
def reset : Counts := let c := c.fold φ; { c with top := Matrices.bound (c.matrices.getD .zero) c.ρ c.top, mark := c.res }
def charge (x : Pair) : Counts := let c := if c.pending.length = 64 then c.fold φ else c
  { c with U := fun t => c.U t + Spec (charged φ x.1) t, top := c.top + 490 * c.ρ.bB, pending := c.pending ++ [x] }
/-- (S4) The difference of numbers stops at zero. -/
def accrue (now : Now) : Counts := match c.way with
  | .disk => c
  | .clock start stop => if stop < now.late then c else
    let up (old bound : ℕ) := max old (bound * min (now.reading - c.since.reading) (now.late - c.since.late) / (stop - start))
    { c with most := ⟨up c.most.att c.ρ.Qa, up c.most.res c.ρ.Q, up c.most.one c.ρ.B1, up c.most.two c.ρ.B2⟩ }
/-- (C2), and the raise of att and of the open slots. -/
def «open» (cm : Bytes) (now : Now) : Step Unit :=
  if c.waiting ∨ c.Lists cm then (.error .refused, c) else
  let c := c.accrue now
  if c.most.att < c.att + c.ρ.K ∨ ¬ c.Holds₁ c.ρ.ns then (.error .spent, c) else
  let c := if ¬ c.Holds₂ c.ρ.ns ∧ c.mark < c.res then c.reset φ else c
  if ¬ c.Holds₂ c.ρ.ns then (.error .spent, c) else
  (.ok (), { c with att := c.att + c.ρ.K, slots := c.slots ∪ {cm} ×ˢ range c.ρ.ns })
/-- The tests of (C8) on slots, values and res for the pairs l, each with its slot, then the raise of res, the charges and the close
of these slots. Respond hands over fit values alone. -/
def answer (cm : Bytes) (l : List (ℕ × Pair)) (now : Now) : Step Unit :=
  if c.waiting ∨ l = [] ∨ ¬ (l.map (·.1)).Nodup ∨ (∃ x ∈ l, (cm, x.1) ∉ c.slots) ∨ ∃ x ∈ l, fit φ x.2.1 = none then
    (.error .refused, c) else
  let c := c.accrue now
  if c.most.res < c.res + l.length then (.error .spent, c) else
  let c := { c with res := c.res + l.length }
  let c := if KeepsLedger c.ρ then (l.map (·.2)).foldl (charge φ) c else c
  (.ok (), { c with slots := c.slots \ {cm} ×ˢ (l.map (·.1)).toFinset })

/-! ## On disk -/
def body : Bytes :=
  c.gid ++ le 2 c.i ++ ([c.att, c.res, c.mark, c.top] ++ (List.range 128).map c.U).flatMap (le 8) ++
    matricesName φ c.gid c.i (Matrices.bytes c.matrices) ++ le 1 c.pending.length ++
    c.pending.flatMap fun x => x.1 ++ bitsToBytes ((List.range' 256 1280).map (· ∈ x.2))
def check : Bytes := φ.H "counts" [c.body φ]
/-- (S3) The strings to write, which are empty by a clock, with the reply held back. -/
def hold (reply : Bytes) : Held × Counts :=
  (⟨if c.way = .disk then c.body φ ++ c.check φ else [],
    if c.way = .disk ∧ c.unsaved then some (Matrices.bytes c.matrices) else none, c.check φ, c.serial + 1, reply⟩,
    { c with serial := c.serial + 1, waiting := true })
/-- Both strings to write again, with an empty reply. -/
def rewrite : Held × Counts := hold φ { c with unsaved := true } []
def release (h : Held) : Step Bytes :=
  if ¬ c.waiting ∨ c.serial ≠ h.serial ∨ c.check φ ≠ h.check then (.error .refused, c) else
  (.ok h.reply, { c with waiting := false, unsaved := false })
/-- (S2) The tests of a load. -/
def read (gid : Bytes) (i : ℕ) (ρ : Row) (head matrices : Bytes) : Except Why Counts := do
  let count := num head 1186 1; let stop := 1187 + 208 * count; let word (a : ℕ) := num head (66 + 8 * a) 8
  need (count ≤ 64 ∧ head.length = stop + 64) .malformed
  need (φ.H "counts" [head.take stop] = head.drop stop) .nobody
  need (head.take 66 = gid ++ le 2 i) .refused
  need (matricesName φ gid i matrices = part head 1122 64) .nobody
  let pair (a : ℕ) : Pair := let b := part head (1187 + 208 * a) 208
    (b.take 48, (List.range' 256 1280).filter fun p => (bytesToBits (b.drop 48))[p - 256]!)
  let c : Counts := { zero gid i ρ .disk with
    att := word 0, res := word 1, mark := word 2, top := word 3, U := fun t => word (4 + t), pending := (List.range count).map pair }
  need (c.att ≤ ρ.Qa ∧ c.res ≤ ρ.Q ∧ c.mark ≤ c.res ∧ count ≤ c.res ∧ c.Holds₁ 0 ∧ c.Holds₂ 0 ∧
    (∀ x ∈ c.pending, (fit φ x.1).isSome ∧ ∀ s < 5, (inRow x.2 (s + 1)).length = ρ.m) ∧
    (¬ KeepsLedger ρ → c.mark = 0 ∧ c.top = 0 ∧ count = 0 ∧ ∀ t < 128, c.U t = 0)) .nobody
  let n := if KeepsLedger ρ then c.res - count else 0; let M := Matrices.read matrices
  need (matrices.length = if n = 0 then 0 else 4 * 164608) .malformed
  need (n ≠ 0 → M.Gs 0 = 48 * n ∧ ∀ x ∈ Matrices.list M, |x| ≤ 48 * n) .nobody
  pure { c with matrices := if n = 0 then none else some M }
/-- What all counts keep: the amounts stay within the row's bounds, and the counts, the sums and the open slots within the
amounts. With no ledger all its values are zero. -/
structure Capped : Prop where
  (most : c.most.att ≤ c.ρ.Qa ∧ c.most.res ≤ c.ρ.Q ∧ c.most.one ≤ c.ρ.B1 ∧ c.most.two ≤ c.ρ.B2)
  (att : c.att ≤ c.most.att) (res : c.res ≤ c.most.res) (slots : #c.slots ≤ c.att) (one : c.Holds₁ 0) (two : c.Holds₂ 0)
  (bare : ¬ KeepsLedger c.ρ → c.mark = 0 ∧ c.top = 0 ∧ (∀ t < 128, c.U t = 0) ∧ c.pending = [] ∧ c.matrices = none)
end Counts
end Refine.RimeCappedLevers
