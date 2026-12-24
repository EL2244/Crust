import Refine.GlazeLasting.Statement.SetupShape
import Refine.GlazeLasting.Statement.SetupBits
import Refine.GlazeLasting.Statement.Streams
import Refine.GlazeLasting.Statement.Grown
/-! # Links and transfers of a set-up (section 5.1 of specs/glaze-lasting.md), at 341 transfers for trees -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Classical Rust Finset
open Common (Bytes)
open Mldsa (read)
open Glaze (F Flow cshake digest stream)
open GlazeJoined (zeros cut)
open MoulinUnaided.Wire (xor packMod unpack)
open Trees (Grown)
open glaze_lasting (error.Abort)

/-! ## Links -/
def psid (sid : Bytes) (a b : ℕ) : Bytes := digest cshake "glaze-lasting/pair-sid" [sid, le 1 (min a b) ++ le 1 (max a b)]
section
variable (π : Pairs) (sid dg : Bytes) (o r : ℕ)
/-- The bytes m under the pad, and the tag on padded bytes, from i to h. One of them is the member at place o. -/
def padded (i h : ℕ) (m : Bytes) : Bytes := xor m (read (π.stream o "glaze-lasting/link-pad" i h [psid sid i h, le 1 r]) 0 m.length)
def linkTag (i h : ℕ) (x : Bytes) : Bytes := read (π.stream o "glaze-lasting/link-tag" i h [psid sid i h, le 1 r, dg, x]) 0 32
def sealed (m : Bytes) : Bytes := let x := padded π sid o r π.party π.set[o]! m; x ++ linkTag π sid dg o r π.party π.set[o]! x
def unsealed (y : Bytes) : Option Bytes := let x := y.take (y.length - 32)
  if 32 ≤ y.length ∧ y.drop (y.length - 32) = linkTag π sid dg o r π.set[o]! π.party x then some (padded π sid o r π.set[o]! π.party x) else none
end

/-! ## Runs -/
structure Run where
  psid : Bytes
  (chooser holder number : ℕ)
/-- A byte for each choice and 32 bytes for each string. -/
structure Picked where (choices strings : Bytes)
/-- The choices u_0 and the columns V, where column 8 τ + e is V_(τ,e). -/
structure Chooser where
  run : Run
  choices : Bits
  columns : ℕ → Bits
/-- The digits, the columns W and the seed. -/
structure Holder where
  run : Run
  digits : List ℕ
  columns : ℕ → Bits
  seed : Bytes
namespace Run
variable (ρ : Run)
/-- The bytes of a column. -/
def size : ℕ := if ρ.number = 1 then 90 else 63
def way : Bytes := le 1 ρ.chooser ++ le 1 ρ.holder ++ le 1 ρ.number
def names : Trees.Names := Trees.names ρ.psid ρ.chooser ρ.holder ρ.number
def label (l : String) : Bytes := prefixOf l [ρ.psid, ρ.way]
/-- G_(τ,x). -/
def G (τ x : ℕ) (leaf : Bytes) : Bits := let w := τ + 2 ^ 16 * x
  flowBits (turbo (ρ.label "glaze-lasting/run-bits") w (read (turbo (ρ.label "glaze-lasting/run-leaf") w leaf) 0 32))
/-- The sum of G over the leaves whose place has bit e set, or over all for e = 8. Leaf x stands at the place x XOR Δ. -/
def spread (τ : ℕ) (leaves : Bytes) (Δ e : ℕ) : Bits :=
  ∑ y ∈ range 256 with e = 8 ∨ y.testBit e, ρ.G τ (y ^^^ Δ) ((leaves.drop (32 * y)).take 32)
/-- chi_ν: 20 bytes of the stream before the masks, and x^e at place s for mask 8 s + e. -/
def chi (seed : Bytes) (ν : ℕ) : Bits := let n := 8 * ρ.size - 160
  if ν < n then bitsOf (read (stream cshake "glaze-lasting/run-weights" [ρ.psid ++ ρ.way, seed]) (20 * ν) 20) else Pi.single (ν - n) 1
/-- The sum over the rows of the byte of tree τ times chi. -/
def weighed (columns : ℕ → Bits) (seed : Bytes) (τ : ℕ) : Bits := ∑ ν ∈ range (8 * ρ.size), times (fun e => columns (8 * τ + e) ν) (ρ.chi seed ν)
/-- out(ν, y), for the 27 bytes with the bits y. -/
def out (ν : ℕ) (y : Bits) : Bytes := read (turbo (ρ.label "glaze-lasting/run-out") ν (bytesOf 27 y ++ zeros 5)) 0 32
variable (O : Grown)
/-- Step 1: the messages of the trees and the corrections. -/
def grow (roots strings : Bytes) : Chooser × Bytes :=
  let sum τ := ρ.spread τ (O.leaves ρ.names 8 τ (cut 32 27 roots)[τ]!) 0
  (⟨ρ, sum 0 8, fun c => sum (c / 8) (c % 8)⟩, O.grow ρ.names 8 (cut 32 27 roots) ((cut 64 216 strings).map (cut 32 2)) ++
    (List.range' 1 26).flatMap fun τ => bytesOf ρ.size (sum τ 8 + sum 0 8))
/-- Step 2. -/
def hold (y : Bytes) (p : Picked) (seed : Bytes) : Except error.Abort Holder := do
  let m := y.take 17280; let s := cut 32 216 p.strings; let Δ := O.digits 8 p.choices
  need (O.Passes ρ.names 8 m p.choices s) .Transfer
  let correction τ := if τ = 0 then 0 else bitsOf ((y.drop (17280 + (τ - 1) * ρ.size)).take ρ.size)
  pure ⟨ρ, Δ, fun c => let τ := c / 8
    ρ.spread τ (O.turned ρ.names 8 τ Δ (O.paths ρ.names 8 m p.choices s)) Δ[τ]! (c % 8) + bit Δ[τ]! (c % 8) • correction τ, seed⟩
end Run
/-- Steps 3 and 5: the first n transfers, and the answer. -/
def Chooser.answer (c : Chooser) (seed : Bytes) (n : ℕ) : Picked × Bytes :=
  (⟨(List.range n).map fun ν => .ofNat 256 (c.choices ν).val, (List.range n).flatMap fun ν => c.run.out ν (c.columns · ν)⟩,
    bytesOf 20 (∑ ν ∈ range (8 * c.run.size), c.choices ν • c.run.chi seed ν) ++ (List.range 27).flatMap fun τ => bytesOf 20 (c.run.weighed c.columns seed τ))
/-- Steps 4 and 5: the check, and both strings of the first n transfers. -/
def Holder.test (h : Holder) (y : Bytes) (n : ℕ) : Except error.Abort Bytes := do
  let part k := bitsOf ((y.drop (20 * k)).take 20)
  need (∀ τ < 27, h.run.weighed h.columns h.seed τ = part (τ + 1) + times (bit h.digits[τ]!) (part 0)) .Transfer
  pure <| (List.range n).flatMap fun ν => h.run.out ν (h.columns · ν) ++ h.run.out ν fun c => h.columns c ν + bit h.digits[c / 8]! (c % 8)

/-! ## One end of a pair -/
/-- The next turn is none after a refusal. handed holds K and D at the grower, and z and a at the holder. -/
structure End where
  psid : Bytes
  (own partner : ℕ)
  next : Option ℕ
  handed : Option (List F × List F)
  (under receiving : Option Picked)
  chooser : Option Chooser
  holder : Option Holder
  sending : Option Bytes
def due {α : Type} (x : Option α) : Except error.Abort α := x.elim (.error .State) .ok
namespace End
def start (sid : Bytes) (own partner : ℕ) (wide other : List F) : End :=
  ⟨Setup.psid sid own partner, own, partner, some 0, some (wide, other), none, none, none, none, none⟩
variable (O : Grown) (key : Bytes) (p : End)
def draw (l : String) (n : ℕ) : Bytes := read (Draws.stream key l p.partner) 0 n
/-- str(t, x). -/
def str (t : ℕ) (x : ℕ → F) : Bytes :=
  read (turbo (prefixOf "glaze-lasting/base" [p.psid]) t (((List.range 5).flatMap fun i => le 6 (x i).val) ++ zeros 2)) 0 32
def grow (number : ℕ) (strings : Bytes) : Bytes × End :=
  let x := Run.grow ⟨p.psid, p.own, p.partner, number⟩ O (p.draw key "run-root" 864) strings; (x.2, { p with chooser := some x.1 })
/-- The step of a turn at the end that sends in it, on the bytes y of the turn before. -/
def step (turn : ℕ) (y : Bytes) : Except error.Abort (Bytes × End) :=
  if turn = 0 then do
    let (z, a) ← due p.handed
    need (z.length = 1080 ∧ a.length = 216) .State
    let b t := (bitsOf (p.draw key "base-bit" 27) t).val
    let x : Picked := ⟨(List.range 216).map fun t => .ofNat 256 (b t), (List.range 216).flatMap fun t => p.str t fun i => z[5 * t + i]!⟩
    pure (packMod ((List.range 216).map fun t => (b t : F) - a[t]!), { p with handed := none, under := some x })
  else if turn = 1 then do
    let (K, D) ← due p.handed
    need (K.length = 1080 ∧ D.length = 270) .State
    let d := unpack 44 216 y
    need (∀ x ∈ d, x < Moulin.P) .Form
    let x t i := K[5 * t + i]! - (d[t]! : F) * D[5 * (t / 4) + i]!
    pure (grow O key { p with handed := none } 1 ((List.range 216).flatMap fun t => p.str t (x t) ++ p.str t fun i => x t i + D[5 * (t / 4) + i]!))
  else if turn = 2 ∨ turn = 5 then do
    let seed := p.draw key "run-seed" 32
    let h ← Run.hold ⟨p.psid, p.partner, p.own, 1 + turn / 4⟩ O y (← due p.under) seed
    pure (seed, { p with under := none, holder := some h })
  else if turn = 3 then do
    let (x, out) := (← due p.chooser).answer y 557
    let p := { p with chooser := none, receiving := some ⟨x.choices.take 341, x.strings.take (32 * 341)⟩ }
    pure (out, { p with under := some ⟨x.choices.drop 341, x.strings.drop (32 * 341)⟩ })
  else if turn = 4 then do
    let s ← (← due p.holder).test y 557
    pure (grow O key { p with holder := none, sending := some (s.take (64 * 341)) } 2 (s.drop (64 * 341)))
  else if turn = 6 then do
    let (x, out) := (← due p.chooser).answer y 341
    pure (out, { p with chooser := none, receiving := some x })
  else do pure ([], { p with holder := none, sending := some (← (← due p.holder).test y 341) })
/-- A turn comes once and in order, on bytes of its length. A refusal ends the pair: it holds no value and takes no further turn. -/
def turn (turn : ℕ) (y : Bytes) : Except error.Abort Bytes × End :=
  let grower := Grows p.own p.partner
  match (do
    need (p.next = some turn ∧ turn < 8) .State
    need (y.length = if turn = 0 then 0 else turnBytes (turn - 1) (¬ grower)) .Form
    let p := { p with next := some (turn + 1) }
    if grower ↔ turn % 2 = 1 then p.step O key turn y else pure ([], p) : Except error.Abort _) with
  | .ok (out, p) => (.ok out, p)
  | .error e => (.error e, ⟨p.psid, p.own, p.partner, none, none, none, none, none, none, none⟩)
end End

end Refine.GlazeLasting.Setup
