import Graupel.Keygen.Program.Statement.OnEngine
import Graupel.Keygen.Whole.Statement.Engine
/-! # Graupel's key generation: what a run that passes gives (Lemma 1 of proofs/graupel-keygen.md)

The engine's functionality tests the adversary's account of a session, and then draws the secrets of the first honest party
again, given all that was opened. On this program the new draw is the ideal engine of Whole.Statement.Engine. The keys have their
stated laws with no condition from the bits, the other secrets are their products in the two rings modulo the engine's prime,
each bit is true, and the bare masks, the coins and the 17 keys are uniform and independent of the rest.

The written lemma also lists four rules on layouts and five items on masks, which serve its proof of this law. The engine's
theorem in Lean asks for Fits alone, and the law is proved directly. No claim says how often an honest run passes.
The program's own tests stop it with a chance near 2 ^ -17.4 (computed), nearly all from fewer than two candidates in range. -/
noncomputable section
namespace Graupel.Keygen
open Classical Finset Common
open Moulin (Fp coords)
open Checks (count)

/-! ## The numbers of the values in the long row -/
namespace Whole
def Place.no : Place → ℕ
  | .sk a k => 15360 * a + k | .square a k => 61440 + 15360 * a + k | .ok k => 122880 + k | .lock j n => 138240 + 960 * j + n
  | .product j k => 143040 + 15360 * j + k | .s1 i => 219840 + i | .s2 i => 221120 + i | .auto k => 222656 + k
/-- The claims on rows come prime after prime, then those on t, and then those on shares. -/
def Target.no : Target → ℕ
  | .rows l c => ∑ i with i < l, count i + c | .key c => 182 + c | .shares l c => 188 + 10 * l + c
def Bare.no : Bare → ℕ
  | .mask i => i | .second r => 28672 + r | .third r => 29184 + r
  | .digit d => 29696 + ∑ t : Target with t.no < d.1.no, Nat.clog 3 t.p + d.2 | .gamma k => 34060 + k
def Cell.no : Cell → ℕ | .secret p => p.no | .bit b => 222784 + b | .bare x => 222786 + x.no
end Whole

namespace Program
open Whole
open Moulin.Engine (Setup Account Results prior share)
open MoulinUnaided.Engine (Consistent honestPart)
variable {G : Setup}
/-- The rows from a holder's outputs. Small row 4 k + r is row r of coin k. -/
def held (x : Out → Fp) : Held :=
  let key (y : Fin 3 → Out) := coords.symm fun l => x (y l)
  (fun c => x (.inl (.inr (.inl (.ofNat _ c.no)))),
    (key fun l => .inl (.inl l), fun c => key fun l => .inl (.inr (.inr (.ofNat _ c.no, l)))),
    fun k r a => x (.inr (finProdFinEquiv (k, r), .inr (.inl a))),
    fun k r => (key fun l => .inr (finProdFinEquiv (k, r), .inl l), fun a => key fun l => .inr (finProdFinEquiv (k, r), .inr (.inr (a, l)))))
/-- The rows that the account names for a party, or for the coordinator. The least party takes the constants. -/
def named (a : Account G) (out : Results) (o : Option (Moulin.Engine.Party G)) : Held :=
  held (unlisted (out.held.map fun f => f.on (a.σ o) + if ∃ j ∈ o, ∀ i ∈ a.t.old, j ≤ i then f.2 else 0))

/-- On each consistent account for the layouts lay, the honest parties hold their named rows, and the first of them holds all
rows of a fresh draw less all other named rows. -/
def GivesOn (lay : ∀ {G : Setup}, Moulin.Engine.Task G → Moulin.Engine.Layout G) : Prop :=
  ∀ (G : Setup) coins (a : Account G) u out, Consistent lay coins a u out →
  ((given prior (a.Agrees u)).map fun u' j => held (unlisted ((honestPart (a.entry u' out)).shares j))) =
    Drawn.law.map fun d j => if j ∈ a.t.old \ G.C then
      if j = a.h then d.whole - named a out none - ∑ i ∈ a.t.old.erase j, named a out (some i) else named a out (some j) else 0
/-- **Lemma 1.** -/
def Gives : Prop := GivesOn layout
end Program
end Graupel.Keygen
