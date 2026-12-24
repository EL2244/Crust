import Advice.CircuitText
import Advice.HistoryUnits
/-! The parts of the circuits of S and V for a configuration, with their repeated units. Nothing here is trusted. -/
namespace Advice.WalletParts
open CompiledCircuits LedgerRules.ChainCircuits Advice.CircuitText

/-- a circuit as the compiler reads it -/
structure Circuit where
  (id words lgLanes units : Nat)
  place : Nat → Nat × Nat
  parts : List Source

def Circuit.write (x : Circuit) (file : String) : IO Unit := writeText file x.id x.words x.lgLanes x.units x.place x.parts
def Circuit.advice (x : Circuit) (b : ByteArray) : List (Prog × Lay) := readAdvice b (x.parts.map (·.p))

def checkNames (R : Rel Ck) : List String := R.names.map fun n => ((toString (repr n)).splitOn "Ck.").getLast!.replace " " ""
/-- six variables for each index: a word, a number, a bit -/
def limbs (v : Vec Nat Nat Nat) : Nat := 6 * max v.ws.length (max v.ns.length v.bs.length)

/-! S. Its units are the trees and then the layers of the signatures, eight at a time; layers of one height go together. -/
/-- the unit of variable i of copy s, for k trees of tw words and layers of height h with lw h words and rw words of steps -/
def signatureUnit (r s k tw rw : Nat) (hs : List Nat) (lw : Nat → Nat) (i : Nat) : Option (Nat × Nat) :=
  let starts := hs.scanl (fun o h => o + lw h) (16 + k * tw); let steps := starts.getLast!; let layer := fun l => r * k + s * hs.length + l
  if i < 16 then none else if i < 16 + k * tw then some (s * k + (i - 16) / tw, (i - 16) % tw)
  else if i < steps then let l := (starts.countP (· ≤ i)) - 1; some (layer l, i - starts[l]!)
  else some (layer ((i - steps) / rw), 2 ^ 20 + (i - steps) % rw)
/-- lane and position of each unit -/
def signaturePlace (r k : Nat) (hs : List Nat) (lanes u : Nat) : Nat × Nat :=
  if u < r * k then (u % lanes, u / lanes) else
  let all := ((List.replicate r hs).flatten.zipIdx).mergeSort fun a b => a.1 ≤ b.1
  let full := all.filter fun x => (all.filter (·.1 = x.1)).idxOf x < all.countP (·.1 = x.1) / lanes * lanes
  let j := (full ++ all.filter (· ∉ full)).findIdx (·.2 = u - r * k)
  (j % lanes, r * k + j / lanes)

/-- the relation R on witnesses of the shape of Au, with r copies of the signature verifier G -/
def signed (c : Cfg) (R : Rel Ck) (Au : Auth) (G : Stm) (names : List String) (k tw rw : Nat) (hs : List Nat) (lw : Nat → Nat) : Circuit :=
  let g := (toProg G []).1
  let main : Source := { p := (toProg (R.stm c.cv) []).1, names := checkNames R, dense := limbs (Tr.sin.flat (Tr.sin.vars (.blank c.P Au))) }
  let copy := fun s : Nat => ({ p := g, names, dense := some (16 + k * tw + (hs.map (lw · + rw)).sum), unit := signatureUnit c.r s k tw rw hs lw } : Source)
  ⟨10, 28, 3, c.r * (k + hs.length), signaturePlace c.r k hs 8, main :: (List.range c.r).map copy⟩
def circuitS (c : Cfg) : Circuit := let S := c.Su
  signed c (c.R .s) c.Au c.G ((ChainSigSet.named S).map (·.1)) S.k (2 * S.a + 2) (7 * S.d) S.hs.reverse (129 + 2 * ·)

/-! V. Its units are the positions of the group. -/
def positionUnits (c : Cfg) : Std.HashMap Nat (Nat × Nat) :=
  let v := Tr.vin.vars (.blank c.P c.cut.out)
  let cols := fun (x : Vec Nat Nat Nat) => x.ws.flatMap (fun i => List.range' (6 * i) 4) ++ x.ns.map (6 * · + 4) ++ x.bs.map (6 * · + 5)
  .ofList (((v.2.pos.zip (v.1.g.zip (v.2.hist.drop c.m))).zipIdx).flatMap fun ((p, g, r), u) =>
    (cols (Tr.pos.flat p) ++ cols ⟨[g.2.1, g.2.2], [], [g.1]⟩ ++ cols (Tr.row.flat r)).zipIdx.map fun (i, k) => (i, u, k))
def mainV (c : Cfg) (R : Rel Ck := c.cut.R) : Source := let u := positionUnits c
  { p := (toProg (R.stm c.cv) []).1, names := checkNames R, dense := limbs (Tr.vin.flat (Tr.vin.vars (.blank c.P c.cut.out))), unit := (u[·]?) }
/-- the history proof's verifier; the steps of its transcript come first, so that its messages lie in them -/
def childPart (c : Cfg) (first : Nat) : Source × Nat :=
  let s := HiddenChild.run c.child true; let p := (toProg c.H (s.cv ++ s.ext.toList)).1; let (u, n) := HistoryUnits.ofVariables c.child first
  ({ p, names := s.z.toList.map (·.1.replace " " "-"), words := true, unit := (u[·]?), seeds := HistoryUnits.seeds p u n }, n + 8)
def circuitV (c : Cfg) : Circuit := let (h, n) := childPart c 4; ⟨8, 34, 2, n, fun u => (u % 4, u / 4), [mainV c, h]⟩
/-- V with its ports left free -/
def circuitV0 (c : Cfg) (words : Nat) : Circuit := ⟨8, words, 2, 4, fun u => (u % 4, u / 4), [mainV c]⟩
end Advice.WalletParts
