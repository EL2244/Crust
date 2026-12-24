import LedgerRules.EffectingWord
import LedgerRules.WireForms
import LedgerRules.KeyLeaf
import LedgerRules.LaneKeysPress
import LedgerRules.DeviceAccounts
/-! Recomputes code/systems/recursive-design-specification/vectors/vectors.out, the file given as argument, from the ledger's Lean definitions. KMAC is not among them, so each ask is read from the file. -/
open LedgerRules LedgerRules.ChainCircuits

def hx (b : Bytes) : String := String.join (b.map fun x => let s := Nat.toDigits 16 x.toNat; String.ofList (if s.length = 1 then '0' :: s else s))
def unhx : List Char → Bytes
  | a :: b :: r => let d (c : Char) := if c.isDigit then c.toNat - 48 else c.toNat - 87; .ofNat (16 * d a + d b) :: unhx r
  | _ => []
def wd (b : Bytes) : W4 := .ofNat (Codec.ofLE b)

def main (args : List String) : IO UInt32 := do
  let ls := (← IO.FS.lines args[0]!).toList.map fun l => let p := l.splitOn " "; (p[0]!, p[1]!)
  let get (k : String) : Bytes := unhx ((ls.lookup k).getD "").toList
  let P : Par := {}; let o := opsB 1 (P.chid 1); let net : TransparentLane.Prim := { id := 1 }
  let mut out : List (String × Bytes) := [("chainid", (P.chid 1).bytes)]
  for s in ["seed0", "seed1"] do
    let seed := Codec.ofLE (get s); let core := TransparentLane.acctSeed net seed
    out := out ++ [(s ++ ".core", core.bytes), (s ++ ".se", (net.H 307 [.ofNat seed]).bytes),
      (s ++ ".transparent", [0, 1, 2].flatMap (TransparentLane.sec net seed 7))]
    for (a, k) in [("single0", 0), ("single7", 0), ("shared", 1)] do
      let n := s ++ "." ++ a; let x := get (n ++ ".ask"); let sk := sub o core k [wd (get (n ++ ".label"))]
      out := out ++ [(n ++ ".sk", sk.bytes), (n ++ ".tk", (leafK o id (fun _ => (wd (x.take 32), wd (x.drop 32))) 1 sk).2.bytes)]
  for (c, m) in [(1, 60), (3, 174)] do
    let P := { P with C := 4 }; let w (a n : Nat) : List W4 := (List.range n).map fun j => ⟨.ofNat a, .ofNat c, .ofNat j, 0⟩
    let h : Hd W4 := ⟨.ofNat (4 * c), w 1 c, 0, 1, 1048, 0, .z, w 2 m⟩; let g := h.put (w 3 c); let n := s!"cc{c}"
    out := out ++ [(n ++ ".field.sha256", net.sha (((hdC P).enc g).drop (19 + 32 * c))), (n ++ ".txid", (g.m o P).bytes), (n ++ ".txid.without", (h.m o P).bytes)]
      ++ (g.side o P).zipIdx.map fun (y, j) => (s!"{n}.pair{j}", y.1.bytes ++ y.2.bytes)
  let bad := out.filter fun (k, v) => ls.lookup k != some (hx v)
  IO.println s!"{out.length - bad.length} of {out.length} values agree"
  for (k, v) in bad do IO.println s!"differs: {k} {hx v}"
  return if bad.isEmpty then 0 else 1
