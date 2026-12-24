import Refine.Freshet.Witness.Run.Final
import Refine.Freshet.Statement.RunData
/-! # Values that the run passes through, and the tests that the kernel runs -/
noncomputable section
namespace Refine.Freshet.Run
open Common Rust Spec Case
open Fips204.Twin hiding cut first pack tab
open Fips204.Witness (verifies)
open Refine.RangeKeys.Spec (cut)

/-- The m bytes from place a on, among the n bytes that N shows. -/
def cutN (k n N a m : ℕ) : Bytes := now (piece (turned k n N) a m) (le m)
theorem cut_be (k : ℕ) {n a m : ℕ} (N : ℕ) (h : n ≤ 2 ^ k ∧ a + m ≤ n := by exact ⟨by decide, by omega⟩) : cut (be n N) a m = cutN k n N a m := by
  rw [cutN, now_eq, ← turned_eq h.1, cut_le _ (by rw [be_length]; exact h.2)]
def tab : Bytes := be 64 0xafcac9050035291c9a17c579df93a4bb27f696231bc5bda91dcc8c988fd046219caa0b0f83e4ff29aaaa7371c962f102b5d7277d0e2808bf192cda308a94fc3e
def dg : Bytes := be 64 0xe3909bd3678391b7a875ae20f8c9343cbcc57c71fb2f76f7de065d324f33cea300fed67a8ca7869b5ca7152fb204aad0b8dc20e8c6a88a6ceae5ba469a0bf8a5
def mu : Bytes := be 64 0x7cb14693286558df1c302eaa0baf50d906168844900bf24dd81df461696c0554f75379e3ad8fb602618a7f6958c45516f51b53d5f0896e80fa1f36873b4b3b4b
def listHash : Bytes := be 64 0x499205ce2d62d4787ab108b3fee92a4f4b1401197b59754d10ac1ebdf2b0f05cdb140226ffe288774bdb94ad2d19d25824d3c251939df2bc34353c9cdc70042d
def saltOf : Bytes := be 48 0xe4f0b7666552ea96ee002416acd5c10bb8aebfe7480fd0b84da05f6822030c59cdb64bce3bd5f68ae2a0b0916d723a80
def ct : Bytes := be 48 0xc732215d5d5fa7e31ff6aa70dee81bd6f857d7a702c21bcbce781c7296f4a9d0f694886709a1962b32a5522f394943ae
def frame : Bytes := .replicate 61 102
def ofTable : ℕ → ℕ → Bytes := cutN 13 5538 Hex.table
def signs (i : ℕ) (body σ : Bytes) : Bool :=
  verifies Fips204.ml65 (cutN 13 7808 Hex.keys (1952 * i) 1952) (frame ++ be 4 (i + 1 + 2 ^ 32 - 1) ++ body) σ [] true

def digests : Bool := now (gLong "freshet/table" (4 + 256 * turned 13 5538 Hex.table) 5539) (le 64) == tab &&
  now (gLong "freshet/members" (4 + 256 * turned 13 7808 Hex.keys + 256 ^ 7809 * num frame) 7870) (le 64) == listHash &&
  gB "freshet/digest" (tab ++ message) 64 == dg &&
  hash (ofTable 2035 1952) 64 fun tr => hash (tr ++ Nilas.formatted [] (saltOf ++ message)) 64 fun m => m == mu &&
    hash (mu ++ ofTable 4770 768) 48 (· == ct)
def opens : Bool := tallyT dg 0 32 (Hex.first.map (turned 8 140)) fun p =>
  head == tab ++ p.flatMap encT && gB "freshet/salt" (dg ++ p.flatMap encT) 48 == saltOf
def notarizes (i : ℕ) : Bool := firstT dg (turned 14 9969 Hex.holdings[i]!) (i + 1) (be 140 Hex.first[i]!)
def finalizes (i : ℕ) : Bool :=
  now zetasN fun Z => secondT Z dg ct (turned 14 9969 Hex.holdings[i]!) (i + 1) (turned 12 2340 Hex.second[i]!)
def assembles : Bool := now zetasN fun Z => finalT Z dg (ofTable 2035 1952) ct 6091 (piece (turned 13 5538 Hex.table) 4770 768)
  (Hex.second.map (turned 12 2340)) (cutN 12 3357 Hex.finalization 48 3309)
def signsVote (i : ℕ) : Bool :=
  signs i (statement tab ((be 140 Hex.first[i]!).take 32) message) (cutN 14 9927 Hex.signatures (3309 * i) 3309)
def vouchesFor (i : ℕ) : Bool :=
  signs i ([13] ++ listHash ++ tab ++ ofTable 64 3923) (cutN 13 6621 Hex.vouches (3 + 3309 * i) 3309)

end Refine.Freshet.Run
