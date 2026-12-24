import LedgerRules.RelayFetch
import ByteInstance.LanePrimitives
import LedgerRules.RowGate
import LedgerRules.RelayGate
import LedgerRules.GameRun
import Std.Data.HashSet
/-! A core with its wire forms. -/
variable [WalletNet.Prims]
namespace WalletNet
open LedgerRules
/-- what the lane is given for one block: state, test of presses, coins open at this height, bytes, header word -/
structure LaneQ where (s : List Nat × Int) (sg : Nat → W → Bool) (lb : ByteArray) (w : W) (k : FixedLane.S)
/-- A core with transport codecs and the few forms that a pruned node needs. -/
structure Net where
  c : Core W
  [cNote : Cod c.Note] [cPK : Cod c.PK]
  /-- consensus bytes; the evidence slot holds the digest of a blob that travels beside the block -/
  printB : List (c.Pack × W) → (ms : List ChainCircuits.Mint := []) → ByteArray
  /-- lane=bytes: the empty state; a block's mints ride in the chain as one last pack of empty bodies -/
  builtLane : Option FixedLane.S
  heads : c.Blk → List (ChainCircuits.LHead W)
  checkB : (List W → W → Bool) → Option LaneQ → c.St → ByteArray → (hd : Option (W × W) := none) → (lb : ByteArray := .empty) → Except String (c.St × c.Blk)
  cur : c.Plan → Nat → Bool := fun _ _ => true      -- the plan's branch is the one in force at this height
  hi : Nat → Bool := fun _ => false
  lives : c.Plan → Nat → Bool        -- the approval can still be proved by a past prover
  laneW : ByteArray → W
  may : c.Plan → Nat → Option Nat → Bool
  stOf : List c.Blk → c.St
  ancV : c.Pack → List W
  shuffle : c.Plan → List Nat
  wired : Req c.Note W → List Nat → Req c.Note W × List Nat
  /-- wallet policy: notes born at these lengths fit the history capacity near length l; then the model's policy -/
  fitsH : List Nat → Nat → Bool
  ancAt : Nat → Nat
  retry : Nat → Option (Nat × Bool) → Bool → Option Nat      -- none: resend
  /-- leaves (item, circuit input) from proved facts -/
  leaves : Tab c → ByteArray → List (List (W × List ByteArray)) := fun _ _ => []
  keyAt : List (c.PK × W) → Nat → Option c.PK := fun ks j => ks[j]?.map (·.1)
  scanS : Option (c.PK × W → c.Tx → List (Nat × c.Note)) := none
  hit : c.PK → c.Blk → c.Note → Bool
  scanB : (Nat → Option c.PK) → (c.Tx → List (Nat × c.Note)) → c.Blk → List (Nat × c.Note)
  ancOf : c.Pack → W
  share : (Acct → c.PK) → List c.Blk → c.Plan → Nat → Nat → Option (c.Pack × Steps c)      -- own part of a joint bundle
  setLane : W → c.Plan → c.Plan
  reads : c.Plan → List W × W × Nat × Nat      -- seals spent, txid, coin, till
  reader : List Nat                            -- the dials that scan depends on
attribute [instance] Net.cNote Net.cPK
/-- a pack on the wire -/
structure WPack where (body ev : ByteArray) (sec : List (W × ByteArray) := []) (anc : List W := []) (tk : ByteArray := .empty)      -- anchors by value; tickets
cod WPack
instance : Cod WPack := ⟨putWPack, do pure ⟨← getB, ← getB, ← getLe 65535, ← getLe 65535, ← getB⟩⟩      -- at most 65535 sections and 65535 anchors
structure Hdr where (parent : W) (height : Nat) (miner : String) (nonce wtx anc laneH : W)   -- nonce.a = time
  deriving Inhabited
cod Hdr
instance : Cod Hdr := ⟨putHdr, fun b i => (getHdr b i).filter fun x => x.1.miner.utf8ByteSize ≤ 32 && x.1.height < 2 ^ 32⟩      -- 198 bytes at most
def Hdr.id (h : Hdr) : W := b3 (enc h)
def initId : W := hh "genesis" []
/-- coin k has a fixed value -/
def coinVal (k : Nat) : Nat := 100000 + 1000 * (k % 7)
variable (n : Net)
def spv (s : n.c.St) (x : Hdr × ByteArray) : Option (n.c.St × n.c.Blk) := do
  let (b, lb) ← if n.builtLane.isSome then (dec x.2).filter fun (y : ByteArray × ByteArray) => n.laneW y.2 == x.1.laneH else pure (x.2, .empty)
  (n.checkB (fun _ _ => true) none s b (x.1.anc, x.1.wtx) lb).toOption
def ccI (g : W) : W := hh "cc" [g]      -- the ideal word
def locator (ids : Array W) : List (Nat × W) :=
  (((List.range 12).map fun i => 2 ^ i - 1).filter (· < ids.size)).map fun d => (ids.size - d, ids[ids.size - d - 1]!)
abbrev LaneIn := List (W × List ByteArray) × ByteArray
/-- circuit inputs, one list a lane; the signature goes with the last lane -/
def lanesOf (tb : Tab n.c) (sg : ByteArray) (hi := false) : List LaneIn :=
  let (rows, sig) : ByteArray × ByteArray := (dec sg).getD default
  let ls := (n.leaves tb rows).map (·.map fun y => (y.1, y.2.modifyHead fun v => cond hi (v.push 2) v))      -- a last byte marks the second branch
  ls.zipIdx.map fun (l, i) => (l, if i + 1 == ls.length then sig else .empty)
end WalletNet
