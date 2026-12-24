import ByteInstance.LedgerBytes
import ByteInstance.HostView
import LedgerRules.Relay
import LedgerRules.BranchTable
import LedgerRules.VirtualLockStep
variable [WalletNet.Prims]
namespace WalletNet
open LedgerRules LedgerRules.ChainCircuits
/-- a decimal number; the parts of a string between commas -/
def num? (s : String) : Option Nat := let l := s.toList; if l != [] && l.all Char.isDigit then some (l.foldl (fun n c => 10 * n + (c.toNat - 48)) 0) else none
def num (s : String) : Nat := (num? s).getD 0
def parts (s : String) : List String := (s.toList.splitOn ',').map String.ofList
/-- dials are read from strings key=value -/
def kv (as : List String) (k : String) : Option String :=
  as.findSome? fun a => if a.startsWith (k ++ "=") then some (a.drop (k.length + 1)).toString else none
def kn (as : List String) (k : String) (d : Nat := 0) : Nat := ((kv as k).bind num?).getD d
def dial0 (as : List String) (wrap : Ops W → Ops W := id) : Dial :=
  let off := parts ((kv as "off").getD "")
  let f : Ck → Bool := if off == [""] then fun _ => false else fun c => off.contains (ckName c)
  let P : Par :=
    { lgE := kn as "lgE" 4, L := kn as "L" 2, C := kn as "C" 3, dI := kn as "dI" 16, dH := kn as "dH" 32
      win := .ofNat (kn as "win"), maxN := kn as "maxN" 4095, off := f, pid := .ofNat (kn as "pid"), vt := if kn as "age" == 0 then .empty else virtLock (.ofNat (kn as "age")) (kn as "dv" 3), D := kn as "D" 2, lag := kn as "lag", own := kn as "own" 1 == 1, branch := .ofNat (kn as "branch" 1), room := min (kn as "room" 65536) (2 ^ kn as "dI" 16) }
  let ts := kn as "ts" == 1
  let o := wrap <| if ts then opsQuadK 1 (P.chid 1) (P.chid 1) p12C else opsB 1 (P.chid 1)
  ⟨P, if kn as "hd" == 0 then histGap o P (kn as "two" 1 == 1) (kn as "K" 32) else histQuad o P (kn as "two" 1 == 1) ts (kn as "hd") (kn as "m" P.C) (kn as "K" 32), o,
    { two := kn as "lanes" 1 == 2, ev := kn as "evmax" (2 ^ 21) },
    if kv as "lane" != some "bytes" then none else some FixedLane.start, if kv as "pay" == some "st" then some ⟨[(P.branch, (parts ((kv as "vers").getD "2")).map (fun s => (vsN (num s), true)))], psN 8 2, kn as "acap" 8⟩ else none, none, kn as "ord" == 2, kn as "he" == 1, if kn as "cc" == 1 then [P.branch] else [], kn as "sp" * kn as "r"⟩
/-- up=H: from height H on the keys 2.k=v replace those given -/
def rowKeys (as : List String) : List String := (as.filterMap fun a => if a.startsWith "2." then some (a.drop 2).toString else none) ++ as
def dial (as : List String) (wrap : Ops W → Ops W := id) : Dial := let d := dial0 as wrap
  if kn as "up" == 0 then d else
    let e := dial0 (rowKeys as) wrap; { d with ccs := d.ccs ++ e.ccs, st := d.st.map fun T => { T with rows := T.rows ++ e.st.toList.flatMap (·.rows) }, up := some (kn as "up", (d.P, d.H), e.P, e.H) }
end WalletNet
