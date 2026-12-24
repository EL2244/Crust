import Oracle
import Lean.Data.Json
import Std.Data.HashMap
/-! Chain files of the prototype: a line of JSON with the genesis record, then blocks with their recorded verdicts
(length 4, block, length 1, reason; an empty reason means taken). Blocks may extend any block taken before. -/
namespace Native
open ByteValidator hiding IO
structure Branch where
  (t0 : Nat) (stage : String) (Ks rules : List Nat) (bd : Str)
structure ChainFile where
  (pid : Str) (start : Nat) (brs : List Branch) (blocks : Array (ByteArray × String))
def ruleNames : List String := "E LAG LA MD RIPE PRC RS ROOM SUB BCAP GROUPS NSEAL SLOW XN TCAP NIT SCAP HCAP RCAP BURN ROUTES UG UA UB US DS UL UT UE DE DT UN UK DN USIG UID NC NZ".splitOn " "
partial def blocksFrom (b : ByteArray) (o : Nat) (a : Array (ByteArray × String)) : Array (ByteArray × String) :=
  if b.size < o + 4 then a else let n := natAt b o 4; let k := natAt b (o + 4 + n) 1
    blocksFrom b (o + 5 + n + k) (a.push (b.extract (o + 4) (o + 4 + n), String.fromUTF8! (b.extract (o + 5 + n) (o + 5 + n + k))))
def readChain (p : String) : IO ChainFile := do
  let b ← IO.FS.readBinFile p; let e := (b.findIdx? (· == 10)).getD 0
  IO.ofExcept do
    let j ← Lean.Json.parse (String.fromUTF8! (b.extract 0 e))
    let brs ← (← (← j.getObjVal? "BR").getArr?).toList.mapM fun x => do
      let r ← x.getObjVal? "rules"
      return Branch.mk (← x.getObjValAs? Nat "t0") (← x.getObjValAs? String "stage") (← x.getObjValAs? (List Nat) "K")
        (← ruleNames.mapM (r.getObjValAs? Nat ·)) (unhex (← x.getObjValAs? String "bd"))
    return ⟨unhex (← j.getObjValAs? String "pid"), ← j.getObjValAs? Nat "T0", brs, blocksFrom b (e + 1) #[]⟩
/-- The verdict of step on every block, beside the recorded one. A block is extended only if both take it. A block recorded as having
the wrong parent is tried on the last state taken; other blocks with an unknown parent are skipped.
Recorded reasons in blind are those that this run cannot see; such blocks are counted apart. -/
def replay {σ : Type} (f : ChainFile) (init : σ) (step : σ → Str → Except String σ) (hash : σ → Str) (blind : String → Bool) : IO UInt32 := do
  let quiet := (← IO.getEnv "QUIET").isSome
  let mut st : Std.HashMap ByteArray σ := (∅ : Std.HashMap ByteArray σ).insert (pack (hash init)) init
  let mut kids : Std.HashMap ByteArray Nat := f.blocks.foldl (fun m b => m.alter (b.1.extract 4 36) fun n => some (n.getD 0 + 1)) ∅
  let mut (same, differ, skipped, taken, apart) := (0, 0, 0, 0, 0); let mut tip := pack (hash init); let t0 ← IO.monoMsNow
  for ((b, v), i) in f.blocks.zipIdx do
    let p := b.extract 4 36
    let orphan := !st.contains p && (v == "parent" || b.size < 36)
    let some s := if orphan then st[tip]? <|> st.values.head? else st[p]? | skipped := skipped + 1
    let n := kids.getD p 1 - 1; kids := kids.insert p n
    if n = 0 then st := st.erase p
    let (r, t) ← timed fun _ => step s (unpack b)
    let w := match r with | .ok _ => "" | .error e => e
    let ok := w.isEmpty == v.isEmpty
    if ok then same := same + 1 else if w.isEmpty && blind v then apart := apart + 1 else differ := differ + 1
    if let .ok s := r then if v.isEmpty then taken := taken + 1; tip := pack (hash s); st := st.insert tip s
    if !quiet || !ok then IO.println s!"{i} {b.size} B {if w.isEmpty then "take" else w} recorded={if v.isEmpty then "take" else v} {t} ms{if ok then "" else " DIFFER"}"
  IO.println s!"same {same} differ {differ} unseen {apart} skipped {skipped} taken {taken} ms {(← IO.monoMsNow) - t0}"
  return if differ = 0 then 0 else 1
/-- The six files of the branch named bd, in the folder of that name under d. -/
def branchFiles (d : String) (bd : Str) : IO (List ByteArray) := ["m", "tabs", "full0", "pair0", "full1", "pair1"].mapM fun n => do
  let p := s!"{d}/{hex bd}/{n}"; if ← System.FilePath.pathExists p then IO.FS.readBinFile p else pure .empty
/-- The prototype's reasons that rest on proofs. -/
def proofReason (v : String) : Bool := v == "vseal" || v == "vderive"
end Native
