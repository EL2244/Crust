import Oracle
import Lean.Data.Json
import NodeStrings.Code.Node
/-! node DIR [lax]: theNode on the moves in DIR/moves, beside the recorded verdicts. lax runs a copy without the tests of proofs and of circuit files. -/
open ByteValidator hiding IO
open Native NodeStrings Lean
namespace Lax
variable (c : Cfg) (nf : Nets Lib) (g : Log)
def stepC (v : CS) (b : Str) : Option CS := do
  test (fits c nf v.s.len b)
  let r ← v.s.step c nf.net g b
  test (r.2.br ≤ nf.ks.length)
  return ⟨r.1, ← (more c nf.net (nf.kit r.2.br).rules g v.s r.1 v.m b r.2).toOption, v.n⟩
def step (z : CS × List Str) (b : Str) : Option (CS × List Str) :=
  (stepC c nf g z.1 b).map fun u => (u, (Chain.add c ⟨z.1.s.len, [], [], [], []⟩ b).elim [] (evs c nf z.1 u) ++ z.2)
def go (δ k : Nat) (l : List Str) : List Str → Option (List Str)
  | len :: top :: S => do
    test (k ≤ val len ∧ val top + k ≤ val len + δ)
    let n := val len - k; let L := upto n S
    let z ← ((l.zipIdx n).map fun (b, t) => if t + 1 = c.stop then b.take 132 ++ zero 32 ++ b.drop 132 else b).foldlM (step c nf g) (← view c g n (L.filter (keep c n)) (held L), L)
    return save c δ (max (val top) (n + l.length)) (n + l.length) z.2
  | _ => none
/-- Raws.check, with the digest of the circuit files read as 0 and no test of matrix or types. -/
def loads (f : List ByteArray) : Bool := let f := Raws.of f; let z := c.b0 :: c.brs
  (dig g 1 (role "c.pid") (pidS c.E c.lag c.life c.delay) 31).any (·.1 = c.pid) && f.bs.length = c.brs.length && f.sane c && f.roomy c &&
  (f.b0 :: f.bs).zipIdx.all fun (b, i) => let y := z.getD i c.b0
    b.k.bd = y.bd && [0, 1, 2, 3, 6, 8, 5].map (b.rules.getD · 0) = [c.E, c.lag, c.life, c.delay, y.rs, y.sub, y.price] && b.Ks.getLast? = some y.K &&
    (dig g 1 (role "br") (zf 32 c.pid ++ (zero 32 :: z.map (·.bd)).getD i [] ++ le 4 y.t0 ++ le 1 1 ++ le 1 b.k.ns ++ b.Ks.flatMap (le 2) ++ b.rules.flatMap (le 8) ++
      zero 64 ++ extS c (i = 0))).any (·.1 = y.bd)
def node : Node := fun δ c fl g s o => match o.1 with
  | .go k l => go c (Raws.of fl).load g δ k l s
  | .load b f p => let t := val (s.headD []); let u := c.brs.partition (·.t0 < t + c.notice)
    if ((∀ z ∈ b, t + c.notice ≤ z.t0) ∧ (p = c.stop ∨ t + max 1 c.notice ≤ min p c.stop)) ∧ loads {c with brs := u.1 ++ b, stop := p} g (fl.take (fl.length - 6 * u.2.length) ++ f) then some s else none
  | .boot c f => if loads c g f then (boot c g).map (save c δ 0 0 ·.2) else none
end Lax
/-- Coins from a seed, four to a call of BLAKE2b; those that the load tests read are computed once. -/
def tabled (seed : Str) : IO Coin := do
  let s := pack seed; let h := fun (i : Nat) => blake2b 0 0 (s ++ pack (le 8 i))
  let run := fun (o n : Nat) => ((List.range 64).map fun k => Task.spawn fun _ => (n / 256).fold (fun i _ (a : ByteArray) => a ++ h (o / 4 + k * (n / 256) + i)) .empty).foldl (· ++ ·.get) ByteArray.empty
  let low := run 0 (6 * 2 ^ 20); let high := run (2 ^ 24) (2 ^ 20)
  let w := fun (b : ByteArray) (o : Nat) => (8).fold (fun i _ (x : UInt64) => x ||| (b.get! (o + i)).toUInt64 <<< (8 * i).toUInt64) 0
  return fun i => let (b, o) := if i.1 < 6 * 2 ^ 20 then (low, 16 * i.1) else if 2 ^ 24 ≤ i.1 ∧ i.1 < 2 ^ 24 + 2 ^ 20 then (high, 16 * (i.1 - 2 ^ 24)) else (h (i.1 / 4), 16 * (i.1 % 4))
    ⟨w b o, w b (o + 8)⟩
def nat (j : Json) (k : String) : IO Nat := IO.ofExcept (j.getObjValAs? Nat k)
def branches (d : String) (j : Json) : IO (List Br × List ByteArray) := do
  let l ← (← IO.ofExcept j.getArr?).toList.mapM fun x => do
    let bd ← IO.ofExcept (x.getObjValAs? String "bd")
    let f ← ["m", "tabs", "full0", "pair0", "full1", "pair1"].mapM fun n => do
      let p := s!"{d}/{bd}/{n}"; if ← System.FilePath.pathExists p then IO.FS.readBinFile p else pure .empty
    return (Br.mk (← nat x "t0") (unhex bd) (← nat x "rs") (← nat x "sub") (← nat x "K") (← nat x "price"), f)
  return (l.map (·.1), l.flatMap (·.2))
def actOf (d : String) (j : Json) : IO Act := do
  if let .ok x := j.getObjVal? "boot" then
    let (b, f) ← branches d (← IO.ofExcept (x.getObjVal? "brs")); let t ← IO.ofExcept (x.getObjValAs? (Array Nat) "timing")
    return .boot ⟨unhex (← IO.ofExcept (x.getObjValAs? String "pid")), t[0]!, t[1]!, t[2]!, t[3]!, ← nat x "stop", ← nat x "cap", ← nat x "dear", ← nat x "flow",
      ← nat x "notice", b.headD default, b.tail⟩ f
  if let .ok x := j.getObjVal? "load" then let (b, f) ← branches d x; return .load b f (← nat j "stop")
  return .go (← nat j "go") ((← IO.ofExcept (j.getObjValAs? (List String) "blocks")).map unhex)
def main (a : List String) : IO UInt32 := do
  let d := a.headD ""; let lax : Bool := a.tail == ["lax"]; let node := if lax then Lax.node else theNode; let g ← getOracle; let loud := (← IO.getEnv "LOUD").isSome
  let mut y : Ghost := ⟨default, [], [], 0⟩; let mut s : List Str := []; let mut nf := (Raws.of []).load; let mut (same, differ, taken, most) := (0, 0, 0, 0)
  for (line, i) in (← IO.FS.lines s!"{d}/moves").zipIdx do
    let j ← IO.ofExcept (Json.parse line); let o ← actOf d j; let want ← IO.ofExcept (j.getObjValAs? Bool "want"); let seed ← freshSeed
    let r ← match o with | .go .. => pure (coins seed) | _ => if lax then pure (coins seed) else tabled seed
    let (u, ms) ← timed fun _ => match o, lax with
      | .go k l, false => go theM y.c nf g 6 k l s      -- theNode's own clause, with the files parsed once
      | _, _ => node 6 y.c y.fl g s (o, r)
    if loud then IO.println s!"move {i} {j.getObjValD "kind"}: {if u.isSome then "taken" else "refused"}, {ms} ms"; (← IO.getStdout).flush
    if u.isSome = want then same := same + 1 else
      differ := differ + 1; IO.println s!"move {i} {j.getObjValD "kind"} DIFFERS: the node says {u.isSome}, recorded {j.getObjValD "why"}"; break
    if let some u := u then
      s := u; y := {y.next o with bs := (y.next o).bs.map fun _ => []}
      if let .go .. := o then pure () else if !lax then nf := (Raws.of y.fl).load
      taken := taken + 1; most := max most (u.map List.length).sum
  IO.println s!"same {same} differ {differ} taken {taken} largest state {most} B"; return if differ = 0 then 0 else 1
