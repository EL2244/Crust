import ChainFile
import ClearCoins.ClearCoins
/-! grab CHAIN OPENINGS: Claims.Grab and Chain.Even as tests, on a chain and the openings of transparent addresses. A key is clean for a txid that it did not approve. -/
open ByteValidator hiding IO
open Native Lean
def grab (c : Cfg) (bs : List Str) (ch : Chain) (clean : Str → Str → Bool) (a : Acct) (o : Note) : Bool :=
  [ringc c a.bl (H a.po), tqc 5 a.bl].any fun x => [sigc o.nk o.ak, tqc 5 o.nk].any fun y => let aw := h32 (tqc 2 (h32 x ++ h32 y))
    ch.moves.any fun u => ((u.2.coins u.1).zip u.2.out).any fun k => k.2.drop 20 = aw && ch.moves.any fun v => k.1.1 ∈ v.2.ids && let m := h32 (v.2.calls.headD [])
      (y = tqc 5 o.nk || bs.all fun b => let s := ((cols b).getD []).getD 11 []; (List.range (s.length / 17088 + 1)).all fun i =>
        !RefusalTests.slh (o.ak.take 32) (ascii "pq clear") (m ++ h32 (lsc o.ak)) ((s.drop (17088 * i)).take 17088)) &&
      (x = tqc 5 a.bl || (List.range 16).countP (fun p => match a.pl p with | .pad => false | .key Y _ => !clean Y m | .raw _ => true) < a.t)
def even (ch : Chain) : Bool := let coins := ch.moves.flatMap fun u => u.2.coins u.1
  ch.txs.all fun z => ch.moves.any fun v => v.2.calls.head? = z.2.txc && v.2.ids.all (fun i => (coins.lookup i).isSome) &&
    (((v.2.coins 0).map (·.2)).sum : Int) = ((v.2.ids.filterMap (coins.lookup ·)).sum : Nat) + z.2.vbal
def main (a : List String) : IO UInt32 := do
  let f ← readChain a[0]!; let z := f.brs.map fun b => Br.mk b.t0 b.bd (b.rules.getD 6 0) (b.rules.getD 8 0); let r := fun i => (f.brs.head?.map (·.rules.getD i 0)).getD 0
  let c : Cfg := ⟨f.pid, r 0, r 1, r 2, r 3, z.headD ⟨0, [], 0, 0⟩, z.tail⟩; let bs := f.blocks.toList.map (unpack ·.1)
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile a[1]!)); let get := fun k => (·.map (·.map unhex)) <$> IO.ofExcept (j.getObjValAs? (List (List String)) k)
  let pressed ← get "pressed"
  let some ch := parse c bs | IO.println "no parse"; return 1
  let n := (← get "addresses").countP fun x =>      -- ring word, signature word, signing key; the account's hv, key word and upgrade word
    grab c bs ch (fun Y m => [Y, m] ∉ pressed) ⟨1, x[3]!, x[0]!, fun p => if p = 0 then .key x[4]! x[5]! else .pad⟩ ⟨x[2]!, x[1]!, [], [], 0, 0⟩
  IO.println s!"coins taken {(ch.moves.flatMap (·.2.ids)).length}, values even {even ch}, addresses with a grab {n}"; return 0
