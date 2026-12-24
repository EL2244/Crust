import ChainFile
import Witness
import NextBlock.Code.HostParts
/-! builder pay CHAIN FILES WISH OUT: theH builds the next block for a wish (or an empty block, for -), and V judges it.
builder limits CHAIN [FILES]: what lim reports for each branch; without FILES, only its part on the rules. -/
open ByteValidator hiding IO
open Native Lean
def cfgOf (f : ChainFile) : Cfg := let z := f.brs.map fun b => Br.mk b.t0 b.bd (b.rules.getD 6 0) (b.rules.getD 8 0); let r := fun i => (f.brs.head?.map (·.rules.getD i 0)).getD 0
  ⟨f.pid, r 0, r 1, r 2, r 3, z.headD ⟨0, [], 0, 0⟩, z.tail⟩
instance : Inhabited (Wd 32) := ⟨wdOf 32 []⟩
def show' (e : Option Lim) : String := e.elim "refused" fun e => s!"price {e.price}, K {e.K}, actions {e.n}, bytes {e.bytes}"
def wishOf (j : Json) : Except String (Wish × List (Str × Str)) := do
  let hx := fun (j : Json) => unhex <$> j.getStr?; let f := fun k => j.getObjVal? k; let l := fun k => do return (← (← f k).getArr?).toList
  let n := fun (j : Json) (i : Nat) => j.getArrVal? i >>= (·.getNat?); let s := fun (j : Json) (i : Nat) => j.getArrVal? i >>= hx
  let pl ← (← l "places").mapM fun x => do return Place.key (← s x 0) (← s x 1)
  let a : Acct := ⟨← j.getObjValAs? Nat "t", ← f "hv" >>= hx, zero 32, (pl.getD · .pad)⟩
  let ins ← (← l "ins").mapM fun x => do let bl ← s x 0; return (Note.mk (H {a with bl := bl}.akc) (← s x 1) (← s x 2) (← s x 3) (← n x 4) (← n x 5), bl)
  let given ← (← l "words").mapM fun x => do (← x.getArr?).mapM hx
  let words := given.zipIdx.toArray.map fun (u, g) => let w := fun i => wdOf 32 (unpack (blake2b 0 0 (pack (u[0]! ++ le 8 g ++ le 8 i))))
    (u.map (wdOf 32), Mk.ptab (2 ^ 16 + 16) w, Mk.ptab (2 ^ 18) fun i => w (2 ^ 20 + i))
  let fr := fun g i => let (u, salts, tape) := words[g]!
    if i < u.size then u[i]! else if i < 2 ^ 17 then salts[i]! else tape[(i - 2 ^ 17) % 2 ^ 20 % 2 ^ 17 + 2 ^ 17 * ((i - 2 ^ 17) / 2 ^ 20)]!
  return (⟨a, ins, ← (← l "outs").mapM fun x => do return (← s x 0, ← n x 1), ← f "own" >>= hx, ← (← l "parts").mapM hx, ← j.getObjValAs? Nat "fee", ← j.getObjValAs? Nat "l",
    ← j.getObjValAs? (List Nat) "seats", ← j.getObjValAs? Nat "salt", fr⟩, ← (← l "keys").mapM fun x => do return (← s x 0, ← s x 1))
def main : List String → IO UInt32
  | ["pay", ch, d, w, out] => do
    let f ← readChain ch; let g ← getOracle; let c := cfgOf f; let fl ← f.brs.flatMapM fun b => branchFiles d b.bd
    let bs := f.blocks.toList.map (unpack ·.1); let r := coins (← freshSeed); let hm := theZ.hm fl
    let wish ← if w = "-" then pure none else some <$> IO.ofExcept (Json.parse (← IO.FS.readFile w) >>= wishOf)
    IO.println s!"lim: {show' (theH.lim c fl r (c.br bs.length))}"
    let (b, ms) ← timed fun _ => (runQ g ∅ ((theH.pay c fl g bs (wish.map (·.1))).bind fun (x, qs) =>
      (qs.zip (wish.elim [] (·.2))).foldr (fun (q, z, tn) e l => press (theZ.dev hm) 0 hm z tn (vk z) luck0 q fun y => e (l ++ [y])) (theH.close x) [])).map (·.1)
    let some b := b | return 1
    let ok := (theZ.run c fl r g (bs ++ [b])).isSome
    IO.FS.writeBinFile out (pack b); IO.println s!"V accepts the chain with the new block: {ok}"
    IO.eprintln s!"{b.length} B, {ms} ms"; return if ok then 0 else 1
  | "limits" :: ch :: d => do
    let f ← readChain ch; let c := cfgOf f; let r := coins (← freshSeed)
    let blank := fun (b : Branch) => [pack (f.pid ++ le 1 b.Ks.length ++ zero 144 ++ b.bd ++ zero 160 ++ zf 4 (b.Ks.flatMap (le 2)) ++ b.rules.flatMap (le 8)),
      pack (zero 64 ++ b.Ks.flatMap fun k => le 8 32768 ++ zf 32768 (zero 528 ++ le 8 k)), .empty, .empty, .empty, .empty]
    let fl ← f.brs.flatMapM fun b => d.head?.elim (pure (blank b)) (branchFiles · b.bd)
    for b in c.b0 :: c.brs do
      IO.println s!"{(hex b.bd).take 8} {show' (if d = [] then (limL c (Raws.of fl).load (2 ^ 20) b).map fun e => {e with n := min e.n 1024} else theH.lim c fl r b)}"
    return 0
  | _ => return 2
