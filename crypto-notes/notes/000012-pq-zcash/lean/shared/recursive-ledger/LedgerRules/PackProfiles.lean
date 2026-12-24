import LedgerRules.CoreGame
/-! What a pool pack shows under a back end, for the privacy runs: its parts. Blocks show none of it.
    cap = none: the tower profile, parts are leaves. some R: the merging profile, a step gives one fresh part if its rank is at most R, else parts stay. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (c : Core W) (cap : Option Nat)
structure Piece (W : Type) where
  (rank anc : Nat)        -- anc: chain length at the step, less the depth of a lift
  word : W
  (live dead : List W)
def Piece.doc (y : Piece W) : Doc W := .list [.w y.word, .n y.rank, .n y.anc, .bag (y.live.map .w), .bag (y.dead.map .w)]
/-- leaves have rank 0; any number of them make one part of rank 1 -/
def rankOf (rs : List Nat) : Nat := if rs.all (· == 0) then 1 else
  let l := rs.filter (· != 0) ++ (if rs.contains 0 then [1] else []); max ((2 * (l.map (2 ^ ·)).sum - 1).log2) (l.foldl max 0 + 1)
def prof : Core W := let ids (k : c.Pack) := Doc.sortOn o.lt .w ((c.packTxs k).map (c.head · |>.txid))
  { c with
    Pack := c.Pack × List (Piece W)
    docPack := fun k => .cons (c.docPack k.1) (.bag (k.2.map Piece.doc))
    prove := fun ks d ch p ss hs fee dp co => (c.prove ks d ch p ss (hs.map (·.1)) fee dp co).map fun r =>
      ((r.1, [⟨0, ch.length - dp, co 63, ids r.1, []⟩]), r.2)
    serve := fun ch q co => ((c.serve ch q co).1, (c.serve ch q co).2.map (·, []))
    packTxs := fun k => c.packTxs k.1
    claims := fun k => c.claims k.1
    agg := fun ch op ks co => (c.agg ch op (ks.map (·.1)) co).map fun r =>
      let l := ids r.1; let src := ((if op = .merge then ks else ks.take 1).flatMap (·.2)).filter (·.live.any l.contains)
      let n := rankOf (src.map (·.rank)); let a := match op with | .lift d => ch.length - d | _ => (src.map (·.anc)).foldl max 0
      ((r.1, if cap.any (n ≤ ·) then [⟨n, a, co 0, l, []⟩] else Doc.sortOn o.lt Piece.doc (src.map fun y =>
        { y with live := y.live.filter l.contains, dead := Doc.sortOn o.lt .w (y.dead ++ y.live.filter (!l.contains ·)) })), r.2)
    mkBlk := fun ch ks => c.mkBlk ch (ks.map (·.1)) }
def designP (P : Par) (two : Bool) (K : Nat) (cap : Option Nat) : Design := fun W _ o => prof o (design P two K W o) cap
end LedgerRules.ChainCircuits
