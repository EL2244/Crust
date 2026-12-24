import Proof.Lanes.Command
/-! # The command `lanes_flag`: as `lanes`, for code that reads an OR of flags as a number -/
namespace PQ.Lanes
open Isa Isa.Sym Lean Meta Elab Command

def findFlag (C : Claim) (f : Fn) (lib : List Lemma) : Except String Search := do
  let read := f.body.filterMap fun | .cat [⟨.n i, 0, 1⟩] => some i | _ => none
  let hook (id : Nat) : M Unit := do
    let e ← entOf id
    if e matches .bit _ 0xfc .. && read.contains id && (e.when 0 1 0 false).length ≥ 16 then
      issue (C.given f.nIn []) (.ext (.zero ⟨place id, id, 0, 1, false⟩)); mean (key id 0 1 false)
  let mut kn := lib.foldl (·.learn C ·) {}
  for _ in [0:6] do
    let st ← firstPass C f { scalar := true } hook kn
    if !st.kn.grown then return st
    kn := st.kn
  throw "the ranges of the lemmas do not settle"

elab "lanes_flag " N:ident f:ident C:term:max : command => liftTermElabM <| withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  let C ← instantiateMVars (← Term.elabTermEnsuringType C (mkConst ``Claim))
  let N := (← getCurrNamespace) ++ N.getId
  let fn ← realizeGlobalConstNoOverload f
  let o : Options := {}
  let Cv ← unsafe evalExpr Claim (mkConst ``Claim) C
  let f ← unsafe evalExpr Fn (mkConst ``Fn) (mkConst fn)
  let st ← ofExcept (findFlag Cv f (← library))
  let lemmas := st.kn.lemmas.toList
  let (ls, hl) ← addLemmas N lemmas
  let nIn := mkApp (mkConst ``Fn.nIn) (mkConst fn)
  let G ← addPlain (N ++ `given) (mkConst ``Given) (con ``Given.mk [q f.nIn, q Cv.words, share (q Cv.within), q Cv.small, ls])
  let G0 := con ``Claim.given [C, nIn, ls]
  addRefl (N ++ `given_eq) (mkConst ``Given) G0 G
  let (chunks, outs) ← addChunks N fn G (Cv.given f.nIn lemmas) f o.chunk st.cmds
  let last := chunks.back!.2.2.1.getAppArgs
  let mut Ls := q ([] : List (List Found))
  let mut p := con ``First.nil [G, last[0]!, last[2]!]
  for (cs, a, b, out, thm) in chunks.reverse do
    let (a, b) := (a.getAppArgs, b.getAppArgs)
    p := con ``First.cons_k [G, cs, a[0]!, a[1]!, a[2]!, b[0]!, b[1]!, b[2]!, out, Ls, mkConst thm, p]
    Ls := mkApp3 (mkConst ``List.cons [0]) (Quote.ty (List Found)) out Ls
  let body := mkApp (mkConst ``Fn.body) (mkConst fn)
  let one := con ``First.of_eq [G0, G, nIn, body, mkConst ``Slots.nil, Ls, mkConst (N ++ `given_eq), p]
  let two ← proveSecond N C nIn (mkApp (mkConst ``Fn.outs) (mkConst fn)) Ls Cv f.nIn f.outs outs.toList
  let P := Second.parOf Cv.q
  addDeep <| .thmDecl
    { name := N ++ `met, levelParams := [], type := con ``Claim.Met [C, mkConst fn]
      value := con ``Claim.met [C, mkConst fn, ls, Ls, q P.h, q P.big, ← proveWf (mkConst fn), hl, one, two] }

end PQ.Lanes
