import Proof.Lanes.Sound
import Proof.Lanes.ProveSecond
import Proof.Lanes.Lemmas
/-!
# The command `lanes`

`lanes N f C` proves `N.met : C.Met f`. Compiled code finds the certificates, and the kernel checks them.
-/
namespace PQ.Lanes
open Isa Isa.Sym Lean Meta Elab Command

theorem First.cons_k {G cs n r t n' r' t' out Ls} (e : runCmds.k G cs ⟨n, r, t, []⟩ = some ⟨n', r', t', out⟩)
    (h : First G n' r' t' Ls) : First G n r t (out :: Ls) := First.cons (runCmds.k_eq ▸ e) h

theorem First.of_eq {G G' n r t Ls} (e : G = G') (h : First G' n r t Ls) : First G n r t Ls := e ▸ h

quoting Words

/-- Tries the search strategies in turn; the message is that of the first. -/
def findBoth (C : Claim) (f : Fn) (o : Options) (lib : List Lemma) : Search × Option String := Id.run do
  let mut first : Option (Search × Option String) := none
  let bare := C.lines.any (· matches .any _) && !f.body.any fun
    | .op .eqz .. | .op .mux .. | .op (.borrow _) .. | .op .ltu .. | .op .lts .. => true | _ => false
  let o := { o with scalar := o.scalar || bare }
  for o in [o, { o with scalar := true }, { o with narrow := false }, { o with few := false }, { o with parts := false, few := false }, { o with factors := true }, { o with terms := 4 }] do
    match findFirst C f o lib with
    | .error e => if first.isNone then first := some ({ S := default }, some e)
    | .ok st =>
      match Second.walk C f.nIn f.outs.toArray st.S.out.reverse.toArray with
      | .ok _ => return (st, none)
      | .error e => if first.isNone then first := some (st, some e)
    if o.once then break
  return first.get!

def proveClaim (N fn : Name) (C : Expr) (o : Options) : MetaM Unit := withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  let Cv ← unsafe evalExpr Claim (mkConst ``Claim) C
  let f ← unsafe evalExpr Fn (mkConst ``Fn) (mkConst fn)
  let (st, err) := findBoth Cv f o (← library)
  if let some e := err then throwError e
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

elab "lanes " N:ident f:ident C:term:max : command => liftTermElabM do
  let C ← instantiateMVars (← Term.elabTermEnsuringType C (mkConst ``Claim))
  proveClaim ((← getCurrNamespace) ++ N.getId) (← realizeGlobalConstNoOverload f) C {}

end PQ.Lanes
