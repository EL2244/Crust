import Proof.Lanes.FindSecond
import Proof.Lanes.SecondSound
import Proof.Lanes.Quote
/-! # The second pass in the kernel -/
namespace PQ.Lanes
open Isa Isa.Sym Lean Meta Elab

set_option maxRecDepth 100000 in
kernelize acts

quoting Line
quoting Field
quoting Fact
instance {α} [Quote α] : Quote (Option α) := ⟨mkApp (mkConst ``Option [0]) (Quote.ty α), fun o => optE (Quote.ty α) (o.map q)⟩
quoting Qf
quoting Xf
quoting Mean
quoting Item
quoting Tab
quoting Why
quoting Arg
quoting Act

theorem Two.good_k {X : Ctx} {as S S'} (hq : Nat.blt 0 X.P.q = true) (e : acts.k X as S = some S') (g : Two.Good X S') :
    Two.Good X S := Two.good_step hq (acts.k_eq ▸ e) g

theorem Two.good_of {X X' T v v' l l' p p' f f' o o'} (g : Two.Good X' ⟨T, v', l', p', f', o'⟩)
    (hX : X = X') (hv : v = v') (hl : l = l') (hp : p = p') (hf : f = f') (ho : o = o') : Two.Good X ⟨T, v, l, p, f, o⟩ := by
  subst_vars; exact g

/-- A list in pieces that end where `cuts` says (numbers of elements left); gives the term for each cut. -/
def addSuffixes {α} [Quote α] (name : Name) (l : List α) (cuts : Array Nat) : CoreM (Array Expr) := do
  let a := l.toArray
  let mut tail := q ([] : List α)
  let mut left := 0
  let mut res := #[]
  for c in cuts.reverse do
    while left < c do
      let n := min c (left + 256)
      let e := (a.extract (a.size - n) (a.size - left)).foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) (Quote.ty α) (q x) r) tail
      tail ← addPlain (name ++ Name.mkSimple s!"last{n}") (Quote.ty (List α)) (share e)
      left := n
    res := res.push tail
  return res.reverse

/-- Adds `N.good : Two.Good ⟨⟨C.q, h, big⟩, C.small, nIn, outs⟩ ⟨.nil, C.free, C.lines, C.pre, inOrder Ls, C.post⟩` and returns it;
`second_sound` takes it. `Cv`, `nInV`, `outsV` and `LsV` are the values of the terms. -/
def proveSecond (N : Name) (C nIn outs Ls : Expr) (Cv : Claim) (nInV : Nat) (outsV : List Atom) (LsV : List (List Found))
    (budget : Nat := 4000) : MetaM Expr := withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  let found := inOrder LsV
  let S ← ofExcept (Second.walk Cv nInV outsV.toArray found.toArray)
  let pieces := Second.arrange S budget
  let X : Ctx := ⟨S.P, Cv.small, nInV, outsV⟩
  let mut states : Array Two := #[⟨.nil, Cv.free, Cv.lines, Cv.pre, found, Cv.post⟩]
  for as in pieces do
    let mut s := states.back!
    for a in as do
      let some s' := act X a s | throwError "second pass: {(repr a).pretty 120 |>.take 600} fails; next result {(repr s.post.head?).pretty 120 |>.take 300}"
      s := s'
    states := states.push s
  unless states.back!.post.isEmpty do throwError "second pass: results are left"
  let nm (s : String) := N ++ Name.mkSimple s
  let lines ← addSuffixes (nm "lines") Cv.lines (states.map (·.lines.length))
  let pre ← addSuffixes (nm "pre") Cv.pre (states.map (·.pre.length))
  let fnd ← addSuffixes (nm "all") found (states.map (·.found.length))
  let post ← addSuffixes (nm "post") Cv.post (states.map (·.post.length))
  let par (m : Expr) := con ``Par.mk [m, q S.P.h, q S.P.big]
  let XE ← addPlain (nm "ctx") (mkConst ``Ctx) (con ``Ctx.mk [par (q Cv.q), q Cv.small, q nInV, Isa.Word.atomsExpr outsV])
  let mut st := #[]
  for h : i in [0:states.size] do
    let T ← if i == 0 then pure (mkConst ``Tab.nil) else addPlain (nm s!"tab{i}") (mkConst ``Tab) (share (q states[i].T))
    st := st.push (T, con ``Two.mk [T, q states[i].v, lines[i]!, pre[i]!, fnd[i]!, post[i]!])
  let tt := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let k := pieces.size
  let mut prf := mkAppN (mkConst ``Two.good_end) #[XE, st[k]!.1, q states[k]!.v, lines[k]!, pre[k]!, fnd[k]!]
  for j in [0:k] do
    let i := k - 1 - j
    let as ← addPlain (nm s!"acts{i}") (Quote.ty (List Act)) (share (q pieces[i]!))
    addRefl (nm s!"second{i}") (mkApp (mkConst ``Option [0]) (mkConst ``Two)) (con `PQ.Lanes.acts.k [XE, as, st[i]!.2])
      (optE (mkConst ``Two) st[i + 1]!.2)
    prf := mkAppN (mkConst ``Two.good_k) #[XE, as, st[i]!.2, st[i + 1]!.2, tt, mkConst (nm s!"second{i}"), prf]
  let pr (f : Name) := mkApp (mkConst f) C
  let eqn (s : String) (ty a b : Expr) : MetaM Expr := do addRefl (nm s) ty a b; pure (mkConst (nm s))
  let X0 := con ``Ctx.mk [par (pr ``Claim.q), pr ``Claim.small, nIn, outs]
  let all := con ``inOrder [Ls]
  let args := #[X0, XE, st[0]!.1, pr ``Claim.free, q Cv.free, pr ``Claim.lines, lines[0]!, pr ``Claim.pre, pre[0]!, all, fnd[0]!,
    pr ``Claim.post, post[0]!, prf,
    ← eqn "ctx_eq" (mkConst ``Ctx) X0 XE, ← eqn "free_eq" natT (pr ``Claim.free) (q Cv.free),
    ← eqn "lines_eq" (Quote.ty (List Line)) (pr ``Claim.lines) lines[0]!, ← eqn "pre_eq" (Quote.ty (List Fact)) (pr ``Claim.pre) pre[0]!,
    ← eqn "all_eq" (Quote.ty (List Found)) all fnd[0]!, ← eqn "post_eq" (Quote.ty (List Fact)) (pr ``Claim.post) post[0]!]
  addDeep <| .thmDecl
    { name := nm "good", levelParams := [], value := mkAppN (mkConst ``Two.good_of) args
      type := con ``Two.Good [X0, con ``Two.mk [st[0]!.1, pr ``Claim.free, pr ``Claim.lines, pr ``Claim.pre, all, pr ``Claim.post]] }
  return mkConst (nm "good")

end PQ.Lanes
