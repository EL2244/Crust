import Sylvanite.Spec.Math.Cost.Mid
import Sylvanite.Proof.Math.Cost.Law
import Sylvanite.Spec.Reductions
import Sylvanite.Spec.WireGames
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Spec.Sampler
/-!
The one-more reduction on strings, over the table operations. It is the specification of the Rust
handlers: it reads whole typed queries where the code reads a few blocks.
-/
namespace Sylvanite
open Function (partialInv)

namespace Suite
variable (S : Suite)

variable {S} in
def OwnM.sym {α} (c : S.Sym α) : S.OwnM α :=
  c.subst fun q => Comp.ask (Q := S.Q ⊕ S.SymQ) (R := SumR S.R fun _ => S.P.F) (.inr q)
abbrev Cache := S.H.Tag → S.P.Ct → Option ((S.P.Slot → S.P.F) × (S.P.Slot → S.P.F))

variable {S} (X : S.OwnExt)
open OwnM

/-- `extOracle` on a request, with extraction from `Λ`. -/
noncomputable def OwnExt.eval (k : S.Pub) (Λ : S.cl.L) (seen : S.Cache) (tag : S.H.Tag)
    (req : S.Request) : S.OwnM (Option S.Response × S.Cache) := do
  let some h := S.H.toH (← hon (hash (.ht k.kid tag))) | pure (none, seen)
  let st : ClSt S.H := ⟨k.kid, tag, h, req.ct⟩
  if !(← hon (liftCl (S.cl.verify st k.full req.π))) then pure (none, seen) else
  let w ← hon (liftCl (X.run Λ st k.full req.π))
  let μγ := (seen tag req.ct).getD (w.mu, w.gamma k.full req.ct)
  let c ← sym (forFin fun j => S.symbol h (μγ.1 j) (μγ.2 j))
  let r ← hon (S.respondSym k.kid tag req.ct c)
  pure (some r, fun t c => if t = tag ∧ c = req.ct then some μγ else seen t c)

variable (S) in
/-- `checkSym` as an oracle program. -/
noncomputable def checkM (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input) (out : S.H.Out) :
    S.OwnM Bool := do
  let some h := S.H.toH (← hon (hash (.ht kid tag))) | pure false
  let x := S.H.toX (← hon (hash (.h1 kid tag input)))
  let F ← sym (Comp.ask (h, x))
  if x = 0 ∨ F = 0 then pure false else
  hon ((fun o => decide (o = out)) <$> hash (.h2 kid tag input F))

/-- The entry of `Λ` that a hash query adds. -/
def OwnExt.note : (q : S.Q) → S.R q → S.cl.L
  | .inr (.inl q), r => if X.keep q then [⟨q, r⟩] else []
  | _, _ => []

noncomputable def OwnExt.oracle (k : S.Pub) : ∀ q : S.OQ, (S.H.Tag → ℕ) × S.Cache × S.cl.L →
    S.OwnM (S.OR q × (S.H.Tag → ℕ) × S.Cache × S.cl.L)
  | .hash q, s => (fun r => (r, s.1, s.2.1, X.note q r ++ s.2.2)) <$> hon (Comp.ask q)
  | .eval tag req, s => (fun o => (o.1,
      if o.1.isSome then Function.update s.1 tag (s.1 tag + 1) else s.1, o.2, s.2.2)) <$>
      X.eval k s.2.2 s.2.1 tag req
  | .check tag input out, s => (·, s) <$> S.checkM k.kid tag input out

open Classical in
/-- `extPlay` as an oracle program. -/
noncomputable def OwnExt.play (A : S.OmuAdv) (k : S.Pub) : S.OwnM Bool := do
  let (fg, s) ← (A k.pk k.π).sim (X.oracle k) (fun _ => 0, fun _ _ => none, [])
  if S.OneMore s.1 fg then allC (fg.2.map fun io => S.checkM k.kid fg.1 io.1 io.2) else pure false

/-- Adds an entry to the table that it belongs to. -/
def Logs.add : (Σ q, S.R q) → S.Logs → S.Logs
  | ⟨.inl q, r⟩, L => (⟨q, r⟩ :: L.1, L.2)
  | ⟨.inr (.inl q), r⟩, L => (L.1, ⟨q, r⟩ :: L.2.1, L.2.2)
  | ⟨.inr (.inr q), r⟩, L => (L.1, L.2.1, ⟨q, r⟩ :: L.2.2)

end Suite

namespace Cost
open Suite Seeding Bridge

variable {S : Suite} {Z : Seeding S} (W : S.Codec) (β : Bridge Bytes Block Z.Q Z.R) (Y : Parts S)

/-- The entry of `Λ` that a string and its hash add. -/
noncomputable def view (b : Bytes) (a : Block) : S.cl.L :=
  match β.dec b with
  | some ⟨.inl q, _⟩ => Y.X.note q (β.split (.inl q) fun _ => a).1
  | _ => []

abbrev Adv (S : Suite) := Bytes → timed.Adv (WOQ S) WOR (WForgery S)

/-- Counters by tag, the extracted pairs, and the adversary's kept queries. -/
abbrev St (S : Suite) := (Bytes → ℕ) × S.Cache × S.cl.L

noncomputable def check (kid : S.H.Kid) (info input : Bytes) (out : S.H.Out) : U S Bool :=
  match partialInv W.tag info, partialInv W.input input with
  | some t, some x => lower β (S.checkM kid t x out)
  | _, _ => pure false

noncomputable def handler (k : S.Pub) : ∀ q : (timed.E ⊕ Bytes) ⊕ WOQ S, St S →
    U S (SumR (SumR timed.RE fun _ => Block) WOR q × St S)
  | .inl (.inl n), s => (·, s) <$> op (.tick n)
  | .inl (.inr b), s => (fun a => (a, s.1, s.2.1, view β Y b a ++ s.2.2)) <$> op (.hash b)
  | .inr (.eval info req), s =>
    match partialInv W.tag info, partialInv W.req req with
    | some t, some r => (fun o => (o.1.map W.resp,
        if o.1.isSome then Function.update s.1 info (s.1 info + 1) else s.1, o.2, s.2.2)) <$>
        lower β (Y.X.eval k s.2.2 s.2.1 t r)
    | _, _ => pure (none, s)
  | .inr (.check info input out), s => (·, s) <$> check W β k.kid info input out

open Classical in
/-- The game on a published key. -/
noncomputable def serve (A : Adv S) (k : S.Pub) : U S Bool := do
  let (fg, s) ← (A (W.pk (k.pk, k.π))).sim (handler W β Y k) (fun _ => 0, fun _ _ => none, [])
  if WOneMore W s.1 fg then allC (fg.2.map fun io => check W β k.kid fg.1 io.1 io.2)
  else pure false

/-- Publishes `(M, mat)` with a simulated proof, then plays. -/
noncomputable def after (A : Adv S) (M : S.P.MatA) (mat : S.P.PubMat) : U S Bool := do
  let ws ← draws Y.sizes
  let some (pk, π, E) ← lower β (OwnM.hon (Y.publish M mat ws)) | pure false
  E.reverse.forM (setQ β)
  let kid ← lower β (OwnM.hon (hash (.kid pk π)))
  serve W β Y A ⟨pk, π, kid, M⟩

/-- The reduction's game for the matrices `(M, mat)`. The code's attempt `c` is a parameter, since
what it leaves in the table matters. -/
noncomputable def play (c : List Word → Comp Bytes (RB Bytes Block) Bool) (A : Adv S)
    (M : S.P.MatA) (mat : S.P.PubMat) : U S Bool :=
  tries Y c (after W β Y A M mat) S.P.keyTries

end Cost
end Sylvanite
