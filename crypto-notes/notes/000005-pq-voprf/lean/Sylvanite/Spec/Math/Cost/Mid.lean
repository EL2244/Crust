import Sylvanite.Spec.Math.Cost.Law
import Sylvanite.Spec.Reductions
import Sylvanite.Spec.WireGames
/-!
The components of the one-more reduction on strings, over the table operations: the own extractor, the parts, typed
programs lowered to strings, setting answers, and repeated KeyGen attempts. It is the specification of the Rust
handlers: it reads whole typed queries where the code reads a few blocks.
-/
namespace Sylvanite
open Function (partialInv)

namespace Suite
variable (S : Suite)

/-- Programs over the typed oracles and the symbol oracle. -/
abbrev OwnM := Comp (S.Q ⊕ S.SymQ) (SumR S.R fun _ => S.P.F)

variable {S} in
def OwnM.hon {α} (c : S.M α) : S.OwnM α :=
  c.subst fun q => Comp.ask (Q := S.Q ⊕ S.SymQ) (R := SumR S.R fun _ => S.P.F) (.inl q)
variable {S} in
/-- With the symbols `G`. -/
def OwnM.at {α} (c : S.OwnM α) (G : S.SymQ → S.P.F) : S.M α :=
  c.subst fun | .inl q => Comp.ask q | .inr q => .pure (G q)

/-- Extraction from the adversary's own queries `Λ` of the kinds `keep`; it may also hash. -/
structure OwnExt where
  keep : S.cl.Q → Bool
  run : S.cl.L → ClSt S.H → S.P.FullKey → S.cl.Proof → Comp S.cl.Q S.cl.R S.P.ClWit

end Suite

namespace Cost
open Suite Seeding Bridge

/-- The components of the reduction. `publish` gets one list of uniform words for each entry of
`sizes` and returns the key, its proof and the answers to set, newest first. `shared` tells
which strings of a KeyGen attempt go to the table that the adversary sees. -/
structure Parts (S : Suite) where
  X : S.OwnExt
  sizes : List ℕ
  publish : S.P.MatA → S.P.PubMat → List (List Word) →
    S.M (Option (PubKey S.H × S.pk.Proof × Log S.Q S.R))
  shared : Bytes → Bool

variable {S : Suite} {Z : Seeding S} (β : Bridge Bytes Block Z.Q Z.R) (Y : Parts S)
abbrev U (S : Suite) := Upper S.SymQ fun _ => S.P.F

def op {X RX} (q : TOp) : Upper X RX q.Ans :=
  Comp.ask (Q := TOp ⊕ X) (R := SumR TOp.Ans RX) (.inl q)

/-- `n` uniform words. -/
def draw {X RX} : ℕ → Upper X RX (List Word)
  | 0 => pure []
  | n + 1 => do let w ← op .word; (w :: ·) <$> draw n

def draws {X RX} : List ℕ → Upper X RX (List (List Word))
  | [] => pure []
  | n :: ns => do let ws ← draw n; (ws :: ·) <$> draws ns

/-- A typed program: key ids in two levels, typed queries read from strings. -/
noncomputable def lower {α} (c : S.OwnM α) : U S α :=
  c.subst fun
    | .inl q => onPub ((Z.base q).subst β.read)
    | .inr q => Comp.ask (Q := TOp ⊕ S.SymQ) (R := SumR TOp.Ans fun _ => S.P.F) (.inr q)

/-- Sets the answer to a typed query and keeps the rest of its blocks. -/
noncomputable def setQ {X RX} (e : Σ q, S.R q) : Upper X RX Unit := do
  let w ← onPub (β.readList (.inl e.1) Finset.univ.toList)
  Finset.univ.toList.forM fun i =>
    op (.put (β.enc ⟨.inl e.1, i⟩) ((β.split (.inl e.1)).symm (e.2, (β.split _ w).2) i))

variable (Z) in
/-- Does attempt number `a` of KeyGen on this seed succeed? -/
noncomputable def succeeds (a : Fin S.P.keyTries) (seed : Z.Sd) : Z.M Bool := do
  let σ ← extra (.kseed a seed)
  let t ← extra (.ktape σ)
  Option.isSome <$> Z.lift (Z.keyAttempt t)

/-- Sends the strings of an attempt to the shared or to the private table. -/
def route {X RX α} (c : Comp Bytes (RB Bytes Block) α) : Upper X RX α :=
  c.subst fun b => if Y.shared b then op (.hash b) else op (.priv b)

/-- Runs attempts until one succeeds, forgets that one, and goes on with `k`. `c` is an attempt
on `digestWords` words. -/
def tries {X RX} (c : List Word → Comp Bytes (RB Bytes Block) Bool) (k : Upper X RX Bool) :
    ℕ → Upper X RX Bool
  | 0 => pure false
  | n + 1 => do
    op .mark
    let ws ← draw num(digestWords)
    if ← route Y (c ws) then do op .undo; k else tries c k n

end Cost
end Sylvanite
