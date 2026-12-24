import Rep3.Spec.ForestLayers
import Rep3.Spec.SboxCircuit
/-! # The trees of a batch, their leaves and the witness, with any choice of S-box for each layer -/
namespace Faest.Rep3
open Trees

/-- The first index is the session. -/
structure Forest (C : Ctx) where
  witness : Sec (BitVec C.P.ell)
  node : Nat → Nat → Sec C.Key
  coms : Nat → Sec (List (List C.Com))
  streams : Nat → Sec (List (List C.Stream))
  uhi : Nat → Sec (BitVec (10 * C.P.w))

def forestDepth (s : ParamSet) : Nat := 10 * (height s.params + if s.params.em then 1 else 2)

/-- The layers of `tab:circuit`. Proved in `Rep3/Circuit/Forest.lean`. -/
def ForestDepths : Prop := [.em128f, .f128f, .em128s, .f128s].map forestDepth = [130, 140, 160, 170]

variable (s : ParamSet) (T : Tables s.params) (sk : Bool)

/-- From round `t` on, for a plan of `forestDepth s` layers. -/
def forestCircuit (plan : List Stretch) (t size : Nat) (iv : Nat → BitVec 128) (uh : Nat → BitVec (3 * (faest s T sk).P.lam))
    (x : BitVec (faest s T sk).P.nx) (k : Sec (faest s T sk).Key) (root : Nat → Sec (faest s T sk).Key) :
    Build (Forest (faest s T sk)) := do
  let W : Wiring (faest s T sk) := ⟨size, iv, x⟩
  let v ← sboxCircuit W.layer plan t fun σ => load size (k σ) (root · σ)
  pure {
    witness σ := W.witness (v σ)
    node j α σ := W.node (v σ) j α
    coms j σ := tab s.params.tau fun i => tab (s.params.N i) (W.commitment (v σ) (uh j) j i)
    streams j σ := tab s.params.tau fun i => tab (s.params.N i) (W.stream (v σ) j i)
    uhi j σ := W.uhi (v σ) j }

/-- The one-way function alone, for a plan of ten layers. -/
def owfCircuit (plan : List Stretch) (t : Nat) (x : BitVec (faest s T sk).P.nx) (k : Sec (faest s T sk).Key) :
    Build (Sec (BitVec (faest s T sk).P.ny)) := do
  let W : Wiring (faest s T sk) := ⟨0, fun _ => 0, x⟩
  let v ← sboxCircuit W.layer plan t fun σ => load 0 (k σ) fun _ => 0
  pure fun σ => W.image (v σ)

end Faest.Rep3
