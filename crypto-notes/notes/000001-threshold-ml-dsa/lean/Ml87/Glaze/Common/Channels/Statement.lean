import Common.Channels.Statement.Wire
import Ml87.Glaze.Common.Hardness
-- A copy of `Common.Channels.Statement`, cut to what is used here, with no constant changed.
/-! # A PRF under many keys

The engine on real messages pays this advantage for its tags and streams (`Game/Statement/EngineWire`). It is one advantage under all keys in
use, up to one for each pair and key name. No claim at this set takes it to a PRF under one key, which costs a sum over these keys. This file
holds no claim. -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
variable {O : Type} {RO : O → Type}

/-- Answers by `F` under a uniform key for each handle. -/
def underKeys {H K X Y : Type} [Fintype K] [Nonempty K] (F : K → X → Y) :
    (c : O ⊕ H × X) → (H → Option K) → Prog O RO (Two RO (fun _ => Y) c × (H → Option K))
  | .inl y, T => (·, T) <$> call y
  | .inr y, T => (fun r => (F r.1 y.2, r.2)) <$> lookup T y.1
/-- A PRF under many keys: tell `F` under a uniform key for each handle from a random function of handle and input. -/
def prfMany {H K X Y : Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (E : Env O RO) (F : K → X → Y)
    (D : Prog (O ⊕ H × X) (Two RO fun _ => Y) Prop) : ℝ :=
  E.Pr (Prod.fst <$> D.serve (underKeys F) fun _ => none) - E.Pr (aside (fun _ => unif Y) D)
end Common.Channels
