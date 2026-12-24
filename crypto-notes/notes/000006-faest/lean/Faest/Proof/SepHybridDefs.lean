import Faest.Proof.SepDefs
import Faest.Proof.IdealForge
/-! The hybrid proof relative to an oracle: definitions and steps. -/
namespace Faest.Sep.Hybrid
open Prog hiding pure bind
open Ctx Ideal Ideal.Forge

variable (C : Ctx)

def treeTo (E : C.Ciph) : (q : TreeQ C) → Prog (C.withE E).TreeSig (C.TreeSig.R q)
  | .ro q => ask (S := (C.withE E).TreeSig) (.ro q)
  | .tree mu δ => (ask (S := (C.withE E).TreeSig) (.tree mu δ)).bind fun o => .pure (Tree.down E o)

/-- A tree query answered through level `h` and key `J`. -/
def viaPrp (E : C.Ciph) (h J : Nat) : Handler C.TreeSig PrpSig (Cache C.P.M × Nat) := fun q s =>
  ((treeTo C E q).lift (S := (C.withE E).TreeSig) ((C.withE E).muHandler h)).simulate ((C.withE E).prpHandler J) s

def ViaCalls : Prop := ∀ h J, ∃ K : Handler C.TreeSig (PrpSig.cipher C.P.lam 128) (Cache C.P.M × Nat),
  (∀ q s E, (K q s).given E = viaPrp C E h J q s) ∧ ∀ q s, (K q s).Calls (if C.isTree q then 2 * C.W else 0)

end Faest.Sep.Hybrid
