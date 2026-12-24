import ByRun.Adaptive
import SpongeJoin.FJoin
import SpongeJoin.LJTop
/-! What depends on ML-KEM or on the pad in ByRun/Adaptive, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC E2E.AG Fields MM Spec Classical Orc
variable [Kit]
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {Z : Size}

theorem beside_few {E pad Ω} {τ : Type} {f} : Beside code room Rep E pad Ω Z.lim (τ := τ) f fun _ _ _ _ r => SG.Few Z.g r :=
  ⟨fun _ _ l _ _ r => r.few (Nat.le_trans r.counts.2.2.2.2.2.2 l.2.2.2), fun i _ _ _ _ => i, id⟩
end Threshold.Moulin.Ora
