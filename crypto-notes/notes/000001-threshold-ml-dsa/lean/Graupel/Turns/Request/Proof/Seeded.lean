import Graupel.KeySeed.Proof
import Graupel.Turns.Request.Proof.Release
import Graupel.Turns.Request.Statement.Seeded
/-! # Graupel on request, the count at a pass: a dealer with seeds -/
namespace Graupel.OnRequest
open Common Common.Threshold
theorem seeded : Seeded := fun E F T N C ε A qH qS M D a b c d right caps hq => by
  intro B A' limit
  have e : (keyed F T N C).chance B = forgePass F T N C B := by
    rw [pass_with]
    simp only [KeySeed.Keyed.chance, keyed, via_self, forgeWith, LawfulMonad.bind_assoc]
  have e' : (keyedClear F T N C).chance B = forgeClear F T N C B := by
    simp only [KeySeed.Keyed.chance, keyedClear, via_self, forgeClear, forgeWith, LawfulMonad.bind_assoc, bind_map_left,
      KeySeed.serve_const fun κ => noting F T N (clearEntries F T N κ)]
  exact ⟨e, e', ((KeySeed.transfer _ _ _ _ _ _ _ A).1 qS D hq).trans (add_le_add (e.trans_le
    (atPass.2.1 E F T N C ε _ qH M a b c d right caps)) le_rfl), ((KeySeed.transfer _ _ _ _ _ _ _ A).1 qS D hq).trans
    (add_le_add (e'.trans_le (inClear.2.1 E F T N C ε _ qH M a b c d right caps)) le_rfl)⟩
theorem seededFromStandard : SeededFromStandard := fun x hx =>
  have one {y} (h : PassWith x y) : SeededWith x y := fun E F T N C ε A qH qS M D a b c d right caps hq =>
    have e := seeded E F T N C ε A qH qS M D a b c d right caps hq
    have u := h E F T N C ε _ qH M a b c d right caps
    ⟨((KeySeed.transfer _ _ _ _ _ _ _ A).1 qS D hq).trans (add_le_add (e.1.trans_le u.1) le_rfl),
      ((KeySeed.transfer _ _ _ _ _ _ _ A).1 qS D hq).trans (add_le_add (e.2.1.trans_le u.2) le_rfl)⟩
  ⟨fun y hy => one ((fromStandard x hx).1 y hy).1, fun n pre S a b => one ((fromStandard x hx).2 n pre S a b)⟩
end Graupel.OnRequest
