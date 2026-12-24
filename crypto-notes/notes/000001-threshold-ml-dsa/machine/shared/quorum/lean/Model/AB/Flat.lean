import Model.AB.Eng
import Model.AB.HistR
import Model.AB.FlatA
import Model.AB.FlatB
/-! The vault over its runs as one program; the key is drawn first. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

theorem flat_le (X G E nC cap) (j : Nat) (W : VHA → Prop) {α : Type} (T : Prog VQA VAA α) :
    valA G E nC cap (vaultSysA G E (engV X) cap.run) W T ≤
      val (guarded G E nC cap (core1 X G E none j)) (fun a _ => ind (decide (W a.1))) T ([], {}) [] :=
  flat_gen X G E nC cap j (fun _ h _ => ind (decide (W h))) (fun _ _ _ => ind_nonneg _) T
theorem val_early (X G E nC cap) (j : Nat) {α : Type} (g : VHA × S1 → Tb → Rat) (T : Prog VQA VAA α) (s : VHA × S1) (τ : Tb) :
    val (guarded G E nC cap (core1 X G E none j)) g T s τ = fkey.E fun k => val (guarded G E nC cap (core1 X G E (some k) j)) g T s τ :=
  Fl.early X G E nC cap j g T s τ

end E2E.AB
