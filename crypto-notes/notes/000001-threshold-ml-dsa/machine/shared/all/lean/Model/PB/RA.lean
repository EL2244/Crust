import Model.PB.RaMain
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel

theorem val_g1_le_g2 (E : Env) (cap : Caps) (k : FKey) (j : Nat) {α : Type} (T : Prog VQ VA α) (τ : Tb) :
    val (guarded E cap (core1 E (some k) j)) (won j) T ([], {}) τ ≤ val (guarded E cap (core2 E k j)) (won j) T ([], {}) τ :=
  Ra.main E cap k j T τ

end E2E.PB
