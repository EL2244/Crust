import Model.PB.Gen
import Model.PB.Alg
import Model.PB.BaseC
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel

theorem base_init (E : Env) (cap : Caps) (k : FKey) (j : Nat) : Base E cap k j [] {} := base_init' E cap k j
theorem base_keeps (E : Env) (cap : Caps) (k : FKey) (j : Nat) :
    Keeps (guarded E cap (core2 E k j)) fun s => Base E cap k j s.1 s.2 := base_keeps' E cap k j

end E2E.PB
