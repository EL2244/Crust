import Common.Hops.Proof.Eval
import Common.Hops.Proof.ExpandA.Transform
import Common.Tools.Prog
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import Shared.Ntt.Spec
open Common Common.ExpandA
/-! # Two definitions of the transform agree -/
namespace Refine.Moulin.Fips
open Rust
open Shared.Games Shared.Games.Rust

theorem brv_eq : ∀ i < 256, brv i = Ntt.brv i := by decide +kernel
theorem wide_ntt (w : Fin 256 → Fq) : ntt w = Ntt.ntt w := funext fun i => by
  simp only [ntt_form, zeta, Ntt.ntt_form, Ntt.root, brv_eq i i.isLt]
theorem ntt_wide_intt (a : Fin 256 → Fq) : Ntt.ntt (intt a) = a := by
  rw [← wide_ntt]; exact rightInverse a
end Refine.Moulin.Fips
