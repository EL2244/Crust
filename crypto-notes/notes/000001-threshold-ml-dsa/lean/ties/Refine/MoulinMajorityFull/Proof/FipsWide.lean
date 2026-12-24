import Common.Hops.Proof.Eval
import Common.Hops.Statement.ExpandA
import Common.Tools.Prog
import Rust.Std.Bytes
import Shared.Gauss.Hints.HintRing
import Shared.Ntt.Spec
open Common Common.ExpandA
namespace Refine.MoulinMajorityFull.Fips
open Shared.Games Shared.Games.Rust

theorem brv_eq : ∀ i < 256, brv i = Ntt.brv i := by decide +kernel
theorem wide_ntt (w : Fin 256 → Fq) : ntt w = Ntt.ntt w := funext fun i => by
  simp only [ntt_form, zeta, Ntt.ntt_form, Ntt.root, brv_eq i i.isLt]
end Refine.MoulinMajorityFull.Fips
