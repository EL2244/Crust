import Sylvanite.Spec.Math.Quantum.ChainExt
import Sylvanite.Spec.Lemmas.Math.Protocol.InstancesMore
import Sylvanite.Spec.Math.Protocol.Final
/-! Online extraction for the client proof of each suite. -/
open ENNReal
namespace Sylvanite.Nizk
open Quantum
variable {Q₂ Y : Type} (R₂ : Q₂ → Type) [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  (RY : Y → Type)

namespace ClientCfg
open Client
variable {P : Params} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K}
  (H : Hashes P) {a : ℕ}
/-- Rules for choosing among preimages in the client proof's tree. -/
abbrev Picks (c : ClientCfg P K) :=
  Pick (Digest × Digest) × Pick (Leaf (ZMod P.q) (TailA.Row c.nr c.e) c.η)

open Classical in
/-- The online extractor of the client proof. The threshold `a` enters the analysis only. -/
noncomputable def Ok.qext (ok : c.Ok) (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a) (pk : c.Picks) :
    (c.sys H).QExt R₂ Y RY :=
  (TailA.rbr _ ok.wf (ok.sound hn) ha).qext (D := Digest) _ pk.1 pk.2
    (fun _ _ W => toWit (c.read W)) (fun st K w => decide (w.Short K st.h st.ct)) R₂ Y RY

open Classical in
noncomputable def Ok.qext_physical (ok : c.Ok) (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a)
    (pk : c.Picks) : (ok.qext R₂ RY H hn ha pk).Physical := Rbr.qext_physical ..

end ClientCfg

end Sylvanite.Nizk
