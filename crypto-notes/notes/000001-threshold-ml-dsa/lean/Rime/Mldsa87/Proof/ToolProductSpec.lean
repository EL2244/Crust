import Rime.Mldsa87.Proof.ToolSpec
import Rime.Proof.Lemmas.Gadget.Open
noncomputable section
namespace Rime.Kit
open Common
def Products : Prop := (∀ (O F β : Type) (VO : O → Type) (νO : (z : O) → PMF (VO z)) (U : F → Type) [Fintype F]
    (ν : (f : F) → PMF (U f)) (π : PMF ((f : F) → U f)) (p : Prog (O ⊕ F) (Two VO U) β), (∀ g, π g = ∏ f, ν f (g f)) →
    lazy (laws νO ν) p (fun _ => none) = π.bind fun g => lazy νO (p.via (given g)) fun _ => none) ∧
  ∀ (F U : Type) [Fintype F] (ν : F → PMF U) g, Lemmas.GadgetBinding.piPMF ν g = ∏ f, ν f (g f)
end Rime.Kit
