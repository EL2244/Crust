import Sylvanite.Spec.Final.Crowd
import Sylvanite.Spec.Final.UnlinkTight
import Sylvanite.Spec.Final.QUnlinkTight
import Sylvanite.Spec.Traced.Final.Perm
import Sylvanite.Spec.Traced.Final.QClaims
/-! The claims of Spec/Final/Crowd.lean for the API with its traces: target and other clients all run it. -/
open Aeneas Aeneas.Std sylvanite_core ENNReal
namespace Sylvanite.Impl.Code
open Final Bridge Leak Nizk Quantum Scheme
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {cl : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes cl k)) (cx : params_ctx.Ctx)
  (lo hi c : ℕ) (n : Numbers) (verifiable : Prop)

/-- Both groups of claims; the second if the suite is verifiable. -/
def Crowded (o : ℕ) {M : Model Final.Bytes (RB Final.Bytes Block)} (Γ : Play M Seen)
    (I : Bool → ℕ∞ → Scheme.Env M Seen Bool → ℝ≥0∞)
    (ok : ∀ {G RG α}, M.Adv G RG α → (G → List (Cli Unit)) → Count → ℕ → Prop)
    (ε : ℕ → Count → ℕ → ℕ → ℝ≥0∞) (δ : ℕ → ℝ≥0∞) : Prop :=
  PrivateFor Γ I @ok c ε ∧ (verifiable → VerifiableFor Γ I @ok c ε o δ)

section
variable [Dict]

/-- With a random oracle. In the ideal world the others run the specification. -/
def CrowdT : Prop := ∀ m : Mode,
  let E := completeIn cx P lo hi c m
  let S := D.specL.addLeak E
  let F := tracedIn cx.s.id m D.specL
  Crowded c verifiable P.nMain (M := Rom.among S)
    (.avg mean fun O => ((F O).play D.good ((fixed O).among (F O))).on (·))
    (fun e lim A => (S.simulated (D.simL.addLeak E) e).withClients lim A true)
    (fun A cs n _ => Within A (fun _ => []) cs n) (fun q _ _ T => n.client q T) (· / 2 ^ n.e)

/-- With a quantum random oracle. The strings of the others count as superposition queries. -/
def QCrowdT (w : ℕ) (M : Reg Final.Bytes) : Prop := ∀ m : Mode,
  let E := completeIn cx P lo hi c m
  let S := D.specL.addLeak E
  let F := tracedIn cx.s.id m D.specL
  Crowded c verifiable P.nMain (M := (Qrom M).among S)
    (.avg mean fun O => ((F O).play D.good ((qfixed O M).among (F O))).on (·))
    (fun e lim A => (S.simulated (D.simL.addLeak E) e).withClients lim A true)
    (fun A cs n _ => Within A (fun _ => []) cs n)
    (fun q a _ T => n.qsessions q ((a.told c).light w) T) n.qtries
end

/-- `UnlinkTight` for the target clients, with a random oracle. -/
def CrowdUnlinkT [Dict] : Prop := ∀ m : Mode,
  let E := completeIn cx P lo hi c m
  let S := D.specL.addLeak E
  let F := tracedIn cx.s.id m D.specL
  UnlinkTight (M := Rom.among S)
    (.avg mean fun O => ((F O).play D.good ((fixed O).among (F O))).on (·))
    (fun A n _ => Within A (fun _ => []) Unlink.calls n) P.nMain c n 0

/-- `QUnlinkTight` for the target clients, with a quantum random oracle. -/
def CrowdUnlinkQ [Dict] (w : ℕ) (M : Reg Final.Bytes) : Prop := ∀ m : Mode,
  let E := completeIn cx P lo hi c m
  let S := D.specL.addLeak E
  let F := tracedIn cx.s.id m D.specL
  QUnlinkTight (M := (Qrom M).among S)
    (.avg mean fun O => ((F O).play D.good ((qfixed O M).among (F O))).on (·))
    (Within · (fun _ => []) Unlink.calls) (·.told c) P.nMain w n 0

end Sylvanite.Impl.Code
