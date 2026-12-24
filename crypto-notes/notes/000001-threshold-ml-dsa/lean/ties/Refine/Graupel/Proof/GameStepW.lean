import Refine.Graupel.Proof.GameStepW1
import Refine.Graupel.Proof.GameStepW3
/-! # The machine's step against the model's: signing -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (O : Table')
/-- Requests, and messages in the phases of a signing session. -/
def WCase (ph : Phase) : Command types ⊕ Option Bytes → Prop
  | .inl (.sign _) => True
  | .inl _ => False
  | .inr _ => match ph with | .requested .. | .told .. => True | _ => False
/-- The forwarded steps of WCase. -/
theorem step_forward_W (hP : Parties) (p : Secrets) (m : D.Machine) (s : State D.E) (ph : ℕ → Phase) (rd : Digest → Option Task)
    (started : ℕ → Prop) (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (x : Command types ⊕ Option Bytes)
    (x' : Command types ⊕ Input) (w : Record) (i : Party) (hw : w.run i = ph) (hd : w.ready i = rd)
    (hcase : WCase (ph r) x) (hx : Forwarded w i started ph r x x')
    (hfile : w.file = D.file p.table) :
    Coupled (fun (a : D.Outcome) (b : (Output × List (Note types)) × State D.E) =>
      a.1 = (reply (ph r).signers b.1.1, b.1.2) ∧
      let w' := w.next i r x' b.1.1
      D.PartyRel O p a.2 b.2 (w'.run i) (w'.ready i) (update started r True)) 1 0
      ((unif Seed).map (D.step (D.X O) r x · m)) ((unif Seed).map (D.modelStep O s r x')) := by
  refine Coupled.map ((Coupled.refl _).mono (fun seed _ e => e ▸ ?_) le_rfl le_rfl)
  rcases x with c | (_ | y)
  · obtain ⟨hn, rfl⟩ := hx
    cases c with
    | sign q => exact GameStepW1.w1 O hP hr r w i hw hd hn q seed hfile
    | _ => exact hcase.elim
  · exact hx.elim
  · obtain ⟨-, hy, rfl⟩ := hx
    cases e : ph r with
    | requested t rid I => exact e ▸ GameStepW2.w2 O hP hr r w i hw hd t rid I e y hy seed
    | told t rid I => exact e ▸ GameStepW3.w3 O hP hr r w i hw hd t rid I e y hy seed
    | _ => simp [WCase, e] at hcase
end Deployment
end Refine.Graupel
