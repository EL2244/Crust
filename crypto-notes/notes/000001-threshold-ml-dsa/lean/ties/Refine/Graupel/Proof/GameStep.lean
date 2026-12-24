import Refine.Graupel.Proof.GameStepB
import Refine.Graupel.Proof.GameStepW
/-! # The machine's step against the model's -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (O : Table')
/-- **A forwarded step.** The machine on bytes or a command, and the model on the input that the relay passes, keep
the relation and give the same reply and notes. -/
theorem step_forward (hP : Parties) (p : Secrets) (m : D.Machine) (s : State D.E) (ph : ℕ → Phase) (rd : Digest → Option Task)
    (started : ℕ → Prop) (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (x : Command types ⊕ Option Bytes)
    (x' : Command types ⊕ Input) (w : Record) (i : Party) (hw : w.run i = ph) (hd : w.ready i = rd)
    (hx : Forwarded w i started ph r x x')
    (hfile : w.file = D.file p.table) :
    Coupled (fun (a : D.Outcome) (b : (Output × List (Note types)) × State D.E) =>
      a.1 = (reply (ph r).signers b.1.1, b.1.2) ∧
      let w' := w.next i r x' b.1.1
      D.PartyRel O p a.2 b.2 (w'.run i) (w'.ready i) (update started r True)) 1 0
      ((unif Seed).map (D.step (D.X O) r x · m)) ((unif Seed).map (D.modelStep O s r x')) := by
  by_cases hB : BCase (ph r) x
  · exact D.step_forward_B O hP p m s ph rd started hr r x x' w i hw hd hB hx
  · refine D.step_forward_W O hP p m s ph rd started hr r x x' w i hw hd ?_ hx hfile
    rcases x with c | (_ | y)
    · cases c <;> simp_all [BCase, WCase]
    · exact hx.elim
    · simp only [Forwarded] at hx
      simp only [BCase] at hB; simp only [WCase]
      cases h : ph r <;> simp_all
end Deployment
end Refine.Graupel
