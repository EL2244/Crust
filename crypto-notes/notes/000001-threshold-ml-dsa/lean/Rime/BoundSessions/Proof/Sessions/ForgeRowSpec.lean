import Rime.BoundSessions.Proof.Sessions.Spec
import Rime.Proof.End.Faces.Spec
open Rime.Bound
noncomputable section
namespace Rime.BoundSessions
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.End
open Rime.Bound (Choice OnRow SolverAt Written atop)
open Common.Hop (Solver)
variable {ρ : Row} {W : World ρ.n} {I Q α T : Type} {R : Q → Type}
def Recorded (C' : PieceSet (Masked.setting ρ W)) (x : Choice)
    (D : Layer I R α (Dealt.Input (Masked.setting ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output) (d₁ : D.σ → T) (f₁ : T → Prop)
    (P P' : OnRow I R α) : Prop :=
  let F := Core.Many.frame ρ W x.tries; let X := loosen ρ W; let L := Share.toSums C'; let J := Core.Many.toIdeal C'
  let M := Core.toMu F; let E (A : I → Prog Q R α) : KeyOnly := rename (M.run (J.run (L.run (X.run (D.run A)))))
  P (D.comp (X.comp (L.comp (J.comp (M.comp renamer))))) (fun _ => true) E
    (fun s => (d₁ s.1, (), s.2.2.1.cells, (), (s.2.2.2.2.1.g, s.2.2.2.2.1.set), s.2.2.2.2.2))
    (fun d => f₁ d.1 ∧ Bound.Cells W.qC d.2.2.1 ∧ Written F.na d.2.2.2.2.1 ∧ d.2.2.2.2.2.length ≤ 64) ∧
  P (D.comp (X.comp (L.comp (J.comp (M.comp (renamer.comp filling)))))) (fun _ => true) (fun A => fillLow (E A))
    (fun s => (d₁ s.1, (), s.2.2.1.cells, (), (s.2.2.2.2.1.g, s.2.2.2.2.1.set), s.2.2.2.2.2.1, ()))
    (fun d => f₁ d.1 ∧ Bound.Cells W.qC d.2.2.1 ∧ Written F.na d.2.2.2.2.1 ∧ d.2.2.2.2.2.1.length ≤ 64) ∧
  P' (D.comp (X.comp (L.comp (J.comp (M.comp (renamer.comp (judging id))))))) (fun _ => false) (fun A => judge id (E A))
    (fun s => (d₁ s.1, (), s.2.2.1.cells, (), (s.2.2.2.2.1.g, s.2.2.2.2.1.set), s.2.2.2.2.2.1, ()))
    (fun d => f₁ d.1 ∧ Bound.Cells W.qC d.2.2.1 ∧ Written F.na d.2.2.2.2.1 ∧ d.2.2.2.2.2.1.length ≤ 64) ∧
  P' (D.comp (X.comp (L.comp (J.comp (M.comp (renamer.comp (filling.comp (judging shownHigh)))))))) (fun _ => false)
    (fun A => judge shownHigh (fillLow (E A)))
    (fun s => (d₁ s.1, (), s.2.2.1.cells, (), (s.2.2.2.2.1.g, s.2.2.2.2.1.set), s.2.2.2.2.2.1, (), ()))
    (fun d => f₁ d.1 ∧ Bound.Cells W.qC d.2.2.1 ∧ Written F.na d.2.2.2.2.1 ∧ d.2.2.2.2.2.1.length ≤ 64)
def below (ρ : Row) (x : Choice) : ℕ := 2 * (4 * ρ.n + (2 * Share.work ρ + 3 * ((ρ.K + 1) * (32 * (x.tries + 1) + 5))))
end Rime.BoundSessions
