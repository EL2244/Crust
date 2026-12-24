import Rime.BoundSessions.Proof.Sessions.ForgeRowSpec
import Rime.BoundSessions.Proof.Sessions.Row
import Rime.Proof.End.Faces.Top
open Common.Hop
noncomputable section
namespace Rime.BoundSessions
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.End
open Rime.Bound hiding Four
variable {ρ : Rime.Row} {W : World ρ.n} {I Q α T I' Q' α' U : Type} {R : Q → Type} {R' : Q' → Type}
  {C' : PieceSet (Masked.setting ρ W)} {x : Choice}
  {D : Layer I R α (Dealt.Input (Masked.setting ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output} {o : Q → Bool} {d₁ : D.σ → T}
  {f₁ : T → Prop} {w₁ n : ℕ} (led : Led) (hK : 1 ≤ ρ.K)
  (hD : ShapedAbove D o Dealt.Call.isOra d₁ f₁ (max · (width (Masked.setting ρ W))) w₁ 1 (width (Masked.setting ρ W)) True)
  (hn : w₁ * 2 + 2 * below ρ x ≤ n)
include led hK hD hn
theorem made_chain {Y : Layer In Hash (Bytes × Sig) I' R' α'} {o' : Q' → Bool} {dY : Y.σ → U} {fY cY wY}
    (hY : Shaped Y (fun _ => true) o' dY fY cY wY (width (Masked.setting ρ W)) True) (two : cY 1 = 2) (five : wY ≤ 5) :
    Shaped (D.comp ((loosen ρ W).comp ((Share.toSums C').comp ((Core.Many.toIdeal C').comp
      ((Core.toMu (Core.Many.frame ρ W x.tries)).comp Y))))) o o'
      (fun s => (d₁ s.1, (), s.2.2.1.cells, (), (s.2.2.2.2.1.g, s.2.2.2.2.1.set), dY s.2.2.2.2.2))
      (fun d => f₁ d.1 ∧ Bound.Cells W.qC d.2.2.1 ∧ Written (Core.Many.frame ρ W x.tries).na d.2.2.2.2.1 ∧ fY d.2.2.2.2.2)
      (fun k => max (max (cY k) 2) (width (Masked.setting ρ W))) n (width (Masked.setting ρ W)) True := by
  have hj := two_le_width (Masked.setting ρ W); have k : 1 ≤ width (Masked.setting ρ W) := by omega
  have t := (Shaped.comp' tools lasts k (adds_mu (Core.Many.frame ρ W x.tries) hj) hY).mono (w' := 32 * (x.tries + 1) + 5)
    (fits' := fun d => Written (Core.Many.frame ρ W x.tries).na d.1 ∧ fY d.2)
    (by rw [two, show max 1 2 = 2 from rfl]; simp only [Core.Many.frame]; omega) fun _ d => d
  refine (Shaped.comp' tools lasts k hD (.comp' tools lasts k (led ρ W _ True k) (.comp' tools lasts k
    (leads_sums C' hj True) (.comp' tools lasts k (leads_many C' hj True) t)))).mono (le_trans (le_of_eq ?_) hn)
    fun _ d => ⟨d.1, d.2.2.1, d.2.2.2.2⟩
  simp only [below, id, two, max_self, max_eq_right hK, show max 1 2 = 2 from rfl]; ring
theorem four_of {P P' : OnRow I R α} (h : FromShape o (width (Masked.setting ρ W)) n 2 @P)
    (h' : FromShape o (width (Masked.setting ρ W)) n 1 @P') : Recorded C' x D d₁ f₁ @P @P' := by
  have c {A B C D E F G H J : Type} {R : B → Type} {R' : E → Type} {R'' : H → Type} := tools.composes A B C D E F G H J R R' R''
  have hj := two_le_width (Masked.setting ρ W)
  have hk : max (max 2 2) (width (Masked.setting ρ W)) = width (Masked.setting ρ W) := by omega
  have few : max (max (2 * (width (Masked.setting ρ W) + 1)) 2) (width (Masked.setting ρ W)) < (2 + 1) * (width (Masked.setting ρ W) + 1) := by
    omega
  have none : max (max 2 2) (width (Masked.setting ρ W)) < (1 + 1) * (width (Masked.setting ρ W) + 1) := by omega
  refine ⟨h _ _ _ _ _ _ (made_chain led hK hD hn (adds_renamer hj) rfl (by omega)) hk few fun A => ?_,
    h _ _ _ _ _ _ (made_chain led hK hD hn (adds_fill hj) rfl le_rfl) hk few fun A => ?_,
    h' _ _ _ _ _ _ (made_chain led hK hD hn (adds_judge hj) rfl le_rfl) hk none fun A => ?_,
    h' _ _ _ _ _ _ (made_chain led hK hD hn (adds_hide hj) rfl le_rfl) hk none fun A => ?_⟩
  · rw [c, c, c]; refine .trans ?_ ((c ..).trans (c ..)).symm; rw [run_renamer]; rfl
  · rw [c, c, c]; refine .trans ?_ ((c ..).trans (c ..)).symm; rw [c, run_filling, run_renamer]; rfl
  · rw [c, c, c]; refine .trans ?_ ((c ..).trans (c ..)).symm; rw [c, run_judging, run_renamer]; rfl
  · rw [c, c, c]; refine .trans ?_ ((c ..).trans (c ..)).symm; rw [c, c, run_judging, run_filling, run_renamer]; rfl
theorem usual : Recorded C' x D d₁ f₁ (fun X o' G d f => SolverAt 2 X o o' G d f (width (Masked.setting ρ W)) n)
    fun X o' G d f => Solver X o o' G d f (width (Masked.setting ρ W)) n True :=
  have hj := two_le_width (Masked.setting ρ W)
  four_of led hK hD hn (fun _ _ _ _ _ _ m e l g => m.solverAt tools 2 g e hj l)
    fun _ _ _ _ _ _ m e l g => (weights _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1.1 (m.solverAt tools 1 g e hj l)
end Rime.BoundSessions
