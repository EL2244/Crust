import Rime.Model.FewerAttempts
import Rime.Proof.Bound.Statement.Rows
import Rime.Proof.End.Shape
open Common.Hop
noncomputable section
namespace Rime.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.End
def RowsForge {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice) (r : ℕ) : Prop :=
  let T := Masked.signer ρ W; let w := Share.work ρ; let F := Core.Many.frame ρ W x.tries; let k := width (Masked.setting ρ W)
  let D := toDealt T C' ld r; let L := Share.toSums C'; let J := Core.Many.toIdeal C'; let M := Core.toMu F
  let E (A : Attacker T) : KeyOnly := rename (M.run (J.run (L.run (D.run A))))
  let n := atop (Masked.setting ρ W) w 2 (2 * w + 3 * ((ρ.K + 1) * (32 * (x.tries + 1) + 5)))
  Solver (D.comp (L.comp (J.comp (M.comp renamer)))) Call.isOra (fun _ => true) E
    (fun s => (s.1.2.1.data, s.2.1.cells, (), (s.2.2.2.1.g, s.2.2.2.1.set), s.2.2.2.2))
    (fun d => d.1.Fits ld ∧ Cells W.qC d.2.1 ∧ Written F.na d.2.2.2.1 ∧ d.2.2.2.2.length ≤ 64) k n False ∧
  Solver (D.comp (L.comp (J.comp (M.comp (renamer.comp filling))))) Call.isOra (fun _ => true) (fun A => fillLow (E A))
    (fun s => (s.1.2.1.data, s.2.1.cells, (), (s.2.2.2.1.g, s.2.2.2.1.set), s.2.2.2.2.1, ()))
    (fun d => d.1.Fits ld ∧ Cells W.qC d.2.1 ∧ Written F.na d.2.2.2.1 ∧ d.2.2.2.2.1.length ≤ 64) k n False ∧
  Solver (D.comp (L.comp (J.comp (M.comp (renamer.comp (judging id)))))) Call.isOra (fun _ => false) (fun A => judge id (E A))
    (fun s => (s.1.2.1.data, s.2.1.cells, (), (s.2.2.2.1.g, s.2.2.2.1.set), s.2.2.2.2.1, ()))
    (fun d => d.1.Fits ld ∧ Cells W.qC d.2.1 ∧ Written F.na d.2.2.2.1 ∧ d.2.2.2.2.1.length ≤ 64) k n False ∧
  Solver (D.comp (L.comp (J.comp (M.comp (renamer.comp (filling.comp (judging shownHigh))))))) Call.isOra (fun _ => false)
    (fun A => judge shownHigh (fillLow (E A)))
    (fun s => (s.1.2.1.data, s.2.1.cells, (), (s.2.2.2.1.g, s.2.2.2.1.set), s.2.2.2.2.1, (), ()))
    (fun d => d.1.Fits ld ∧ Cells W.qC d.2.1 ∧ Written F.na d.2.2.2.1 ∧ d.2.2.2.2.1.length ≤ 64) k n False
def ForgeRows : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) C' ld x, Fit C' ld → ∀ r, RowsForge (W := W) C' ld x r
end Rime.Bound
