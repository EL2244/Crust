import Rime.Mldsa87.Masked.Statement.Solvers
import Rime.Mldsa87.Model.FewerAttempts
/-! # The masked form at ML-DSA-87: the solvers at the end by key-only forgery, as quantum programs

This end has four solvers in each run r of key generation, around an adversary of the inner game on typed oracles: the
forger that sees all of t, the forger under the standard's public key, and the two distinguishers of MLWE that judge
them. The row of a solver says that it is a quantum program with counted calls, by Solver of
Rime.Mldsa87.Masked.Statement.Solvers. The rows count calls and no gates. They do not name the layer, its data or a
cap on the data, and they lack the clause of Solver on the usual model, with 2 k - 1 calls for a quantum call. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Function Shared.Games Common Rime.Mldsa87.Keygen
/-- The program F is the run of some layer that meets Solver, with k calls for a call of the adversary and n calls of its
own for a message. The claim does not name the layer, its data or the test on the data, so it puts no cap on the data. -/
def Solved {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (o : Q → Bool) (o' : Q' → Bool)
    (F : (I → Prog Q R α) → I' → Prog Q' R' α') (k n : ℕ) : Prop :=
  ∃ (L : Layer I R α I' R' α') (T : Type) (data : L.σ → T) (fits : T → Prop), Solver L o o' F data fits k n False
/-- The four rows in run r. Each solver makes at most width calls for a call, which is the larger of 2 and the number of
corrupt parties plus 1. -/
def RowsForge {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice) (r : ℕ) : Prop :=
  let T := Masked.signer ρ W; let w := Share.work ρ; let F := Core.Many.frame ρ W x.tries; let k := width (Masked.setting ρ W)
  let E (A : Attacker T) : KeyOnly :=
    rename ((Core.toMu F).run ((Core.Many.toIdeal C').run ((Share.toSums C').run ((toDealt T C' ld r).run A))))
  let n := atop (Masked.setting ρ W) w 2 (2 * w + 3 * ((ρ.K + 1) * (32 * (x.tries + 1) + 5)))
  Solved Call.isOra (fun _ => true) E k n ∧ Solved Call.isOra (fun _ => true) (fun A => fillLow (E A)) k n ∧
  Solved Call.isOra (fun _ => false) (fun A => judge id (E A)) k n ∧
  Solved Call.isOra (fun _ => false) (fun A => judge shownHigh (fillLow (E A))) k n
/-- The four rows hold at each row of parameters, with its own K or fewer attempts, and for each world, set C' with its
dealer, choice and run, under Fit. -/
def ForgeRows : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) C' ld x, Fit C' ld → ∀ r, RowsForge (W := W) C' ld x r
end Rime.Mldsa87.MaskedForm.Bound
