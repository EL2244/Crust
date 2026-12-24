import Rime.Estimates.Repair.Proof.Costs.AskSpec
import Rime.Estimates.Repair.Proof.ExpandA.Spec
import Rime.Proof.LateKeys.Base
/-! # Keys from seeds and repair: the distinguisher of ML-KEM-1024 that draws keys late

The exact bounds name a distinguisher for the keys of key generation that draws one seed for each run, up to the cap
Q_run, in its first step. The one below draws each seed when a call first reads it, and has the same advantage. -/
noncomputable section
namespace Rime.Estimates.Repair.LateKeys
open Rime.Estimates.Bound (Solver Asks Flat)
open Rime.Estimates.Costs (Within)
open Classical Function Shared.Games Common Rime.Estimates.Repair.Keygen Rime.Tool.Hyb
variable [Caps] {G : Setting}
/-- The distinguisher for the counted run r. It puts its challenge in place of the encapsulation number j, if that one is
under the key of the run i. -/
def distinguisher (T : Signer G) (c : Win) (C' : PieceSet G) (ld : Party G) (r j : ℕ) (i : Fin G.W.qRun) (A : Attacker T) :=
  (toPairLate G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T r).run A))
/-- It has the advantage of the distinguisher that the exact bounds name. -/
def Tie : Prop := ∀ G (T : Signer G) c C' ld r j i (A : Attacker T), cca G.W.kem (distinguisher T c C' ld r j i A) =
  cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T r).run A)))
/-- On typed oracles it runs as a quantum program around the adversary, with one call for each query and at most 2 n + 1
calls of its own for each move, where n bounds the calls of the layers above. The second part bounds its
decapsulations by the moves. -/
def Row (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let U₀ := Still.Keygen.upper C' ld T r; let n := work G w * (work G w + 2)
  ∀ c j i, Solver (((Moves.toStill T).comp (U₀.comp (toKem T c C' ld))).comp (toPairLate G.W.kem (G.n ^ 2) j i)) Call.isOra
      (fun _ => false) (distinguisher T c C' ld r j i) (fun _ => ((), ())) (fun _ => True) 1 (2 * n + 1) False ∧
    Asks (distinguisher T c C' ld r j i) Call.isOra fun N => n * (N + 2) + 2
/-- The same with SHAKE128 under ExpandA, at two calls for each query and 4 n + 3 calls for each move. -/
def WideRow (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let D := Wide.toMat T; let U₀ := Still.Keygen.upper C' ld T r; let n := work G w * (work G w + 2)
  ∀ c j i, Solver (D.comp (((Moves.toStill T).comp (U₀.comp (toKem T c C' ld))).comp (toPairLate G.W.kem (G.n ^ 2) j i))) Wide.mark
    (fun _ => false) (fun A => distinguisher T c C' ld r j i (D.run A)) (fun _ => ((), (), ())) (fun _ => True) 2 (4 * n + 3) False
/-- Both rows, at each row of parameters and for each run. -/
def Rows : Prop := Bound.EachFlags fun ρ W C' ld _ => ∀ r,
  Row (Masked.signer ρ W) (Rest.Share.work ρ) C' ld r ∧ WideRow (Masked.signer ρ W) (Rest.Share.work ρ) C' ld r
/-- It decapsulates at most 2 (N - 1) times under the problem's key, whatever the adversary does. -/
def Decaps : Prop := ∀ G (T : Signer G) c C' ld r j i, Within (distinguisher T c C' ld r j i) (fun _ => true) (2 * (G.n - 1))
/-- Its private table of seeds has uniform entries. -/
def Flats : Prop := ∀ (K : Kem) (n c j : ℕ) (i : Fin n), Flat (toPairLate K c j i).ν
/-- The tie, the rows, the count and the table. -/
def Claims : Prop := Tie ∧ Rows ∧ Decaps ∧ Flats
end Rime.Estimates.Repair.LateKeys
