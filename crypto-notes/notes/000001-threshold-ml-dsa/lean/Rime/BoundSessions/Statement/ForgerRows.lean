import Rime.BoundSessions.Statement.Identity
import Rime.Proof.Costs.AskSpec
import Rime.Proof.LateKeys.Base
/-! # Bound sessions: the hedged forgers and the late distinguisher, as programs with counts

These clauses give the identity terms of the quantum bounds their meaning on each face, and they count the calls of
two problems' own oracles. Counts of the reductions' own calls by kinds of move and of calls of F are not claimed for
this option. -/
open Rime.BoundSessions.Identity
noncomputable section
namespace Rime.BoundSessions.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen Rime.BoundSessions.Identity
/-- The signer with bound sessions meets the premise of the step and of the rows, at each row. -/
def Fitted : Prop := EachMasked fun ρ W C' ld _ => Keygen.Fit (signer ρ W) C' ld (Share.work ρ)
/-- Both forgers behind toTyped as quantum programs, for both readings of the streams. -/
def ByteRows : Prop := ∀ G (T : Signer G) C' ld w i d (C : Whole.Coding T) whole, Keygen.Fit T C' ld w →
  let F := (toRedraw T).comp ((toSigner G.W.identity i).comp (strip G.W.identity d)); let B := Whole.toTyped C whole; let R := Whole.toRec T
  Solver (B.comp F) Whole.Ask.isOra (fun _ => false) (fun A => forger T i d (B.run A)) (fun _ => ((), (), (), ())) (fun _ => True)
    (Whole.weight whole 1) (2 * work G w) False ∧
  Solver (B.comp (R.comp F)) Whole.Ask.isOra (fun _ => false) (fun A => forger T i d (R.run (B.run A)))
    (fun _ => ((), (), (), (), ())) (fun _ => True) (Whole.weight whole 1) (4 * work G w) False
/-- On each face, take an adversary with N moves that some gains bound. Each of the two forgers of a key asks for at most
six more than N signatures. -/
def Requests : Prop := EachMasked fun ρ W _ _ _ => ∀ i d (v : Gains) N,
  let P (B : Attacker (signer ρ W)) := ∀ vk, Law.Calls (fun _ => true) (forger _ i d B vk) (N + 6) ∧
    Law.Calls (fun _ => true) (forger _ i d ((Whole.toRec _).run B) vk) (N + 6)
  (∀ A, v.Bounds Sum.isLeft A → Sends Sum.isLeft A N → P (fromTyped A)) ∧ ∀ C : Whole.Coding (signer ρ W),
    (∀ whole A, v.Bounds Sum.isLeft A → Sends Sum.isLeft A N → P (fromBytes (C := C) (whole := whole) A)) ∧
    ∀ A, v.Bounds Sum.isLeft A → Sends Sum.isLeft A N → P ((Wide.toMat _).run (fromBoth (C := C) A))
/-- The step to EUF-CMA, its premise at this signer, the rows of the forgers on typed oracles, on bytes and on both
functions, and their counts. -/
def Forgers : Prop := Identity.Hop ∧ Fitted ∧ Identity.Row ∧ ByteRows ∧ Rows ∧ Requests
end Rime.BoundSessions.Model.Identity
namespace Rime.BoundSessions.Costs
open Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen
/-- The distinguisher that draws keys late makes at most 2 (N - 1) decapsulations under the problem's key for N parties,
whatever program it runs. -/
def DecapsLate : Prop := ∀ G (T : Signer G) c C' ld r j i, Costs.Within
  (fun A => (Tool.Hyb.toPairLate G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T r).run A))) (2 * (G.n - 1))
end Rime.BoundSessions.Costs
