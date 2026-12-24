import Rime.Mldsa87.Proof.GainsLooksSpec
import Rime.Mldsa87.Proof.KeyGeneration.Spec
import Rime.Mldsa87.Stamped.Statement.Rows
/-! # The stamped form: the bound on forgery in the inner game

The game is that of Rime.Mldsa87.Model.Protocol with the signer of Rime.Mldsa87.Model.StampedSigning, on typed points.
Their headers say what it models and leaves out. The claims bound the released win (four) and the weak win (zero), and not the strong win. They hold for each
row that passes the test Fine and has K
≤ m, with any cap on the length of messages, for each gadget, each opening sampler that meets Ok and each choice of
widths that fits the row (Widths).

Bound holds for each program that sends at most N messages and gains no more than v and g from its oracle calls.
Counted puts in the gains of a classical program with q calls. Quantum puts in those of a quantum adversary with q
quantum calls in d layers and h classical calls, whose chance is that of its shadow, the classical program that
simulates it exactly. The right side (terms) is built from advantages of named programs against the identity scheme,
ML-KEM-1024, F, MLWE and SelfTargetMSIS, and from terms in the gains. Four terms are defined and not bounded here: the
distances far and farSum of the opening sampler from its laws, the mass lost of the cells that it does not serve, and
passRate. The corrupt set, the party h and the set C' of T - 1 parties are fixed first, and each run of h adds one
term to the sum.

No program here gives the opening sampler, so a lattice term speaks of a feasible solver only once a feasible sampler
is named. That the rows cover every term is not proved. -/
noncomputable section
namespace Rime.Mldsa87.Bound
open Classical Finset Shared.Games Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped
/-- A claim for each row that passes Fine and has K ≤ m, each world, set C' and dealer ld that meet Fit, and each free
choice that meets Ok. -/
def Each (P : ∀ (ρ : Row) (W : World ρ.n) (Cn : Type) [Fintype Cn] [Nonempty Cn], PieceSet (setting ρ W) → Fin ρ.n → Choice ρ Cn → Prop) :
    Prop := ∀ (ρ : Row) (W : World ρ.n) (Cn : Type) [Fintype Cn] [Nonempty Cn] C' ld x, ρ.Fine → ρ.K ≤ ρ.m → Fit C' ld → x.Ok →
    P ρ W Cn C' ld x
/-- The released and the weak win are at most terms, if the free number s covers the growth on marks. -/
def Under {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (x : Choice ρ Cn)
    (A : Attacker (signer ρ W)) (v : Gains) (g : More) (N : ℕ) : Prop := growth W g N ≤ 8 * x.s ^ 2 →
  (four ρ W).chance A ≤ terms solvers C' x ld A v g N ∧ (zero ρ W).chance A ≤ terms solvers C' x ld A v g N
/-- The bound for any gains that the adversary meets. -/
def Bound : Prop := Each fun _ _ _ _ _ C' ld x => ∀ A v g N, Pos v → v.Plus → v.Bounds Call.isOra A → g.Bounds Call.isOra A →
  g.Marks Call.isOra A → Sends Call.isOra A N → Under C' ld x A v g N
/-- The bound for a classical adversary with at most q oracle calls. -/
def Counted : Prop := Each fun _ _ _ _ _ C' ld x => ∀ A q N, (∀ i, Law.Calls Call.isOra (A i) q) → Sends Call.isOra A N →
  Under C' ld x A (Gains.counted q) (.counted q) N
/-- A quantum adversary of the inner game, which gets the honest identity keys. -/
abbrev Foe {G : Setting} (T : Signer G) := Quantum.Attacker (Party G → Option G.W.identity.VK) (Call T) Call.Reply (Forgery G)
/-- The bound for a quantum adversary with q quantum calls in d layers and h classical calls. -/
def Quantum : Prop := Each fun _ _ _ _ _ C' ld x => ∀ (A : Foe _) q d h N, A.Caps Call.isOra 1 q d h → Sends Call.isOra A.shadow N →
  Under C' ld x A.shadow (looks q d h) (.looks q d h) N
/-- Both games answer an oracle call by one call of a random oracle at the same point, with no draw and no change of
state. -/
def Host : Prop := ∀ (ρ : Row) (W : World ρ.n) z s,
  (four ρ W).host (.ora z) s = .ask (.inr z) (fun r => .ret (r, s)) ∧ (zero ρ W).host = (four ρ W).host
/-- P holds of the four solvers of MLWE that the bound names in the step to the gadget (toCols, toNever, toMates and
toMarks). Each comes with the part of its state that holds the matrix and the cast of its first step. -/
def Named {ρ : Row} {Cn : Type} [Fintype Cn] [Nonempty Cn] (n : ℕ) (x : Choice ρ Cn)
    (P : (E : Layer Mat (Tokens.Call.Reply (ρ := ρ) (n := n)) Bool (Mat × Vec 8 Fq) Nothing Bool) →
      (E.σ → Mat × Tokens.Cast ρ n) → Prop) : Prop :=
  P (Tokens.toCols n x.O) Prod.fst ∧ P (Tokens.toNever n x.O) Prod.fst ∧ (∀ b, P (Tokens.toMates n x.O x.w b) Prod.fst) ∧
  P (Tokens.toMarks n x.O x.w (rates x.s x.A x.M)) Prod.fst
/-- The rows of these four solvers in run r. A row counts calls alone. It does not price the first step, which draws a
role for each commitment, or the opening sampler. -/
def RowsNamed {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n)
    (x : Choice ρ Cn) (r : ℕ) : Prop := let D := toDealt (signer ρ W) C' ld r; let L := Share.toBox C'; let J := Box.toTokens C'
  Named W.qC x fun E cast => Hop.Solver (D.comp (L.comp (J.comp E))) Call.isOra (fun _ => false)
    (fun A => E.run (J.run (L.run (D.run A))))
    (fun s => (s.1.2.1.data, s.2.1.book, fun tk => (s.2.2.1.book.slots tk).isSome, cast s.2.2.2))
    (fun d => d.1.Fits ld ∧ d.2.1.Small) (keyed W 3)
    (atop (setting ρ W) (signerWork ρ) 3 (2 * Share.work ρ + 28 * ρ.K + 32)) False
/-- Each named solver of run r as a quantum program around the adversary. The rows count calls alone. -/
def Rows : Prop := Each fun ρ W _ _ _ C' ld x => ∀ r,
  RowsKey (signer ρ W) (signerWork ρ) C' ld r ∧ RowsNamed C' ld x r ∧ RowsEnd C' ld x.O r
/-- The counts of identity signatures, decapsulations and calls of F by the messages, and the uniform laws of the solvers'
private tables. -/
def Sides : Prop := Each fun ρ W _ _ _ C' ld x => ∀ r,
  AsksKey (signer ρ W) (signerWork ρ) C' ld r ∧ FlatKey (signer ρ W) C' ld r ∧ FlatRest C' x.O
/-- The weights of the rates of marks sum to at most 24.33 L s², for L = ln(1/A) + 1. Their error is 21.7 s² A plus a
price for the grid, which falls as M grows. -/
def Weights : Prop := Each fun _ _ _ _ _ _ _ x => let r := rates x.s x.A x.M; let L := Real.log (1 / x.A) + 1
  r.total ≤ 24.33 * L * x.s ^ 2 ∧
  r.err = 21.7 * x.s ^ 2 * x.A + 24.33 * L * 96 * x.s ^ 4 * Real.exp ((L + 3) / 3) / (x.M + 1)
/-- The claims of this module, with Unrolled. -/
def Claims : Prop := Bound ∧ Counted ∧ Quantum ∧ Host ∧ Rows ∧ Unrolled ∧ Sides ∧ Weights
end Rime.Mldsa87.Bound
