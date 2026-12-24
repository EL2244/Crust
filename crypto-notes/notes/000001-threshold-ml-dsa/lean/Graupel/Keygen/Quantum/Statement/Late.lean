import Graupel.Keygen.Quantum.Statement.Ideal
import Graupel.Keygen.Links.Statement.Many
/-! # Rounds 23 to 32 on real messages, against quantum adversaries

The games are those of Links.Statement.Wire and Many, on a random function in place of the secret streams, with the limits that these
files list. The adversary calls the oracles of signing, the streams of the coins and G for commitments in superposition.

*The simulator* is that of Links.Statement.Simulator, with private random functions under its tables of G. It answers a call of G
from these functions and from the points that it wrote at honest openings. Before a reply it fills its tables at the points that
the party will read, so it reads no call of the adversary.
*Terms.* Hiding and the pad as a function of the first 64 bytes cost one root, and two openings of one commitment cost an added term.
Two openings would give two honest parties two names of the group key. All these terms stand inside the sum over the sessions, where
proofs/graupel-quantum.md pays them once. Their sizes and range are those that Tosses states, at 2 ^ 64 messages (computed). In 2 ^ 64 layers the added term
passes 1 at 2 ^ 209.5 calls in superposition and the root at 2 ^ 219.1. The bound says nothing from 2 ^ 167.3 calls at d = q, and from
2 ^ 168.2 classical calls. A search among challenges (an estimate) voids a bound on forgery once sessions times depth times quantum calls near 2^225 (2^113 calls at full depth for one session). -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Finset Function Common Common.Threshold Whole Links
open MoulinUnaided (Bits)
open Program (everyChance)
open IdealKeygen (Blind Correct)
open _root_.Graupel.Keygen.Quantum.Ideal (Bound depth)
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) {loads : Table → Prop} {E : Evaluator} (F : Primitives E)

/-! ## The simulator -/
/-- The private functions: first parts and pads at corrupt parties, and whole values at honest ones. -/
inductive Cell | print (x : Digest × Party × Digest) | pad (x : Digest × Party × Digest) | base (x : Digest × Party × Digest)
abbrev Cell.Ans : Cell → Type | print _ => Digest | pad _ => Bits | base _ => Vow
def Cell.law : (c : Cell) → PMF c.Ans | print _ | pad _ | base _ => unif _
/-- G, from the private functions and the table at honest parties. -/
def look (t : Tables Λ) (x : Digest × Party × Digest) : Prog Cell Cell.Ans Vow :=
  if x.2.1 ∈ C then .ask (.print x) fun a => .ask (.pad (x.1, x.2.1, a)) fun b => .ret (a, b) else (t.com x).elim (call (Cell.base x)) pure
/-- Fills the tables at the points that a party in the session s reads for a list of commitments or of openings. -/
def fetch (s : Digest) (t : Tables Λ) : Part → Prog Cell Cell.Ans (Tables Λ)
  | .vows c => (fun y : Party → Bits => { t with
      pads := fun x => if x = (s, x.2.1, (c x.2.1).1) ∧ x.2.1 ∈ C ∧ x.2.1.val < N then some (y x.2.1) else t.pads x }) <$>
    among (fun j => j ∈ C ∧ j.val < N) fun j => call (Cell.pad (s, j, (c j).1))
  | .openings r => (fun y : Party → Vow => { t with
      prints := fun x => if x = (s, x.2.1, r x.2.1) ∧ x.2.1 ∈ C ∧ x.2.1.val < N then some (y x.2.1).1 else t.prints x
      pads := fun x => if x = (s, x.2.1, (y x.2.1).1) ∧ x.2.1 ∈ C ∧ x.2.1.val < N then some (y x.2.1).2 else t.pads x
      com := fun x => if x = (s, x.2.1, r x.2.1) ∧ x.2.1 ∉ C ∧ x.2.1.val < N then some (y x.2.1) else t.com x }) <$>
    among (·.val < N) fun j => look C t (s, j, r j)
  | _ => pure t
variable (Λ) in
/-- **The simulator.** -/
def simulator : Layer Unit (Tamper.Named (Links.Call.Ans Λ T N F) Names) (Forgery types)
    Unit (Tamper.Named (Whole.Call.Ans T N F) Names) (Forgery types) where
  σ := Desk Λ
  Z := Cell
  V := Cell.Ans
  ν := Cell.law
  first _ := (fun sealed => ((), false, Seat.blank,
    ⟨default, 0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, sealed, fun _ _ => none⟩)) <$> sample (unif _)
  host
    | .inl (.inr (.inr (.inl x))), d => (·, d) <$> (look C d.2.2 x).via fun z => .ask (.inr z) .ret
    | .inl (.inr (.inr (.inr (i, .reply p sealed tags)))), (named, s, t) => do
      let t ← (fetch N C (Λ.sid (s i).hist.1) t (p.cut N)).via fun z => .ask (.inr z) .ret
      (simulated T N C F (.inl (.inr (.inr (.inr (i, .reply p sealed tags))))) (named, s, t)).via fun y => .ask (.inl y) .ret
    | x, d => (simulated T N C F x d).via fun y => .ask (.inl y) .ret
  last f _ := pure f
def simulate (A : Links.Adversary Λ T N C loads F) : Whole.Adversary T N C loads F := (simulator Λ T N C F).run A
variable (Λ loads) in
/-- The guess of session number g among Q, with the secret streams of the other sessions private. -/
def guesser (Q g : ℕ) : Layer Unit (Tamper.Named (Among.Ans Λ T N F) Names) (Forgery types)
    Unit (Tamper.Named (Links.Call.Ans Λ T N F) Names) (Forgery types) :=
  ⟨Λ.Name × List (Λ.Name × Option (wire Λ T N C loads F).S), _, _, Tools.Secret.dist Λ, fun _ => pure ((), default, []),
    guessing Λ T N C loads F Q g, fun f _ => pure f⟩

/-! ## Terms -/
/-- What the adversary gains, with the calls of oracles that M messages and the verdict make. -/
def gains (q d h M : ℕ) : Gains := .quantum q d (h + 9216 * M + 4)
/-- Hiding, and the pad as a function of the first part. -/
def root (q d h M : ℕ) : ℝ := (gains q d h M).hideX 1 0 (1 / 2 ^ 512) + smallRange q d (h + 9216 * M + 4) (2 ^ 512)
/-- Guessed tags, hiding and a second opening. -/
def extra (q d h M : ℕ) : ℝ := let v := gains q d h M
  128 * M / 2 ^ 256 + v.hideE 1 0 (1 / 2 ^ 512) + v.collide 1 (256 * M) (1 / 2 ^ 512)

/-! ## Claims -/
variable {T N F} in
/-- The calls in superposition in the game with one session. -/
def mark (x : Links.Call Λ T N F ⊕ Names) : Bool := Links.isOracle x || isHash x
/-- **On a random function, a forger on real messages is a forger on ideal channels.** -/
def OnRandom : Prop := ∀ Λ T N C loads (E : Evaluator) (F : Primitives E) (A : Links.Adversary Λ T N C loads F) (q d h M : ℕ),
  T ≤ N → N ≤ 128 → Acts mark q d h A → Sends mark A M →
  Near ((wire Λ T N C loads F).chance N C A) (Whole.forge T N C loads F (simulate T N C F A)) (root q d h M) (extra q d h M)
variable {T N F} in
/-- The calls in superposition in the game with many sessions, and its moves. Names of sessions are neither. -/
def shared : Among Λ T N F ⊕ Names → Bool | .inl (.pub _) => true | _ => false
variable {T N F} in
def moves : Among Λ T N F ⊕ Names → Bool | .inl (.within ..) | .inr _ => true | _ => false
variable {T N C F} in
/-- The sum over the guesses of the session, for a bound b over ideal channels. -/
def summed {Q : ℕ} (b : Bound) (ε : ℝ) (A : (many Λ T N C loads F Q).Adversary) (q d h M : ℕ) : ℝ := let k := h + 8960 * M
  ∑ g ∈ range Q, (√(b T N C loads F ε (simulate T N C F (atRun g A)) (depth q d (k + 3 * M) M) + extra q d k M) + root q d k M) ^ 2
/-- **Many sessions over the ideal engine**, for each bound that holds on ideal channels. -/
def Many : Prop := ∀ b, Ideal.Holds b → ∀ Λ T N C loads (E : Evaluator) (F : Primitives E) Q (ε : ℝ) (A : (many Λ T N C loads F Q).Adversary)
  (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Blind E → Correct E ε → Acts shared q d h A → Law.Calls moves (A ()) M →
  everyChance (many Λ T N C loads F Q) N C A ≤ summed b ε A q d h M
/-- **Both games answer a call in superposition by one call of a random oracle and keep their state, and both reductions pass calls.** A
routine of the simulator passes one call on or makes two private calls at most. -/
def Named : Prop := ∀ Λ T N C loads (E : Evaluator) (F : Primitives E),
  Program.Quantum.Answers (wire Λ T N C loads F) (fun x => mark (.inl x)) ∧
  (Passes (simulator Λ T N C F) mark (Whole.isOracle T N F) 2 259 1 ∧ (simulator Λ T N C F).Profile mark (Whole.isOracle T N F) (max · 2)) ∧
  ∀ Q, Program.Quantum.Answers (many Λ T N C loads F Q) (fun x => shared (.inl x)) ∧
    ∀ g, Is (guesser Λ T N C loads F Q g) (atRun (C := C) (loads := loads) (Q := Q) g) shared mark 0 9345 1
/-- At 2 ^ 128 calls in 2 ^ 64 layers, 2 ^ 90 classical calls and 2 ^ 64 messages. -/
def Figure : Prop := ∀ q d h M : ℕ, q ≤ 2 ^ 128 → d ≤ 2 ^ 64 → h ≤ 2 ^ 90 → M ≤ 2 ^ 64 →
  root q d h M ≤ 1 / 2 ^ 91 ∧ extra q d h M ≤ 1 / 2 ^ 162
end Graupel.Keygen.Quantum.Late
