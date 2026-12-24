import Graupel.Moves.Quantum.Statement.Solvers
import Graupel.Moves.Quantum.Witness.SizeSpec
import Graupel.Moves.Witness.LimitSpec
/-! # Across resharing under adaptive corruption, with calls in superposition: witnesses and controls

Each classical adversary of the game has two quantum forms with the same chance at each count, so the witnesses and controls
of the classical game hold here. The first form makes no call in superposition. The second one ends with a call of the PRF
in superposition, under a key that the last corruption showed. The premises of the bounds can be met together by this form
of a thief that moves the key. With no move no request is allowed, so there is no term on ML-KEM, all advantages of this
thief are 0 and its limit lies near the floor of the bound. SealedSpec gives its limit after one move, where the terms on
IND-CCA have slots. ShownSpec and ListenSpec take a KEM whose capsule shows its key. The chance that the keys pass is near 1
for some choice and change, by Met of the classical witnesses.

The call in superposition comes after all other moves, and the program measures nothing. No control shows that the terms in
depth times calls are needed in this game, and no witness tests the counts of the solvers. The figures for the evaluator's
error and for the rates of the KEM are those of SizeSpec. -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Moves.Control
open Graupel.Adaptive.After (Drift Caller)
open Graupel.Adaptive.After.Control (passes)
open Graupel.Reshare.AfterKeygen.Control (offsets)
open Graupel.Reshare.Control (Opened)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) {S : Source}

/-! ## Programs -/
/-- A classical adversary as a quantum program with no register for calls. -/
def classical (A : Adversary F S) : QuantumAdversary F S :=
  ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun y => Quantum.after (A y) .ret⟩
/-- The party that fell last, with the key that it stores for party j. -/
def seen (j : Party) : (x : Call F S) → Replies F S x → Party × Key → Party × Key
  | .inl (.inl (.corrupt s)), some h, _ => (s.2, h.1.2.held j)
  | _, _, k => k
/-- The run of p that notes them, where k stands until a fall. -/
abbrev spy {α : Type} (j : Party) (p : Prog (Call F S) (Replies F S) α) (k : Party × Key) : Prog (Call F S) (Replies F S) (α × Party × Key) :=
  p.serve (fun x k => (fun r => (r, seen F j x r k)) <$> call x) k
/-- The call of the PRF for the gate value of the parties k.1 and j on this view, under the key k.2. -/
def gate (j : Party) (k : Party × Key) (view : Digest) : Prog (Call F S) (Replies F S) Key :=
  call (Sum.inl (Sum.inl (Move.oracle (S := scheme F) (.inr (k.2, .base (.gate (min k.1 j) (max k.1 j) view j))))))
/-- Runs A. Then one call, whose input holds all views with the same amplitude, reads the gate value of j and of the party
that fell last, under the key that this fall showed. The program returns the output of A. -/
def probing (j : Party) (A : Adversary F S) : QuantumAdversary F S :=
  ⟨{ X := Digest, V := Key, W := Unit, K := 1 }, fun z => if z.2.1 = 0 then 1 / 2 ^ 256 else 0, fun y =>
    Quantum.after (spy F j (A y) (0, 0)) fun r => .layer univ (gate F j r.2) (.ret r.1)⟩
/-- The cap u on the requests at one party number holds for A, for example since it is M or the sum of the caps n r. -/
def Asked (A : Adversary F S) (M : ℕ) (n : L.Place → ℕ) (u : ℕ) : Prop :=
  M ≤ u ∨ ∑ r, n r ≤ u ∨ ∀ x i, Law.Calls (isAsked F i) (A x) u

/-! ## Each classical adversary -/
/-- The first form plays as A does, with no call in superposition. -/
def Covers : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S (A : Adversary F S), (classical F A).shadow = A ∧
  ∀ qH M n u, Bounded F A qH M n → Asked F A M n u → Capped F (classical F A) 0 0 qH M n u
/-- The second form has the chances of A: at each count, in each game with other tests, for each event on the last state, and
in the reduction to the hash. It meets the counts with one call in superposition, and not with none. -/
def Probes : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S j (A : Adversary F S), let B := probing F j A
  (∀ test new, chance F S test new B.shadow = chance F S test new A) ∧ (∀ fit new, varied F S fit new B.shadow = varied F S fit new A) ∧
  (∀ P, ends F S B.shadow P = ends F S A P) ∧ advCollision F B.shadow = advCollision F A ∧
  (∀ qH M n u, Bounded F A qH M n → Asked F A M n u → Capped F B 1 1 qH M n u) ∧ ∀ d h M n u, ¬ Capped F B 0 d h M n u
/-- At each stage the game answers an oracle call by one call of its oracles, and keeps its state. Control: the layer front and the
reduction to the hash of the classical claim change their state at some call of the PRF, and the layers in their places do not. -/
def Still : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S,
  (∀ test x, Law.Pointwise (isOracle F) (fun _ => true) 1 (answer F S test x)) ∧
  (∀ o c, ¬ (Moves.front F S).Profile (isOracle F) o c) ∧ (∀ o c, ¬ (toCollision F S).Profile (isOracle F) o c) ∧
  (∃ o, (front F S).Profile (isOracle F) o (max · 1)) ∧ (Solver.collider S F).Profile (isOracle F) (fun _ => false) fun _ => 1

/-! ## The thief -/
/-- With its call in superposition, the raider forges on a message that nobody requested whenever the keys pass, if the test
Fit is dropped, and it wins at no count. -/
def Raids : Prop := Toured fun _ L _ F S C c d l => C = ∅ → Misses F d → ∀ P msg j, L.t (stop l) ≤ #P → (∀ i ∈ P, i.val < L.n (stop l)) →
  let A := (probing F j (raider F S c d l P msg)).shadow
  varied F S (fun _ => True) Unasked A = passes S c d ∧ Always F S A 0
/-- The key of this call is in use. If the members P fall after the moves, and member j does not fall, then the noted key is the one
that j stores for a party of P. -/
def Uses : Prop := Toured fun _ L _ F S C c d l => C = ∅ → ∀ (P : Finset Party) msg j, P.Nonempty → j ∉ P →
  (∀ i ∈ insert j P, i.val < L.n (stop l) ∧ (stop l, i) ∉ fallen C l) →
  passes S c d = ends F S (fun y => spy F j (raider F S c d l P msg y) (0, 0)) fun r s =>
    ¬ s.g.log.Corrupt (stop l, j) ∧ ∃ i ∈ P, r.2 = (i, (s.g.state (stop l, j)).1.2.held i)
/-- The premises of the bounds can be met together. A toy KEM, whose capsule is its key, has two key pairs from a seed and both
rates. On a line from two of three to three of five parties, the raider moves the key, takes shares of the second committee and
calls the PRF in superposition. It meets the counts, and whenever the keys pass, the second committee is one of the key, the
machines of P alone have fallen, and each member meets Holds. An evaluator that passes every block meets both premises on the
evaluator. It is no program. -/
def Met : Prop := ∃ (L : Line) (kem : Kem) (_ : Seeded kem) (P₀ : Finset Party) (r : L.Place), Sized L ∧
  (L.t 0, L.n 0, L.t r, L.n r) = (2, 3, 3, 5) ∧ Opened kem ∧ kem.Fails 0 ∧ kem.Spread (1 / 2 ^ 256) ∧
  (∃ k ∈ kem.keygen.support, ∃ k' ∈ kem.keygen.support, k.1 ≠ k'.1) ∧ Path ∅ 0 (calm P₀ r) ∧
  (∃ E : Evaluator, (∀ b, E.passes b) ∧ Tamper.Correct E (2 ^ (-990 : ℝ)) ∧ IdealKeygen.Correct E (2 ^ (-990 : ℝ))) ∧
  8 * (1 + (4 + 2 ^ 10 * ∑ c, Moves.Control.twice r c)) * (1 + 1) < 2 ^ 256 ∧
  ∀ (E : Evaluator) (F : Prims E L kem.CT) S c (d : Change) b P msg j, d.shares = offsets L b →
    let B := probing F j (raider F S c d (calm P₀ r) P msg)
    Capped F B 1 1 4 (1794 + #P) (Moves.Control.twice r) 512 ∧ passes S c d = ends F S B.shadow fun _ s => Covered s.g.log r ∧
      (∀ i, s.g.log.Corrupt i ↔ i.1 = r ∧ i.2 ∈ P) ∧ ∀ i : Party, i.val < L.n r → Holds s.g.log (r, i)
/-- The terms on the lattice problems are 0 at all counts. -/
def Reads (B : QuantumAdversary F S) (D : Drift S) (table : Bool → Caller S → ℝ) : Prop := ∀ σ rel ε δ γ q d h M n u,
  limit F D table σ B rel ε δ γ q d h M n u = bound (d * q + Adaptive.calls (q + h) M) ε (advCollision F B.shadow)
    (beside F σ n u B q d h) (under F σ n u B δ γ q d h M) 0 0
/-- They are 0 for each program whose signature has a long response, and for both forms of the raider after any moves. -/
def Mute : Prop := Sources fun S D table => ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT),
  (∀ B : QuantumAdversary F S, (∀ y, Leaves (fun f => ¬ Common.size (centred f.2.z) < 524288 - 196) (B.shadow y)) → Reads F B D table) ∧
  ∀ c d l P msg j, Reads F (classical F (raider F S c d l P msg)) D table ∧ Reads F (probing F j (raider F S c d l P msg)) D table
/-- With no move all advantages are 0. On a line of up to 2 ^ 22 + 1 committees, the limit at one ε is then at most
2 ^ (-130.8), with the counts of this program. -/
def Small : Prop := Sources fun S D table => ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) σ c d P msg j rel,
  let B := probing F j (raider F S c d [] P msg)
  Capped F B 1 1 4 (2 + #P) 0 0 ∧ (∀ ε δ γ q l h M u, limit F D table σ B rel ε δ γ q l h M 0 u = Sizes.size L 0 u ε δ γ q l h M) ∧
  (L.last ≤ 2 ^ 22 → ∀ δ γ, limit F D table σ B rel (2 ^ (-130.91 : ℝ)) δ γ 1 1 4 (2 + #P) 0 0 ≤ 2 ^ (-130.8 : ℝ))

/-! ## What the terms cost -/
/-- If each of the two sums of advantages against IND-CCA is at least a, the limit is at least 16 d a, whatever the other terms are. -/
def Factor : Prop := ∀ S (D : Drift S) table (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) B rel ε δ γ q d h M n u (a : ℝ),
  0 ≤ a → 1 ≤ slots n → 8 * (q + (h + 2 ^ 10 * ∑ r, n r)) * (d + 1) < 2 ^ 256 → (∀ back, a ≤ advSlots σ n back F S B) →
  16 * d * a ≤ limit F D table σ B rel ε δ γ q d h M n u
/-- At the cap of 2 ^ 32 requests for one party number, the bound says nothing once depth times calls in superposition is 2 ^ 217. -/
def Void : Prop := ∀ S (D : Drift S) table (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) B rel ε δ γ q d h M n u,
  2 ^ 217 ≤ d * q → 2 ^ 32 ≤ u → 1 ≤ limit F D table σ B rel ε δ γ q d h M n u
def Prices : Prop := Factor ∧ Void
def Forms : Prop := Covers ∧ Probes ∧ Still
def Witnesses : Prop := Raids ∧ Uses ∧ Met ∧ Mute ∧ Small
end Graupel.Reshare.Moves.Steady.Control
