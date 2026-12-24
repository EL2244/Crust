import Quantum.Statement.Closer
/-! # Counts of a quantum adversary

A hash with a long output is a stream, and the games give its values one by one. All values under one key share one
stem. A routine of a layer stands for one call in superposition, so it reads one stem, at j values or fewer. The rule
Hide on whole stems counts such a call once. Under a relay with k calls for each call, the rules Set and Hide count it
j k times. The rule Collide counts it 2 j k - 1 times, both in calls and in layers. The rule Link counts each slot
once. This includes a slot that does not read the marked hash, which a routine may read once.

`Reaches` carries a probability in a game from an adversary A to a program c that plays an adversary B like A. B and c
depend on η, and so do the sets of inputs past which a claim on c holds. Under every host, the program c lies within η
of the shadow of A. So a solver that is `Built` has, on c, a distribution within η of the shadow of its code around A. -/
noncomputable section
namespace Quantum
open Classical Common
variable {I Q G Z α β : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}
/-- The routine draws nothing, calls only oracles, reads one stem and makes at most j calls. -/
def Stream (o : Q → Bool) (stem : Q → Q) (j : ℕ) (f : Prog Q R β) : Prop := Stems o stem f [] 1 ∧ Law.Plain o f j
/-- On each branch, the adversary uses q slots in d layers. It makes h classical calls of the oracles that o marks, and a
messages, which are calls of the other oracles. -/
def Attacker.Counts (A : Attacker I Q R α) (o : Q → Bool) (ok : Prog Q R A.S.V → Prop) (q d h a : ℕ) : Prop :=
  A.Meets o ok q d h ∧ A.Meets (!o ·) ok q d a
/-- The term 2 √(d q μ) of the rule Hide at the share μ, for q slots in d layers. -/
def outer (q d : ℕ) (μ : ℝ) : ℝ := 2 * √(d * q * μ)
/-- The term h μ of the rule Hide at the share μ, for h classical calls. -/
def inner (h : ℕ) (μ : ℝ) : ℝ := h * μ
/-- The tree makes no classical draw, so all its coins are measured outcomes. Every branch reaches `ret` only through
`ask`, `act` and `layer` nodes, and never through a `draw` node. -/
def Tree.Drawless {S : Regs} : Tree S Q R α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask _ k => ∀ r, (k r).Drawless
  | .act _ _ k => ∀ o, (k o).Drawless
  | .layer _ _ k => k.Drawless
/-- This runs a program on the oracles of the problem, on the left side, beside the solver's own oracles. -/
def onLeft (p : Prog G RG β) : Prog (G ⊕ Z) (Two RG V) β :=
  Prod.fst <$> p.serve (fun x _ => (·, ()) <$> call (R := Two RG V) (.inl x)) ()
/-- A call of the solver's own oracle at z. -/
def own (z : Z) : Prog (G ⊕ Z) (Two RG V) (V z) := call (R := Two RG V) (.inr z)
/-- B has the registers of A and meets every count that A meets. B may differ from A in its start and its tree. -/
def Attacker.Like (A B : Attacker I Q R α) : Prop := ∃ start tree, B = ⟨A.S, start, tree⟩ ∧
  ∀ o ok q d h, A.Meets o ok q d h → Attacker.Meets ⟨A.S, start, tree⟩ o ok q d h
/-- A game that runs its adversary once. It has a first step, a host and a last step, all on the oracles below. -/
structure Game (I Q : Type) (R : Q → Type) (α G : Type) (RG : G → Type) where
  /-- The type of the game's state. -/
  (σ : Type)
  /-- The first step gives the adversary's input and the initial state. -/
  (first : Prog G RG (I × σ))
  /-- The host answers a call of the adversary at x from the state and returns the answer and the new state. -/
  (host : (x : Q) → σ → Prog G RG (R x × σ))
  /-- The last step decides the outcome from the adversary's output and the state. -/
  (last : α → σ → Prog G RG Bool)
/-- The probability that the game outputs true when the program p plays the adversary. The oracles below have the
distributions ν and are sampled lazily. -/
def Game.chance (g : Game I Q R α G RG) (ν : (z : G) → PMF (RG z)) (p : I → Prog Q R α) : ℝ :=
  (lazy ν (g.first >>= fun y => (p y.1).serve g.host y.2 >>= fun r => g.last r.1 r.2) (fun _ => none) true).toReal
/-- The host answers each oracle call from its state and the oracles below. It makes no draw and does not change the
state. In such a game the probability of a shadow equals that of the quantum adversary. -/
def Game.Steady (g : Game I Q R α G RG) (o : Q → Bool) : Prop := ∃ k, Law.Pointwise o (fun _ => true) k g.host
/-- x is the probability of A in the game F, which is written for adversaries with coins. Some steady game on all programs
agrees with F on programs with coins and gives the shadow of A the probability x. -/
def Attacker.ChanceIn (A : Attacker I Q R α) (o : Q → Bool) (ν : (z : G) → PMF (RG z))
    (F : (I → Coin.Prog Q R α) → Prog G RG Bool) (x : ℝ) : Prop := ∃ g : Game I Q R α G RG, g.Steady o ∧
  (∀ c, (lazy ν (F c) (fun _ => none) true).toReal = g.chance ν fun i => ofCoins (c i)) ∧ x = g.chance ν A.shadow
def Reaches : Prop := ∀ (I Q α : Type) (R : Q → Type) [Nonempty α] (A : Attacker I Q R α) o j q d h (η : ℝ),
  A.Caps o j q d h → 0 < η → ∃ B c, A.Like B ∧ B.Plays c ∧
    (∀ i, Nearby η (A.shadow i) (ofCoins (c i))) ∧
    ∀ (G : Type) (RG : G → Type) ν F x, A.ChanceIn (RG := RG) o ν F x →
      |x - (lazy ν (F c) (fun _ => none) true).toReal| ≤ η
end Quantum
