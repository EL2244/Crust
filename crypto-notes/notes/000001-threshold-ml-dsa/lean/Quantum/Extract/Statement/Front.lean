import Quantum.Extract.Statement.Points
import Common.Hops.Gains
import Quantum.Lift.Statement.Lift
/-! # How a proof uses extraction

A front is the fixed part of a game that hashes and extracts. It stands between the adversary and the rest of the game,
and adds extracted points and hash values to the adversary's messages. The adversary, the front and the compressed oracle
together are one quantum adversary, to which all later steps of the proof on the other oracles apply. Steps on the
extracted oracle itself come first, or go by Moves. No claim reprograms that oracle after an extraction, so it must stay
apart from each oracle that a proof reprograms. Each reduction that is built on the simulated adversary also pays for
the database, which Don and others put at the time O(q l Time[mark] + q²). No claim here counts that time. -/
noncomputable section
namespace Quantum.Extract
open Classical Common
variable {I P Q G C T Y α β γ τ : Type} {RP : P → Type} {R : Q → Type} {RG : G → Type}

/-- The adversary makes calls in P and returns a value in α. The front answers them by queries, extractions and calls in Q. -/
structure Front {P : Type} (RP : P → Type) (α C T Y : Type) {Q : Type} (R : Q → Type) (β : Type) where
  (σ : Type) (start : σ) (host : (x : P) → σ → Code C T Y R (RP x × σ)) (last : α → σ → Code C T Y R β)
namespace Front
variable (F : Front RP α C T Y R β)
/-- The adversary behind the front. -/
def player (A : Attacker I P RP α) (i : I) : Player A.S C T Y R β := (A.tree i).serve F.host F.last F.start
/-- The front's run on a program. -/
def run (p : Prog P RP α) : Code C T Y R β := p.serve F.host F.start >>= fun r => F.last r.1 r.2
/-- An oracle call, which a marks, is answered by one query, or by at most k calls that o marks. The state stays. -/
def Answers (a : P → Bool) (o : Q → Bool) (k : ℕ) : Prop :=
  ∀ x s, a x → ∃ f, Slot o k f ∧ F.host x s = (·, s) <$> f
/-- An oracle call is answered by one query, by a value that the state fixes, or by one call with the same code. -/
def Keeps {V : Type} (a : P → Bool) (o : Q → Bool) (code : (x : P) → RP x → V) (enc : (y : Q) → R y → V) : Prop :=
  ∀ x s, a x → ∃ f, F.host x s = (·, s) <$> f ∧ ((∃ c, ∃ e : Y → RP x, f = .ask (.hash c) fun y => .ret (e y)) ∨ (∃ r, f = .ret r) ∨
    ∃ y, ∃ m : R y → RP x, o y ∧ f = .ask (.other y) (fun r => .ret (m r)) ∧ ∀ r, code x (m r) = enc y r)
/-- Each answer to a message, and the last step, makes at most w calls that c marks. -/
def Spends (a : P → Bool) (c : Call C T Q → Bool) (w : ℕ) : Prop :=
  (∀ x s, ¬ a x → Law.Calls c (F.host x s) w) ∧ ∀ r s, Law.Calls c (F.last r s) w
/-- The front with the host w below it, on its other calls. -/
def above (w : (x : Q) → τ → Prog G RG (R x × τ)) (u : τ) (fin : β → τ → Prog G RG γ) : Front RP α C T Y RG γ where
  σ := F.σ × τ
  start := (F.start, u)
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (F.host x s.1).serve (beside w) s.2
  last r s := (F.last r s.1).serve (beside w) s.2 >>= fun y => lift (fin y.1 y.2)
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : I → C → Y → T)
/-- The adversary, the front and the database. The mark may depend on the adversary's input, such as a public key. -/
def simulate (A : Attacker I P RP α) : Attacker I Q R β :=
  ⟨regs A.S C Y, empty A.start, fun i => compress (mark i) (F.player A i) ∅⟩
end Front
/-- The code does not read the answers to extract. Code that only stores an answer is not deaf: it must drop it. -/
def Deaf : Code C T Y R β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Deaf (k b)
  | .ask (.extract _) k => (∀ a, k a = k none) ∧ Deaf (k none)
  | .ask (.hash _) k => ∀ y, Deaf (k y)
  | .ask (.other _) k => ∀ r, Deaf (k r)

/-- A has q slots in d layers and h classical oracle calls, and sends at most N messages on each branch. The front makes
at most n queries, l extractions and m calls of other oracles in a step. Then the player fits, it is blind if the
front's code is deaf, and with a true random oracle it is the ordinary game. The simulated adversary has A's slots and
layers, meets at k = 1 the gains of a quantum adversary on the other oracles, and may stand above any pointwise host. -/
def Fronts : Prop := ∀ (I P Q C T Y α β : Type) (RP : P → Type) (R : Q → Type) [Fintype C] [LinearOrder C] [Fintype Y]
  [Inhabited Y] (mark : I → C → Y → T) (F : Front RP α C T Y R β) (A : Attacker I P RP α) a o (k q d h N : ℕ),
  A.Caps a 1 q d h → (∀ i, Law.Calls (!a ·) (A.tree i).skel N) → F.Answers a o k →
  (∀ n l i, F.Spends a (· matches .hash _) n → F.Spends a (· matches .extract _) l →
    Fits o k q d (h + n * (N + 1)) (l * (N + 1)) (F.player A i)) ∧
  ((∀ x s, Deaf (F.host x s)) → (∀ r s, Deaf (F.last r s)) → ∀ i, Blind (F.player A i)) ∧
  (∀ i, Alike ((F.player A i).shadow A.start) (F.run (A.shadow i))) ∧
  (∀ m, F.Spends a (fun | .other x => o x | _ => false) m → (F.simulate mark A).Caps o k q d (k * h + m * (N + 1)) ∧
    (k = 1 → (Gains.quantum q d (h + m * (N + 1))).Bounds o (F.simulate mark A).shadow)) ∧
  ∀ (G τ γ : Type) (RG : G → Type) (w : (x : Q) → τ → Prog G RG (R x × τ)) u (fin : β → τ → Prog G RG γ) o' j,
    Law.Pointwise o o' j w → (F.above w u fin).Answers a o' (k * j) ∧ ∀ i,
      Alike (((F.simulate mark A).shadow i).serve w u >>= fun r => fin r.1 r.2) (((F.above w u fin).simulate mark A).shadow i)
/-- Gentle and Binding hold in each environment that is a mixture of tables, such as random oracles below a pointwise host. -/
def Mixed : Prop := ∀ (C T Q Y α : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (mark : C → Y → T) (t : Player S C T Y R α) ψ o (j q d h l : ℕ) (γ : ℝ) (E : Env Q R),
  mass ψ = 1 → Fits o j q d h l t → Rare mark γ → Tabled E o →
  (Blind t → ∀ P, Textbook.Close (Textbook.pr (E.law (real t ψ)) P) (Textbook.pr (E.law (simulated mark t ψ)) P)
    (8 * (q + h) * √(l * γ)) 0) ∧
  ∀ γ', Apart mark γ' → Textbook.pr (E.law (simulated mark (logged t [] []) ψ)) (fun r => Missed mark r.2.1 r.2.2) ≤
    8 * (q + h) ^ 2 * ((q + h) * γ' + l * γ)
/-- If the adversary is of the usual model and the front keeps codes, then the padded simulated adversary is of the usual
model with the same queries and layers. So theorems that end in a hard problem apply to it. -/
def FrontUsual : Prop := ∀ (I P Q C T Y α β : Type) (RP : P → Type) (R : Q → Type) [Fintype C] [LinearOrder C] [Fintype Y]
  [Inhabited Y] (mark : I → C → Y → T) (F : Front RP α C T Y R β) (A : Attacker I P RP α) a o code enc (q d h N m : ℕ),
  A.Usual a code q d h → (∀ i, Law.Calls (!a ·) (A.tree i).skel N) → F.Keeps a o code enc →
  F.Spends a (fun | .other x => o x | _ => false) m → let B := F.simulate mark A; let n := h + m * (N + 1)
  B.Meets o (Known o enc) q d n ∧ (B.padded o enc).Usual o enc q d n ∧ ∀ i, SameOnTables o (B.shadow i) ((B.padded o enc).shadow i)
/-- An upper bound on a chance, and closeness of two chances of one event with no additive term, pass from still hosts to mixtures of tables in the same way. -/
def Transfers : Prop := ∀ (Q α : Type) (R : Q → Type) o (E : Env Q R) (p p' : Prog Q R α) (P : α → Prop) (x : ℝ), Tabled E o → 0 ≤ x →
  ((∀ (σ : Type) (host : (y : Q) → σ → PMF (R y × σ)) s, Still o host → chance host s (fun r => P r.1) p ≤ x) →
    Textbook.pr (E.law p) P ≤ x) ∧
  ((∀ (σ : Type) (host : (y : Q) → σ → PMF (R y × σ)) s, Still o host →
      Textbook.Close (chance host s (fun r => P r.1) p) (chance host s (fun r => P r.1) p') x 0) →
    Textbook.Close (Textbook.pr (E.law p) P) (Textbook.pr (E.law p') P) x 0)
end Quantum.Extract
