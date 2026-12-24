import Common.OracleGames.Statement.Rules
import Common.OracleGames.Proof.Alike
import Common.OracleGames.Statement.Machine
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Quantum adversaries and their classical shadows

A quantum adversary holds a vector on finite registers. It sends classical messages, draws classical coins, acts on the
vector by any measured operation, and queries oracles in superposition. Its *shadow* is the classical program that keeps
the vector as data, reads the present oracles at every input of a layer of queries, and draws each outcome by Born's
rule. Games take programs, so the chance of a quantum adversary in a game is the chance of its shadow there.

This is the quantum random oracle model wherever the game answers oracle queries from tables and its state, with no draw
and no change of state. Tables that are drawn as they are read count as drawn whole at the start (Drawn). A layer then maps |x, y> to |x, y + O x> on its slots, for the oracles O of that moment. Each
theorem on a protocol must show this of its game. Limits: the registers are finite and fixed before the input, each
branch ends, honest parties get classical messages alone, and nothing here counts gates, time or memory. -/
noncomputable section
namespace Quantum
open Classical Common Matrix
variable {Q Q' I α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Registers, trees and shadows -/
/-- K slots, each with an input in X and an answer in the group V, and a memory W. -/
structure Regs where
  (X V W : Type) (K : ℕ)
  [finX : Fintype X] [finV : Fintype V] [finW : Fintype W] [group : AddCommGroup V]
attribute [instance] Regs.finX Regs.finV Regs.finW Regs.group
abbrev Regs.Basis (S : Regs) := (Fin S.K → S.X) × (Fin S.K → S.V) × S.W
/-- ask is a classical message or a classical call of an oracle. act is an operation with the measured outcome o. In a
layer, f x gives the value that is added to a slot whose input is x. In the usual model f x is one call (Once). -/
inductive Tree (S : Regs) (Q : Type) (R : Q → Type) (α : Type) : Type 1
  | ret (a : α)
  | draw {β : Type} (p : PMF β) (k : β → Tree S Q R α)
  | ask (x : Q) (k : R x → Tree S Q R α)
  | act (m : ℕ) (op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ) (k : Fin (m + 1) → Tree S Q R α)
  | layer (slots : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) (k : Tree S Q R α)
variable {S : Regs}
/-- The squared norm. -/
def mass (ψ : S.Basis → ℂ) : ℝ := ∑ z, ‖ψ z‖ ^ 2
/-- Born's rule, given the branch so far. Vectors are not scaled back to norm 1. The second case meets only a branch of
chance 0, or an operation that Caps refuses. -/
def born {m : ℕ} (op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ) (ψ : S.Basis → ℂ) : PMF (Fin (m + 1)) :=
  let w := fun o => ENNReal.ofReal (mass (op o *ᵥ ψ) / mass ψ)
  if h : ∑ o, w o = 1 then PMF.ofFintype w h else PMF.pure 0
/-- Adds v x to the answer of each listed slot whose input is x. -/
def shift (slots : Finset (Fin S.K)) (v : S.X → S.V) (ψ : S.Basis → ℂ) : S.Basis → ℂ :=
  fun z => ψ (z.1, fun i => if i ∈ slots then z.2.1 i - v (z.1 i) else z.2.1 i, z.2.2)
/-- Runs f at each input and collects the values. -/
def every (f : S.X → Prog Q R S.V) : Prog Q R (S.X → S.V) :=
  (fun v x => v (Fintype.equivFin S.X x)) <$> each _ fun n => f ((Fintype.equivFin S.X).symm n)
/-- The shadow of a tree that starts from the vector ψ. -/
def Tree.shadow : Tree S Q R α → (S.Basis → ℂ) → Prog Q R α
  | .ret a, _ => .ret a
  | .draw p k, ψ => .draw p fun b => (k b).shadow ψ
  | .ask x k, ψ => .ask x fun r => (k r).shadow ψ
  | .act _ op k, ψ => .draw (born op ψ) fun o => (k o).shadow (op o *ᵥ ψ)
  | .layer l f k, ψ => every f >>= fun v => k.shadow (shift l v ψ)
/-- On each branch: at most q slots called in at most d layers, and at most h classical calls of oracles, which o marks.
A classical call counts in h, and not in q or d. Widths may follow the classical history. Each operation keeps the norm,
and each routine of a layer meets ok. -/
def Tree.Caps (o : Q → Bool) (ok : Prog Q R S.V → Prop) : Tree S Q R α → (q d h : ℕ) → Prop
  | .ret _, _, _, _ => True
  | .draw p k, q, d, h => ∀ b ∈ p.support, (k b).Caps o ok q d h
  | .ask x k, q, d, h => (o x).toNat ≤ h ∧ ∀ r, (k r).Caps o ok q d (h - (o x).toNat)
  | .act _ op k, q, d, h => ∑ i, (op i)ᴴ * op i = 1 ∧ ∀ i, (k i).Caps o ok q d h
  | .layer l f k, q, d, h => (∀ x, ok (f x)) ∧ l.card ≤ q ∧ 1 ≤ d ∧ k.Caps o ok (q - l.card) (d - 1) h
/-- One call of an oracle, whose answer is written in the group by the fixed map enc. -/
def Once (o : Q → Bool) (enc : (x : Q) → R x → β) (f : Prog Q R β) : Prop := ∃ x, o x ∧ f = .ask x fun r => .ret (enc x r)
/-- The routine draws nothing and calls oracles alone. On each path its points have at most j stems outside l. -/
def Stems (o : Q → Bool) (stem : Q → Q) : Prog Q R β → List Q → ℕ → Prop
  | .ret _, _, _ => True
  | .draw .., _, _ => False
  | .ask x f, l, j => o x ∧ if stem x ∈ l then ∀ r, Stems o stem (f r) l j
      else 0 < j ∧ ∀ r, Stems o stem (f r) (stem x :: l) (j - 1)

/-- An adversary gets the input i and starts from one vector, which may hold advice but reads no random oracle. -/
structure Attacker (I Q : Type) (R : Q → Type) (α : Type) where
  (S : Regs) (start : S.Basis → ℂ) (tree : I → Tree S Q R α)
def Attacker.shadow (A : Attacker I Q R α) (i : I) : Prog Q R α := (A.tree i).shadow A.start
/-- The first vector has norm 1, and the tree keeps the counts at each input. -/
def Attacker.Meets (A : Attacker I Q R α) (o : Q → Bool) (ok : Prog Q R A.S.V → Prop) (q d h : ℕ) : Prop :=
  mass A.start = 1 ∧ ∀ i, (A.tree i).Caps o ok q d h
/-- The counts in the usual model, where each routine is one call. -/
def Attacker.Usual (A : Attacker I Q R α) (o : Q → Bool) (enc : (x : Q) → R x → A.S.V) (q d h : ℕ) : Prop :=
  A.Meets o (Once o enc) q d h
/-- The counts, where each routine draws nothing and makes at most j calls of oracles. -/
def Attacker.Caps (A : Attacker I Q R α) (o : Q → Bool) (j q d h : ℕ) : Prop := A.Meets o (Law.Plain o · j) q d h
/-- The program c with uniform coins plays the adversary: it has the shadow's law and calls under every host. -/
def Attacker.Plays (A : Attacker I Q R α) (c : I → Common.Coin.Prog Q R α) : Prop := ∀ i, Alike (ofCoins (c i)) (A.shadow i)

/-! ## A host around an adversary -/
/-- A classical program, and then a tree that reads its result. -/
def after : Prog Q R β → (β → Tree S Q R α) → Tree S Q R α
  | .ret b, k => k b
  | .draw p f, k => .draw p fun b => after (f b) k
  | .ask x f, k => .ask x fun r => after (f r) k
/-- The tree that runs the adversary once under the host h, and then goes on by fin. It answers a message or a
classical call by h's own code. It answers a layer by h's answers to calls, run in superposition, which read h's present state. -/
def Tree.serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (fin : α → σ → Prog Q' R' β) : Tree S Q R α → σ → Tree S Q' R' β
  | .ret a, s => after (fin a s) .ret
  | .draw p k, s => .draw p fun b => (k b).serve h fin s
  | .ask x k, s => after (h x s) fun r => (k r.1).serve h fin r.2
  | .act m op k, s => .act m op fun o => (k o).serve h fin s
  | .layer l f k, s => .layer l (fun x => Prod.fst <$> (f x).serve h s) (k.serve h fin s)
/-- The quantum program that a relay makes of the adversary at input i. It calls the game and the relay's side oracles. -/
def Attacker.under {G : Type} {RG : G → Type} (A : Attacker I Q R α) (W : Relay R RG) :
    Attacker I (G ⊕ W.Z) (Two RG W.V) α := ⟨A.S, A.start, fun i => (A.tree i).serve W.answer (fun a _ => .ret a) W.start⟩
/-- The adversary that asks for its input, runs, and hands in its output for the verdict. -/
def Attacker.framed (A : Attacker I Q R α) : Attacker Unit (Frame Q α) (Frame.Reply R I) Bool :=
  ⟨A.S, A.start, fun _ => .ask .start fun i => (A.tree i).serve (fun x _ => .ask (.call x) fun r => .ret (r, ()))
    (fun a _ => .ask (.finish a) .ret) ()⟩
end Quantum
