import Common.OracleGames.Statement.Tools
import Common.Prog
import Common.Oracle
/-! # Relays: hosts that carry an adversary into a game on oracles

A relay answers an adversary's messages and its calls of oracles by calls of the game and of side oracles of its own,
which only calls read. An adversary that starts from an input and ends with an output is framed by two more messages, so
that the relay's first and last steps count as answers to messages. -/
noncomputable section
namespace Common
open Classical Function
variable {Q G I α : Type} {R : Q → Type} {RG : G → Type}

structure Relay (R : Q → Type) (RG : G → Type) where
  (σ Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (start : σ)
  (answer : (x : Q) → σ → Prog (G ⊕ Z) (Two RG V) (R x × σ))
/-- The player of the game that the relay makes of p. -/
def Relay.run (W : Relay R RG) (p : Prog Q R α) : Prog G RG α := aside W.ν (Prod.fst <$> p.serve W.answer W.start)
/-- The same relay, where each call of the game carries a bit that says whether it answers a message. -/
def Relay.marked (W : Relay R RG) (o : Q → Bool) : Relay R fun g : G × Bool => RG g.1 :=
  { W with answer := fun x s => Prod.fst <$> (W.answer x s).serve (R' := Two (fun g : G × Bool => RG g.1) W.V) (fun
    | .inl g, _ => .ask (.inl (g, !o x)) fun r => .ret (r, ())
    | .inr z, _ => .ask (.inr z) fun r => .ret (r, ())) () }
/-- The relay answers each call that o marks by at most k calls, of side oracles or marked by a, with no draw and no
change of state, so a side call counts in k. On each path of its run on p, its answers to messages make at most n calls that c marks. -/
def Relay.Fits (W : Relay R RG) (o : Q → Bool) (a c : G → Bool) (p : Prog Q R α) (k n : ℕ) : Prop :=
  Law.Pointwise o (Sum.elim a fun _ => true) k W.answer ∧ Law.Calls (fun g => c g.1 && g.2) ((W.marked o).run p) n
inductive Frame (Q α : Type) | start | call (x : Q) | finish (a : α)
abbrev Frame.Reply (R : Q → Type) (I : Type) : Frame Q α → Type | .start => I | .call x => R x | .finish _ => Bool
def Frame.mark (o : Q → Bool) : Frame Q α → Bool | .call x => o x | _ => false
/-- The adversary asks for its input, runs, and hands in its output for the verdict. -/
def framed (A : I → Prog Q R α) : Prog (Frame Q α) (Frame.Reply R I) Bool :=
  .ask .start fun i => ((A i).serve (fun x _ => .ask (.call x) fun r => .ret (r, ())) ()).bind fun a => .ask (.finish a.1) .ret
/-- A program with q marked calls gives a player with at most k q + n counted calls, and framing adds no marked call. -/
def Relayed : Prop := (∀ (Q G α : Type) (R : Q → Type) (RG : G → Type) (W : Relay R RG) o a c (p : Prog Q R α) k n q,
    W.Fits o a c p k n → Law.Calls o p q → Law.Calls c (W.run p) (k * q + n)) ∧
  ∀ (Q I α : Type) (R : Q → Type) (A : I → Prog Q R α) o q, (∀ i, Law.Calls o (A i) q) → Law.Calls (Frame.mark o) (framed A) q
end Common
