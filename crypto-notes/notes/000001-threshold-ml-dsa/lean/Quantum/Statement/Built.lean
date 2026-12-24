import Quantum.Statement.Shadow
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Reductions that are quantum programs built from the adversary

A bound names its reductions as programs F c of the adversary c. Built says that such a reduction runs the adversary
once, and names what it keeps for queries in superposition: random oracles of its own, and a part of its state that it
reads at the queried point. Its code at messages is classical. It must give F's distribution for every adversary under
every host, with a bounded number of classical calls of oracles. Builds then says that the reduction is the shadow of a
tree whose operations, slots and layers are the adversary's own.

Two premises on cost stay outside these statements. A private random oracle needs a quantum-secure PRF, or else a
function that is independent on 2 j k q + n + k h points (Independent). That route needs finitely many points and uniform
values, so a reduction with an infinite private domain needs the PRF. A polynomial of that degree costs as many products at
each query, so a run then costs about the square of the number of queries. Reading the data at a superposed address is taken as cheap, as in
the QRACM model, or else a scan of the data must be priced. A claim must take view as the identity or ofCoins on all
programs, and uniform distributions on finite types for ν. Built hides the code behind an existential. Quantum.Lift
states the same for a reduction whose code stands in the claim, and Cost counts steps and gates. -/
noncomputable section
namespace Quantum
open Classical Common
variable {I Q G α β : Type} {C : Type*} {R : Q → Type} {RG : G → Type}

/-- The program with its side calls answered from the fixed tables g. -/
def fixSide {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : Prog (Q ⊕ Z) (Two R V) α → Prog Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => fixSide g (k b)
  | .ask (.inl x) k => .ask x fun r => fixSide g (k r)
  | .ask (.inr z) k => fixSide g (k (g z))
/-- The tree with its side calls answered from the fixed tables g. -/
def Tree.fixSide {Z : Type} {V : Z → Type} {S : Regs} (g : (z : Z) → V z) : Tree S (Q ⊕ Z) (Two R V) α → Tree S Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => (k b).fixSide g
  | .ask (.inl x) k => .ask x fun r => (k r).fixSide g
  | .ask (.inr z) k => (k (g z)).fixSide g
  | .act m op k => .act m op fun o => (k o).fixSide g
  | .layer l f k => .layer l (fun x => Quantum.fixSide g (f x)) (k.fixSide g)
/-- One law under every host. -/
def Same (p p' : Prog Q R α) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) s, lawWith h p s = lawWith h p' s
/-- What a reduction keeps for queries in superposition: oracles Z of its own with the distributions ν, data of type T that
meet fits, and the routine ans that answers a query from them and from the problem's oracles. Nothing here limits ν, T
or fits, so a reader judges their cost from the K that each claim names. -/
structure Keeps (R : Q → Type) (RG : G → Type) where
  (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (T : Type) (fits : T → Prop)
  (ans : T → (x : Q) → Prog (G ⊕ Z) (Two RG V) (R x))
/-- The reduction's classical code: a first step, a host and a last step. data gives the part of the state that calls read. -/
structure Wrap (K : Keeps R RG) (I α β : Type) where
  (σ : Type) (first : Prog (G ⊕ K.Z) (Two RG K.V) (I × σ))
  (host : (x : Q) → σ → Prog (G ⊕ K.Z) (Two RG K.V) (R x × σ)) (last : α → σ → Prog (G ⊕ K.Z) (Two RG K.V) β)
  (data : σ → K.T)
variable {K : Keeps R RG}
/-- The host answers each call that o marks by ans, with at most k calls of its own oracles or marked by a. -/
def Wrap.Ok (w : Wrap K I α β) (o : Q → Bool) (a : G → Bool) (k : ℕ) : Prop := ∀ s x, o x →
  w.host x s = (·, s) <$> K.ans (w.data s) x ∧ Law.Plain (Sum.elim a fun _ => true) (K.ans (w.data s) x) k
def Wrap.run (w : Wrap K I α β) (p : I → Prog Q R α) : Prog G RG β :=
  aside K.ν (w.first >>= fun y => (p y.1).serve w.host y.2 >>= fun r => w.last r.1 r.2)
/-- The quantum program that the reduction's code makes of A. -/
def Attacker.wrap (A : Attacker I Q R α) (w : Wrap K I α β) : Attacker Unit (G ⊕ K.Z) (Two RG K.V) β :=
  ⟨A.S, A.start, fun _ => after w.first fun y => (A.tree y.1).serve w.host w.last y.2⟩
/-- While w serves the program from the state s, its answers to messages and its last step make at most n calls that
o' marks, and its data meet fits at the end and at each call that o marks. Here such a call gets any answer and leaves the state as it was, so this holds for a
run if the host keeps its state at such calls, as Ok asks. -/
def Wrap.Own (w : Wrap K I α β) (o : Q → Bool) (o' : G ⊕ K.Z → Bool) : Prog Q R α → w.σ → ℕ → Prop
  | .ret a, s, n => K.fits (w.data s) ∧ Law.Calls o' (w.last a s) n
  | .draw p k, s, n => ∀ b ∈ p.support, w.Own o o' (k b) s n
  | .ask x k, s, n => if o x then K.fits (w.data s) ∧ ∀ r, w.Own o o' (k r) s n
      else Law.Spends o' (w.host x s) n fun r m => w.Own o o' (k r.1) r.2 m
/-- On its whole run on p, the code makes at most n calls of its own oracles or marked by a, apart from answers to calls,
and its data meet fits. -/
def Wrap.Counted (w : Wrap K I α β) (o : Q → Bool) (a : G → Bool) (p : I → Prog Q R α) (n : ℕ) : Prop :=
  Law.Spends (Sum.elim a fun _ => true) w.first n fun y m => w.Own o (Sum.elim a fun _ => true) (p y.1) y.2 m
/-- F has the distribution of code that runs the adversary once, with at most n classical calls of oracles of its own and
data that meet fits, for adversaries that meet P. P must read messages alone. No work is counted here, so the price of
that code is read from the proof's witness, and not from F. view reads an adversary c of a game as a program. -/
def Built (K : Keeps R RG) (o : Q → Bool) (a : G → Bool) (k n : ℕ) (P : C → Prop) (view : C → I → Prog Q R α)
    (F : C → Prog G RG β) : Prop :=
  ∃ w : Wrap K I α β, w.Ok o a k ∧ ∀ c, Same (F c) (w.run (view c)) ∧ (P c → w.Counted o a (view c) n)
/-- On each branch that some answers make possible from ψ, the tree makes at most n classical calls that c marks. -/
def Tree.Live {S : Regs} (c : Q → Bool) : Tree S Q R α → (S.Basis → ℂ) → ℕ → Prop
  | .ret _, _, _ => True
  | .draw p k, ψ, n => ∀ b ∈ p.support, (k b).Live c ψ n
  | .ask x k, ψ, n => (c x).toNat ≤ n ∧ ∀ r, (k r).Live c ψ (n - (c x).toNat)
  | .act _ op k, ψ, n => ∀ i ∈ (born op ψ).support, (k i).Live c ((op i).mulVec ψ) n
  | .layer l f k, ψ, n => Leaves (fun v => k.Live c (shift l v ψ) n) (every f)
/-- Under such code, a reduction has the distribution of the shadow of A.wrap w with its own oracles drawn aside. The
counts of slots and layers stay, and a routine makes k times as many calls. The classical calls are those of the
reduction's code on the adversary's classical calls, and those of oracles are at most n + k h on live branches. If one
finite group codes these answers, Unroll gives a program of the usual model with 2 j k q queries in 2 j k d layers, at
each fixed table of the reduction's oracles. This statement does not take the mean over those tables. -/
def Builds : Prop := ∀ (I Q G α β : Type) (R : Q → Type) (RG : G → Type) (K : Keeps R RG) (w : Wrap K I α β)
  (A : Attacker I Q R α) (p : I → Prog Q R α) o a j k q d h, w.Ok o a k → A.Caps o j q d h → (∀ i, Alike (p i) (A.shadow i)) →
  Same (w.run p) (aside K.ν ((A.wrap w).shadow ())) ∧
  (A.wrap w).Meets (fun _ => false) (Law.Plain (Sum.elim a fun _ => true) · (j * k)) q d 0 ∧
  (((A.wrap w).tree ()).skel = w.first >>= fun y => (A.tree y.1).skel.serve w.host y.2 >>= fun r => w.last r.1 r.2) ∧
  ∀ n, w.Counted o a p n → ((A.wrap w).tree ()).Live (Sum.elim a fun _ => true) A.start (n + k * h)
end Quantum
