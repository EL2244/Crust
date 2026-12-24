import Quantum.Statement.Built
import Common.Prog
import Common.Oracle
/-! # A function that is independent on few points serves for a private random function

A reduction may hold a random function of its own. Zhandry (Crypto 2012, and Lemma 4.1 of the thesis) shows that a
function with independent uniform values on each set of 2 q points serves exactly. WiseServes states this for the trees
that Builds gives, and Polys gives such functions with a key of 2 j q + N field elements. The price of evaluating one is not counted here.

Limits. A key has countably many values of positive chance, so from degree 2 on Wise asks that finitely many points have
two values or more. This file does not cut an infinite domain to a finite one. Polys gives values in one field with at
least as many elements as points. A host that fills a table at calls is not still, and is not covered. -/
noncomputable section
namespace Quantum
open Classical Common
/-- For a key drawn from ω, the table has uniform independent values on each set of at most D points. -/
def Wise {Z κ : Type} {V : Z → Type} [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (ω : PMF κ) (tab : κ → (z : Z) → V z)
    (D : ℕ) : Prop := ∀ T : Finset Z, T.card ≤ D → ω.map (fun k (z : T) => tab k z) = unif ((z : T) → V z)
/-- The tree has q slots with routines of j calls, and at most N classical calls of its own oracles on live branches.
Under each host that is still at the calls that a marks, keyed tables give the law of random oracles. -/
def WiseServes : Prop := ∀ (G Z κ α σ : Type) (RG : G → Type) (V : Z → Type) [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
  (S : Regs) (t : Tree S (G ⊕ Z) (Two RG V) α) ψ a c (j q d N : ℕ) (ω : PMF κ) tab (host : (x : G) → σ → PMF (RG x × σ)) s,
  mass ψ = 1 → t.Caps (fun _ => false) (Law.Plain (Sum.elim a fun _ => true) · j) q d 0 → (∀ z, c (.inr z)) →
  t.Live c ψ N → Wise ω tab (2 * j * q + N) → Still a host →
  lawWith host (aside (fun z => unif (V z)) (t.shadow ψ)) s = ω.bind fun k => lawWith host (fixSide (tab k) (t.shadow ψ)) s
/-- Polynomials of degree below D over a finite field, read at points with distinct codes, with a key of D elements. -/
def Polys : Prop := ∀ (F Z : Type) [Field F] [Fintype F] (e : Z → F) (D : ℕ), Function.Injective e →
  Wise (V := fun _ => F) (unif (Fin D → F)) (fun k z => ∑ i, k i * e z ^ (i : ℕ)) D
end Quantum
