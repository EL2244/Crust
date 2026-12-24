import Sylvanite.Spec.QuantumTree
import Sylvanite.Spec.QuantumStart
import Sylvanite.Spec.Final.QClaims
/-!
The form of the reductions behind one-more unforgeability in the quantum random-oracle model. They
draw a challenge key, publish it by a classical program on a table of strings, and run a forger
once against `playR` on two sorted lists. `Data.thin` and `Data.forger` name every part.

The counts are of operations, not of time. Not counted: the adversary's own instruments, random
words, and the classical work of the named programs (KeyGen, verifier, server, parsing, caches,
leakage).
A superposition query looks up both classical tables, a read scans a list, and a measurement walks
the tree and interpolates in superposition. Also not counted: the tests whether a string lies in
`M.D`, the orders of the lists, and the workspace of these circuits.
-/
open ENNReal Matrix
namespace Sylvanite

namespace Cost
/-- The advantages of the programs built on `play`, one for each column and one for the PRF. -/
noncomputable def hardSum (P : Params) (play : Play P) : ℝ≥0∞ :=
  ∑ i, mlweAdv P (Consts.cbdElt P) (Fin P.n) (redB play i)
    + ∑ j, mlweAdv P (Consts.cbdElt P) (Fin P.n ⊕ Fin P.m) (redUV play j) + prfAdv P (redPrf play)

/-- Counts the operations that can add an entry to a table. -/
def wEntry {X : Type} : TOp ⊕ X → ℕ
  | .inl (.hash _) => 1
  | .inl (.priv _) => 1
  | .inl (.put ..) => 1
  | _ => 0
end Cost

namespace Final
open Quantum Seeding Bridge Cost Scheme Model
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes)

/-- The fixed parts: the encoding of queries and how they are read, the extractor, a KeyGen attempt
on `digestWords` words with the rule `Y.shared` for its strings, and the program that publishes a key. -/
structure Thin where
  β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R
  read : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)
  E : (C.suite N).cl.Thin
  Y : Parts (C.suite N)
  attempt : List Word → Comp Bytes (RB Bytes Block) Bool
  pub : P.MatA → P.PubMat → U (C.suite N) (Option (C.suite N).Pub)

variable {C N} (U : Thin C N) {M : Reg Bytes}

/-- Forgers that hold `M`, hash strings and typed queries, and call one server. -/
abbrev Thin.Forger (M : Reg Bytes) := TypedForger ((Qrom M).via U.β.lower)

/-- Up to `P.keyTries` attempts. The first that succeeds is forgotten and the key is published; if
all fail, the result is `none`. -/
noncomputable def Thin.start (A : P.MatA) (mat : P.PubMat) :
    Cost.U (C.suite N) (Option (C.suite N).Pub) :=
  tries U.Y U.attempt (pure true) P.keyTries >>= fun b => if b then U.pub A mat else pure none

/-- The experiment for the key `k`. -/
noncomputable abbrev Thin.body (B : U.Forger M) (k : (C.suite N).Pub) :=
  playR U.β U.E U.read k (B k.pk k.π)

variable {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] (κ₁ : (carve U.β U.E).dom M ↪ K₁)
  (κ₂ : M.D ↪ K₂)

/-- The game of the reductions, on lists of at most `2 T + 1` entries. It asks for the symbol of
`(h, x)` at `x + h k₁`. -/
noncomputable def Thin.play (T : ℕ) (B : U.Forger M) : Cost.Play P := fun k₁ A mat =>
  Comp.coin ((U.start A mat).run (semG fun _ => 0) {}) >>= fun o => o.1.elim (pure false) fun k =>
    (Algo.den ((carve U.β U.E).algo (Carve.dom_dom _ M) κ₁ κ₂ (2 * T + 1) (2 * T + 1) (U.body B k)
      o.2.pub)).subst fun q => Comp.ask (q.2 + q.1 ⬝ᵥ k₁)

/-- Resources: `size` hashes and writes before the forger starts, then at most `T` superposition
queries, `ops` queries, reads and measurements in all, `e` measurements and `syms` calls for
symbols. `Thin.Uses.runs` says what this means for the lists and tables. -/
structure Thin.Uses (B : U.Forger M) (size T ops e syms : ℕ) : Prop where
  start : ∀ A mat, (U.start A mat).Cost wEntry size
  quiet : ∀ A mat, (U.start A mat).Cost (Sum.elim (fun _ => 0) fun _ => 1) 0
  queries : ∀ k, (U.body B k).Cost (fun | .inl (.inl (.inl (.query _))) => 1 | _ => 0) T
  ops : ∀ k, (U.body B k).Cost (fun | .inl (.inl (.inl (.act _))) => 0 | .inl _ => 1 | _ => 0) ops
  meas : ∀ k, (U.body B k).Cost (fun | .inl (.inr _) => 1 | _ => 0) e
  syms : ∀ k, (U.body B k).Cost (Sum.elim (fun _ => 0) fun _ => 1) syms

/-- At any prices `p` of instruments and superposition queries and `v` of classical reads of long
strings or strings of a spare kind, the experiment costs no more than `A`. -/
def Thin.Plain {G RG α} (B : U.Forger M) (A : (Qrom M).Adv G RG α) : Prop :=
  ∀ (p : Op (RB Bytes Block) M → ℕ) (v : Bytes → ℕ) m,
    A.Cost (fun | .inl (.inl o) => p o | .inl (.inr b) => if Used b then 0 else v b | _ => 0) m →
    ∀ k, (U.body B k).Cost (fun
      | .inl (.inl (.inl o)) => p o
      | .inl (.inl (.inr (.inr b))) => if Used b then 0 else v b
      | _ => 0) m

/-- A forger and the adversary that it runs; claims build it by `Thin.reds` only. -/
structure Thin.Red (U : Thin C N) (κ₁ : (carve U.β U.E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂) (Leak : Type) where
  B : U.Forger M
  A : (Qrom M).Adv Srv (Srv.Ans Leak) Forgery

noncomputable instance Thin.Red.qred {Leak} : QRed (U.Red κ₁ κ₂ Leak) (C.suite N) where
  adv r T := hardSum P (U.play κ₁ κ₂ T r.B)
  uses r e v T := U.Uses r.B (2 ^ 42) T (2 ^ 32 * T) e ((2 * P.nMain + P.nChk) * e + v + 1) ∧
    U.Plain r.B r.A

/-- The reductions of this form for the forger `red u A`. -/
def Thin.reds {Leak : Type} (red : ℕ → (Qrom M).Adv Srv (Srv.Ans Leak) Forgery → U.Forger M) (u : ℕ)
    (A : (Qrom M).Adv Srv (Srv.Ans Leak) Forgery) : U.Red κ₁ κ₂ Leak := ⟨red u A, A⟩

abbrev Thin.Unforgeable {Leak : Type} (Γ : Play (Qrom M) Leak)
    (S : Scheme Bytes (RB Bytes Block) Leak) (k : Numbers)
    (red : ℕ → (Qrom M).Adv Srv (Srv.Ans Leak) Forgery → U.Forger M) (g : ℕ) : Prop :=
  QUnforgeable Γ S k (U.reds κ₁ κ₂ red) g

/-- The forger: it guesses one of `u` keys, runs the others, parses strings and answers repeated
requests from a cache. -/
noncomputable def Data.forger (D : Data C N) {Leak : Type} (f : ℕ → Leak) (u : ℕ)
    (A : (Qrom M).Adv Srv (Srv.Ans Leak) Forgery) : TypedForger ((Qrom M).via D.β.lower) :=
  cache D.W Data.emptyTag ((typed D.W (attempts D.W) D.Good).fresh.guess (u - 1 + 1)
    (upA D.β.lower (fun b => Comp.ask (R := SumR (RB Bytes Block) (C.seeding N).R) (.inl b))
      (seeing (Srv.relabel f) A)))

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F] {c : Nizk.ClientCfg P F}
  {k : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c k))

/-- The parts for a suite; `g` and `b` are the constants of the simulator's Gaussian sampler. -/
@[reducible] noncomputable def Data.thin (pk : c.Picks) (g : List ℕ) (b : ℕ) (a : Fin P.keyTries) :
    Thin C (proofs C.hashes c k) where
  β := D.β
  read q := lazyRead D.β (.inr q)
  E := c.thin C.hashes pk
  Y := C.parts c k (k.J * (gaussTries * (g.length + 1))) (gaussZ P.q k.J g b)
  attempt := tryL D.β a
  pub := pubS D.β (k.J * (gaussTries * (g.length + 1))) (gaussZ P.q k.J g b)

end Final
end Sylvanite
