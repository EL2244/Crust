import Moulin.Model.Reduction
import Moulin.Proof.ExpandA.Game
/-! # A matrix written into 30 stored streams

This module defines a layer that stands in for three layers at once: a narrowing layer, a layer `U`, and the core
`toCore`. The layer draws the late seed, writes the given matrix `A` once into the 30 streams at that seed's `rho`,
and keeps them in its state. It answers each stream call from this stored table, or from one private stream when the
call is at another `rho`. Each private stream is drawn from the uniform distribution on full streams. Requests of `U`
for a matrix at another `rho` are computed from private streams. The module also states four claims. The first claim
is that this layer has the distribution of the three layers whenever `U` forwards its matrix requests to the oracle.
The second claim is that the bound depends on the core's callers only through their distributions. The third claim is
that the bound holds for the solvers that use this layer. The fourth claim gives limits on the number of calls that
these solvers make. -/
open Common.ExpandA
noncomputable section
namespace Moulin.Proof.Chain.Wide
open Classical Finset Shared.Games Common Moulin.Proof.Box
open Shared.Gauss (Key)
open Common (Layer Gains Sends)
open Common.ExpandA (Spot Full fill expandA narrow widen)
open Moulin.Proof.ExpandA (Patch)
variable {I Q α : Type} {R : Q → Type} (C : Caps) (U : Layer I R α Unit Call.Reply Output)
/-- Gives the answer types of the layer's own calls. A stream position receives a full stream, and any other call receives
the answer of `U` or of the oracle. -/
abbrev Side : Spot ⊕ U.Z ⊕ Ora → Type := Two (fun _ => Full) (Two U.V Ora.Ans)
/-- Translates the calls of `U` composed with the core. Calls of the core pass through unchanged, and other calls go to
`U` or to the oracle. A request for the matrix at `rho₀` goes to the oracle. A request at any other `rho` is computed
by `expandA` from private streams. -/
def streamed (rho₀ : Key) : (y : Chain.Ask ⊕ U.Z ⊕ Ora) →
    Prog (Chain.Ask ⊕ Spot ⊕ U.Z ⊕ Ora) (Two Ask.Reply (Side U)) (Two Ask.Reply (Two U.V Ora.Ans) y)
  | .inl y => .ask (.inl y) .ret
  | .inr (.inr (.a rho)) => if rho = rho₀ then .ask (.inr (.inr (.inr (.a rho)))) .ret
      else expandA (fun p => .ask (.inr (.inl p)) fun u => .ret u.1) rho
  | .inr z => .ask (.inr (.inr z)) .ret
/-- Reads each of the 6 by 5 private streams at `rho` once. It fills each stream with the NTT of the matching entry of `A`
and returns the resulting table. -/
def patch (rho : Key) (A : Mat) : Prog (Spot ⊕ U.Z ⊕ Ora) (Side U) Patch :=
  each 6 fun r => each 5 fun s => .ask (.inl (rho, r, s)) fun u => .ret (ExpandA.fill (ExpandA.ntt (A r s)) u.1)
/-- Runs the first step of `U` on the empty input. The core `toCore C` answers the calls of `U`, and the state of the core
starts from `A`, the late seed `ω` and no further value. It returns the output of `U` and the joint state. -/
def begun (A : Mat) (ω : Omega) : Prog (Chain.Ask ⊕ U.Z ⊕ Ora) (Two Ask.Reply (Two U.V Ora.Ans)) (I × (U.comp (toCore C)).σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (U.first ()).serve ((toCore C).inner U.V) (A, ω, none)
/-- Defines a layer that stands for the narrowing layer, `U` and the core `toCore C` combined. At the start, it draws the
late seed uniformly, writes `A` into the 30 streams at that seed's `rho`, and runs `begun` through `streamed`. It
answers a stream call at that `rho` from the stored table, and a stream call at any other `rho` from a private stream.
It passes every other call to `U` composed with the core, with matrix requests translated by `streamed`. -/
def planted (ok : Q → Prop) : Layer I (ExpandA.Ask.Reply R (ok := ok)) α Mat Ask.Reply Claim where
  σ := (U.comp (toCore C)).σ × Patch
  Z := Spot ⊕ U.Z ⊕ Ora
  V := Side U
  ν := laws (fun _ => unif Full) (laws U.ν Ora.law)
  first A := .draw (unif Omega) fun ω => ((patch U (rhoOf ω) A).via fun z => .ask (.inr z) .ret) >>= fun P =>
    (fun y => (y.1, y.2, P)) <$> (begun C U A ω).via (streamed U (rhoOf ω))
  host
    | .x p, s => if p.1 = rhoOf s.1.2.2.1 then .ret (s.2 p.2.1 p.2.2, s) else .ask (.inr (.inl p)) fun u => .ret (u.1, s)
    | .send c _, s => (fun y => (y.1, y.2, s.2)) <$> ((U.comp (toCore C)).host c s.1).via (streamed U (rhoOf s.1.2.2.1))
  last a s := ((U.comp (toCore C)).last a s.1).via (streamed U (rhoOf s.1.2.2.1))
def Forwards (ask : Key → Q) (read : (rho : Key) → R (ask rho) → Mat) : Prop := ∀ rho s, ∃ back : Mat → R (ask rho),
  U.host (ask rho) s = .ask (.inl (.ora (.a rho))) (fun A => .ret (back A, s)) ∧ ∀ A, read rho (back A) = A
def Plants : Prop := ∀ (I Q α : Type) (R : Q → Type) C (U : Layer I R α Unit Call.Reply Output) ok ask read,
  Forwards U ask read → ∀ A i, Quantum.Same ((toCore C).run (U.run ((narrow I R α ok ask read).run A)) i) ((planted C U ok).run A i)
def boundOn (L : Constants) (a : ℝ) (v : Gains) (M : ℕ) (D : ℕ → Inner) : ℝ := ∑ κ ∈ range C.keys,
  (eTable + psibar a ^ ((1 + C.resharings) / a) * coreBound C L v (34 * (C.opens + M) + 74) (D κ) ^ (1 - 1 / a))
def ByLaw : Prop := ∀ C L a v M B (D : ℕ → Inner),
  (∀ κ i, Quantum.Same ((toCore C).run ((toOne C κ).run B) i) (D κ i)) → bound C L a v M B = boundOn C L a v M D
end Moulin.Proof.Chain.Wide
