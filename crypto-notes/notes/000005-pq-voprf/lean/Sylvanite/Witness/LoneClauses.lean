import Sylvanite.Spec.Leak.Protocol
import Sylvanite.Spec.Final.Client
import Sylvanite.Spec.Final.QuantumSim
import Sylvanite.Spec.Traced.Final.Mode
/-! Single clauses of the games and models, each stated on its own: a change that drops the clause makes the statement false. -/
namespace Sylvanite.Witness.LoneClauses
open Final Final.Scheme Quantum

/-- An accepted session with fewer outputs than inputs does not agree with the function of its key. -/
theorem dropped_output {Q R Leak} (S : Scheme Q R Leak) (ref pk t x) : S.agrees [(ref, pk)] ⟨ref, t, [x], []⟩ = pure false := by
  simp [agrees]

/-- What a discarded attempt shows stays in the leakage. -/
theorem discarded_shows {Q R} (l l') :
    Leak.firstL (Q := Q) (R := R) (fun b : Bool => pure (if b then (l', some ()) else (l, none))) [false, true] =
      pure ((2, l ++ l'), some ()) := rfl

/-- Requests that differ in the proof alone count as one. -/
theorem request_id {P : Params} {C : Consts P} {N Leak} (W) (Y : Parties C N Leak) (Good) (ct π π' : Final.Bytes)
    (h : ct.length = 8 * P.ctWords) : (typed W Y Good).reqId (ct ++ π) = (typed W Y Good).reqId (ct ++ π') :=
  (List.take_left' h).trans (List.take_left' h).symm

/-- There is an instrument with two outcomes. -/
theorem two_outcomes : ∃ I : Instr (Fin 2), I.n = 2 :=
  ⟨{ n := 2, K := fun i => Matrix.single i i 1
     sum := by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.single_mul_single_same, Matrix.conjTranspose_single] }, rfl⟩

/-- A superposition query of the simulator does not read the function of a key that is not corrupt. -/
theorem honest_unread {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q']
    [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)] {M : Reg Q} {Leak : Type} (X : QSim R R' M Leak) (cs p)
    (h : X.reg.D = {.inr p}) (hp : p.1 ∉ cs) (q ψ) :
    ∃ φ, X.exec cs (Comp.ask (.inl (.query q))) ψ = pure ((), φ) := by
  simp only [QSim.exec, Comp.ask, Comp.sim, step, h, Finset.toList_singleton, readAll, if_neg hp]
  exact ⟨_, rfl⟩

open Aeneas Aeneas.Std sylvanite_core Impl Impl.Code in
/-- Upkeep crashes if the key that is made again from the seed has another public key. -/
theorem other_key {O} [Hashing O] (id m k pk r o) (a : (apiWith id m.options).upkeep k = .ok (.Ok pk)) (b : k.key_ref = .ok r)
    (c : withDigest (seedIn k) (api.Server.from_seed_expecting id · r) = .ok (.Ok o)) (h : bytesV o.2.val ≠ pk) :
    (apiMode id m).upkeep k = .fail .panic := by
  change andThen ((apiWith id m.options).upkeep k) _ = _
  rw [a]
  simp [andThen, b, c, h]

end Sylvanite.Witness.LoneClauses
