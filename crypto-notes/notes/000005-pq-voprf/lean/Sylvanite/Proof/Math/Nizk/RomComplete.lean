import Sylvanite.Spec.Lemmas.Math.Nizk.RomComplete
import Sylvanite.Proof.Math.Nizk.Natural
import Sylvanite.Proof.Math.Privacy.Close
/-! Completeness of the compiled proof system. -/
namespace Sylvanite.Nizk
open Merkle
variable {St Wit Coins Msg Part Leaf X D : Type} (P : Iop St Wit Coins Msg Part Leaf X)

variable [Inhabited D] [DecidableEq D] {Rel : St → Wit → Prop}

variable [DecidableEq (Q St Msg Leaf D)] [Nonempty X]

/-- On any log that answers all queries of the prover and of the verifier, the verifier accepts. -/
theorem Iop.evalLog_verify_prove (hc : P.Complete Rel)
    (hpos : ∀ x S, P.pos x = some S → S ≠ [] ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < 2 ^ P.logN)
    (L : Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)) {st w c π b} (hw : Rel st w)
    (e : L.evalLog (P.prove romOracle st w c) = some (some π))
    (e' : L.evalLog (P.verify romOracle st π) = some b) : b = true := by
  let O : Oracle Id St Msg Leaf D X :=
    ⟨fun q => (L.get (.inl q)).getD default, fun q => (L.get (.inr q)).getD (Classical.arbitrary X)⟩
  have hO : Oracle.Rel simTotal (logOracle L) O :=
    ⟨fun q a (h : L.get (.inl q) = some a) => by simp [O, h, Id.run],
     fun q a (h : L.get (.inr q) = some a) => by simp [O, h, Id.run]⟩
  rw [evalLog_prove] at e
  rw [evalLog_verify] at e'
  rw [← hO.verify P st π b e']
  exact P.verify_prove hc hpos O hw (hO.prove P st w c _ e)

/-- With the lazily sampled oracle: after the prover has output `π` and any further queries have
been made, the verifier accepts `π` with certainty. -/
theorem Iop.run_verify_prove (hc : P.Complete Rel)
    (hpos : ∀ x S, P.pos x = some S → S ≠ [] ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < 2 ^ P.logN)
    {Dq : ∀ q, PMF (Ans St Msg Leaf D X q)} {L₀ L₁ L₂ st w c π} (hw : Rel st w)
    (e : (some π, L₁) ∈ ((P.prove romOracle st w c).run (ro Dq) L₀).support)
    (hL : Extends L₁ L₂) :
    ∀ o ∈ ((P.verify romOracle st π).run (ro Dq) L₂).support, o.1 = true := fun o ho =>
  P.evalLog_verify_prove hc hpos o.2 hw
    (evalLog_mono (hL.trans (run_extends ho).1) (run_evalLog (det_prove P st w c) e))
    (run_evalLog (det_verify P st π) ho)

end Sylvanite.Nizk
