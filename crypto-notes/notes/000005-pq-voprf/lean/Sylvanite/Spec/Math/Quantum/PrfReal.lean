import Sylvanite.Spec.Math.Quantum.PrfDefs
/-! The real servers for an adversary that hands over its witnesses (game R1 of PrfDefs.lean). -/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type}

/-- A program that asks protocol hashes only. -/
noncomputable def onHQ {α} (c : S.M α) : Comp (Q S QR) (R S RR) α :=
  c.subst fun
    | .inl q => ask (R := R S RR) (.inl q)
    | .inr q => pure (Classical.choice (by rcases q with q | q <;> infer_instance))

variable (sk : Fin u → S.ServerKey)

def keysOf : Keys S u := ⟨fun i => (sk i).kid, fun i => (sk i).full⟩
def symsOf : Syms S u := fun i q => S.P.chi (S.P.tagKey (sk i).coins.k q.1 + q.2)

open Classical in
noncomputable def realSrv : ∀ q : Q S QR ⊕ PQ S u, Comp (Q S QR) (R S RR) (SumR (R S RR) (PR S u) q)
  | .inl q => ask q
  | .inr (.eval i t ct w) => onHQ do
    let some h := S.H.toH (← hash (.ht (sk i).kid t)) | pure none
    if ¬ w.Short (sk i).full h ct then pure none else
    some <$> S.respond (sk i).kid t ct (decrypt (sk i).coins.S ct)
  | .inr (.value i t x) => onHQ (S.direct (sk i) t x)
  | .inr (.corrupt _) => pure ()

end Sylvanite.Suite.QPrf
