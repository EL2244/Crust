import Sylvanite.Spec.QuantumThin
/-! The thin extractor when a failed read or extraction is reported and the run goes on. -/
namespace Sylvanite.ProofSys.Thin
open Quantum
variable {St Ctx Wit Z α : Type} {P : ProofSys St Ctx Wit} (E : P.Thin) {RZ : Z → Type}
  (rd : ∀ q, Comp Z RZ (P.R q)) (pk : E.T → Comp Z RZ (Option E.D))
  (ms : (Part (fun _ : E.T => E.D) → E.Tab) → Comp Z RZ E.Tab)

/-- A query of the proof system. `rd` reads an outer input and `pk` an inner one, which can fail. -/
def tryRead (q : P.Q) : Comp Z RZ (Option (P.R q)) :=
  (E.src q).elim (some <$> rd q) fun t => Option.map (E.val q) <$> pk t

/-- The same with a fixed value after a failure, which is reported. -/
noncomputable def tryOwn (q : P.Q) : Comp Z RZ (P.R q × Bool) :=
  (E.src q).elim ((·, true) <$> rd q) fun t =>
    (fun o => (E.val q (o.getD (Classical.arbitrary _)), o.isSome)) <$> pk t

/-- Verification and extraction, measuring by `ms`. `none` is a failure; `some none` rejects. -/
def tryCheck (st : St) (ctx : Ctx) (π : P.Proof) : Comp Z RZ (Option (Option Wit)) :=
  (P.verify st ctx π).simE (fun q (u : Unit) => Option.map (·, u) <$> E.tryRead rd pk q) () >>= fun
    | none => pure none
    | some (false, _) => pure (some none)
    | some (true, _) => (E.aux st π).subst rd >>= fun xs =>
      (fun W => (E.fin st ctx W).map some) <$> ms (E.ext st ctx π xs)

end Sylvanite.ProofSys.Thin
