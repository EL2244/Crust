import Sylvanite.Spec.Math.Quantum.PrfExp
import Sylvanite.Spec.Math.Quantum.AlgCost
import Sylvanite.Spec.Lemmas.Math.Quantum.PrfGateDefs
import Sylvanite.Spec.Math.Quantum.PrfWit
import Sylvanite.Spec.Lemmas.Math.Quantum.ChainReal
import Sylvanite.Spec.Select
import Sylvanite.Spec.Math.Quantum.PrfInto
/-! The witness game on one key as an experiment with calls for the symbols. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite

namespace Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} (K : Keys S u) (G : Syms S u) (n : Fin u)

abbrev SM (S : Suite) (RR : QR → Type) :=
  Comp (Q S QR ⊕ S.SymQ) (SumR (R S RR) fun _ => S.P.F)

/-- A program on the symbols of key `i`; those of key `n` come from calls. -/
def onKey (i : Fin u) {β} (c : S.Sym β) : SM S RR β :=
  if i = n then liftR c else c.subst fun q => pure (G i q)

open Classical in
/-- `witSrv` with calls for the symbols of key `n`. -/
noncomputable def symSrv : ∀ q : Q S QR ⊕ PQ S u, WSt S u →
    SM S RR (SumR (R S RR) (PR S u) q × WSt S u)
  | .inl q, s => (·, s) <$> liftL (ask q)
  | .inr (.eval i t ct w), s => do
    let some h := S.H.toH (← liftL (askH (.ht (K.kid i) t))) | pure (none, s)
    if ¬ w.Short (K.full i) h ct then pure (none, s) else
    match s.1.lookup ((i, t), ct) with
    | some r => pure (some r, s)
    | none => do
      let c ← onKey G n i (forFin fun j => S.symbol h (w.mu j) (w.gamma (K.full i) ct j))
      let y := fun j => c (S.P.main j)
      let hc ← if S.P.nChk = 0 then pure none else
        some <$> liftL (askH (.hc (K.kid i) t ct y (S.P.fold fun j => c (S.P.chk j))))
      pure (some ⟨y, hc⟩, (((i, t), ct), ⟨y, hc⟩) :: s.1, s.2)
  | .inr (.value i t x), s => do
    let some h := S.H.toH (← liftL (askH (.ht (K.kid i) t))) | pure (none, s)
    let a := S.H.toX (← liftL (askH (.h1 (K.kid i) t x)))
    let v ← onKey G n i (ask (h, a))
    if a = 0 ∨ v = 0 then pure (none, s.1, some (i, t, x)) else
    (fun o => (some o, s)) <$> liftL (askH (.h2 (K.kid i) t x v))
  | .inr (.corrupt _), s => pure ((), s)

variable {M : Reg (Q S QR)} {α : Type}

open Classical in
/-- The game, won if `E` holds of the result. -/
noncomputable def witExp (B : Adv S u RR M α) (E : α → Prop) :
    Exp (R S RR) M S.SymQ fun _ => S.P.F :=
  (fun o => decide (E o.1)) <$> B.sim (onCalls (symSrv K G n)) ([], none)

end Suite.QPrf
end Sylvanite
