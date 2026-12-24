import Faest.Spec.CappedSUF
/-! Intermediate reductions and bounds. They are used in the proofs and not in `Statement.lean`. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-- The inverter for A0. It simulates the random oracle itself. -/
def inverter (A : C.Forger) (pk : PK C.P) : Prog Sig.empty C.Key :=
  let p : Prog C.O C.Key := do
    let ((msg, σ, _), st) ← C.simGame A pk
    let (_, iv, lv) ← C.reopen pk msg σ
    let d : C.Key := σ.d.setWidth _
    let labels := C.labels (C.verifierCols (σ.ch3.setWidth _) σ.c (C.streams iv lv))
    let ms := ⟨iv, labels.map (· ^^^ d)⟩ :: st.recs.map (·.masks)
    pure (((d :: C.candidates st.log ms).find? (C.validKey pk)).getD (.allOnes _))
  (p.simulate lazyRO []).bind fun r => .pure r.1

/-- The inverter for A0 (as `inverter`). It simulates all oracles itself. -/
def sufInverter (A : C.Forger) (pk : PK C.P) : Prog Sig.empty C.Key :=
  let p : Prog C.SprSig C.Key := do
    let ((_, σ, _), st, _, iv, lv) ← C.sufRun A pk
    let d : C.Key := σ.d.setWidth _
    let labels := C.labels (C.verifierCols (σ.ch3.setWidth _) σ.c (C.streams iv lv))
    let ms := ⟨iv, labels.map (· ^^^ d)⟩ :: st.recs.map (·.masks)
    pure (((d :: C.candidates st.log ms).find? (C.validKey pk)).getD (.allOnes _))
  ((p.lift C.sprAnswer).simulate lazyRO []).bind fun r => .pure r.1

noncomputable def sufBound (A : C.Forger) (q : Tag → Nat) (qs : Nat) (η : Rat) : Rat :=
  let h := C.qhatS q qs
  C.advTree η (C.sufTreeAdv A)
    + (1 + η) * (C.advOW (C.sufInverter A) + C.advSPR (C.sprAdv A)
      + (if C.P.em then C.advInj (C.sufInjAdv A)
         else (C.P.tau * min (h .H0) (2 ^ 128) : Nat) / 2 ^ (C.P.lam + 1))
      + C.epsSnd h + C.epsSim (C.qhat q qs) qs + C.epsCol h)

/-- The one-way function encrypts `x, …, x ⊕ (β − 1)`. -/
def OwfIsE (β : Nat) : Prop :=
  C.P.ny = 128 * β ∧ ∀ x k, C.owf x k = ofBits _ (bitsL ((C.owPoints β 0 x).map (C.E k)))

end Ctx
end Faest
