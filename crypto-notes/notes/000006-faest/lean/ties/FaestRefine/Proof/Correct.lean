import FaestRefine.Proof.Gives
import Faest.Proof.CSMain
import Faest.Proof.Tables.OK
import Potluck.Quantum.SignCorrect
/-! With SHAKE128, the Spec's verifier accepts the signatures of its signer. -/
namespace FaestRefine
open Faest Faest.Ctx
variable {m : Nat} {α : Type} {p : Prog (RO m) α} {a b : α}

def Shake (c : Cache m) : Prop := ∀ q v, c.lookup q = some v → v = Rep3.shakeHash m q

theorem Gives.unique (h : Gives p a) (h' : Gives p b) : a = b := Prog.pure.inj (h.symm.trans h')

theorem Gives.cache (h : Gives p a) : ∃ c, Shake c ∧ evalIn c p = some a := by
  induction p with
  | pure x => exact ⟨[], fun _ _ e => (nomatch e), congrArg some (Prog.pure.inj h)⟩
  | unif => cases h
  | query q k ih =>
    obtain ⟨c, hc, e⟩ := ih _ h
    cases hq : c.lookup q with
    | some v => exact ⟨c, hc, by rw [evalIn, hq, hc q v hq]; exact e⟩
    | none =>
      refine ⟨(q, Rep3.shakeHash m q) :: c, fun q' v e' => ?_, ?_⟩
      · rw [List.lookup_cons] at e'; split at e'
        · cases e'; rw [show q' = q by simpa using ‹(q' == q) = true›]
        · exact hc _ _ e'
      · rw [evalIn, List.lookup_cons_self]; exact (evalIn_ext (Ext.cons hq _) e).1

theorem Gives.of_cache {c : Cache m} (hc : Shake c) (e : evalIn c p = some a) : Gives p a := by
  induction p with
  | pure x => cases e; rfl
  | unif => cases e
  | query q k ih =>
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 e
    exact ih _ (hc q v hv ▸ e)

theorem gives_correct (s v) {k pk msg rho σ} (hk : (model s).validKey pk k = true)
    (h : Gives (signer (model s) v k pk msg rho) (some σ)) : Gives (verifier (model s) v pk msg σ.toBits) true := by
  have ok := faest_OK s _ _ (regenTables_ok s false)
  obtain ⟨c, hc, e⟩ := h.cache
  refine .of_cache hc ?_
  cases v <;> simp only [verifier, verifyBits, verifyBits', Signature.parse_toBits]
  · exact sign_verify ok hk e
  · simp only [signer, sign', Prog.bind_eq, evalIn_bind_eq_some] at e
    obtain ⟨_, h1, _, -, _, -, _, h2, h3⟩ := e
    exact Quantum.Sign.finish_verify ok hk h1 h2 h3

end FaestRefine
