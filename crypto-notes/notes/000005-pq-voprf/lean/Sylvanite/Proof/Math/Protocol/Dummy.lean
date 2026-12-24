import Sylvanite.Spec.GamesObserve
import Sylvanite.Proof.Math.Protocol.Watch
import Sylvanite.Proof.Math.Protocol.Final
/-!
Lemmas for the indistinguishability of real and all-dummy requests: a query bound for `dummyAttempt` and a closeness
bound for retries.
-/
open PMF ENNReal
namespace Sylvanite.Suite
open Privacy Poprf
open Sylvanite.Comp hiding pure
variable {S : Suite} {α : Type} {X : S.cl.Sim} {cp cv : ℕ} {δ : ℕ → ℝ≥0∞} {ε₂ : ℝ≥0∞}

namespace Dummy

theorem qb_attempt (hC : S.cl.Costs cp cv) (ck tag h) : (S.dummyAttempt ck tag h).QBound cp := by
  refine .bind0 (.coin _ 0) fun c => ?_
  split
  · refine .bind (m := 0) (hC.prove ..) fun π => ?_
    split
    · split_ifs <;> exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

section
variable (hZ : X.ZK (fun _ _ _ => True) cp δ) (hS : S.ShortWhp ε₂) {ck : S.ClientKey}
  {h : Fin S.P.e → S.P.F} (hh : ∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) (tag : S.H.Tag)
include hZ hS hh

theorem retry_close (hC : S.cl.Costs cp cv) {T T₁ : ℕ} (n : ℕ) (L : S.cl.L)
    (hT : L.length + n * cp + T₁ ≤ T)
    (D : ℕ × Option (S.Request × (S.P.Slot → S.P.F)) → Comp S.cl.Q S.cl.R Bool)
    (hD : ∀ o, (D o).QBound T₁) :
    Close (geo (S.failMax T + (δ T + ε₂)) n * (δ T + ε₂))
      (((retryN (S.dummyAttempt ck tag h) n >>= D).run S.cl.ro L).map Prod.fst)
      ((retryP (S.simAttempt X ck tag h) n L).bind fun o =>
        ((D o.1).run S.cl.ro o.2).map Prod.fst) := by
  induction n generalizing L D with
  | zero => simp [retryN, retryP, Close.refl, geo]
  | succ n ih =>
    rw [add_mul, one_mul] at hT
    let D' : Option (S.Request × (S.P.Slot → S.P.F)) → Comp S.cl.Q S.cl.R Bool := fun
      | some a => D (1, some a)
      | none => retryN (S.dummyAttempt ck tag h) n >>= fun r => D (r.1 + 1, r.2)
    have hD' : ∀ o, (D' o).QBound T := fun
      | some a => (hD _).mono (by omega)
      | none => Cost.bind' (retryN_qbound (qb_attempt hC ..) n) (fun _ => hD _) (by omega)
    have e : retryN (S.dummyAttempt ck tag h) (n + 1) >>= D = S.dummyAttempt ck tag h >>= D' := by
      simp only [retryN, bind_assoc]
      congr 1; funext o
      cases o <;> simp [D']
    rw [e, geo_succ, add_mul, one_mul, mul_assoc, retryP, PMF.bind_bind]
    refine (attempt_close hZ hS hh tag L (by omega) D' hD').trans
      (Close.retry_step (simAttempt_fails hZ hS hh tag L (by omega)) (fun o ho hn => ?_) fun o hn => ?_)
    · have hl := simAttempt_length hZ ck tag h L o ho
      obtain ⟨_, L'⟩ := o
      obtain rfl := hn
      simp only [PMF.bind_map, Function.comp_def]
      exact ih L' (by simp only at hl; omega) (fun r => D (r.1 + 1, r.2)) fun _ => hD _
    · obtain ⟨_ | a, L'⟩ := o
      · exact absurd rfl hn
      · simp [D']
end

end Dummy
end Sylvanite.Suite
