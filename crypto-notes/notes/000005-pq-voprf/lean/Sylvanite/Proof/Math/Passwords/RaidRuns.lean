import Sylvanite.Spec.Passwords.HardenRaid
import Sylvanite.Proof.Math.Passwords.BridgeCostHarden
import Sylvanite.Proof.Math.Passwords.Login.Script
import Sylvanite.Proof.Math.Passwords.Meter
import Sylvanite.Proof.Math.Passwords.EncRun
import Sylvanite.Proof.Math.Passwords.ToolsBytes
/-! Runs of parties over a host whose generator is uniform. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Model Harden Sylvanite.Comp Privacy
variable [Channel]
variable {K St SK α σ : Type}

theorem any (c : Hon K St SK α) : Sp {} (fun _ => True) c 0 :=
  (SP.of_cost (Cost.zero c)).mono_weight fun q => by rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> exact le_rfl

variable {h : ∀ q : Call K St SK, σ → PMF (q.Ans × σ)} (hr : ∀ n t, h (.rand n) t = (bytes n).map (·, t))
include hr

theorem fits (q t) : ∀ o ∈ (h q t).support, q.fit o.1 := by
  rcases q with _ | _ | _ | _
  case rand =>
    intro o ho
    rw [hr] at ho
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact length_bytes hb
  all_goals exact fun _ _ => trivial

omit hr in
theorem exec_bind_le {β γ} {c : Party K St SK β} {k : β → Party K St SK γ} {E : γ → Prop} {ε}
    (hk : ∀ a t, Pr ((k a).exec h t) (fun o => ∃ r, o.1 = .ok r ∧ E r) ≤ ε) (t) :
    Pr ((c >>= k).exec h t) (fun o => ∃ r, o.1 = .ok r ∧ E r) ≤ ε := by
  rw [exec_bind, pr_bind_ex]
  refine ex_le_of_le _ fun ⟨o, _⟩ _ => ?_
  cases o
  · exact (pr_eq_zero (by simp)).trans_le zero_le
  · exact hk ..

end Sylvanite.Pw.Raid
