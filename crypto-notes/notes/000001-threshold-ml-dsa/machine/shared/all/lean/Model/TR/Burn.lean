import Model.TR.BnD
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist

theorem burn_tri (K : Kem1) [Tb K] : StBurn K := fun c s x σ z Q rid I T k ms al ln => by
  unfold burn
  by_cases b : rid ∈ σ.burnt
  · rw [if_pos b]
    exact Tri.ret ⟨rfl, I, .refl .., rfl, rfl, rfl, rfl, fun r => ⟨.inr, fun q => q.elim (· ▸ b) id⟩, rfl⟩
  rw [if_neg b, if_neg (by rw [ln]; nofun)]
  obtain ⟨_, ω₀, p₀, t₀, e, _⟩ := I.eng _ _ T
  have H : BPre c s x σ z Q rid ω₀ p₀ t₀ := ⟨I, T, k, fun th i ids l => (ms th i ids l).2, al, ln, b, e⟩
  obtain ⟨P, _, _, co, _, _, eq⟩ := I.two_core T
  have nd : ((c.U.par Q.hd).hon (c.U.par Q.hd).places).Nodup := by rw [eq]; exact (places_nodup (I.says co).static.ok).filter _
  refine Tri.bindR (bn_loop H _ σ z _ _ _ nd (fun _ h => h) H.start) fun σ' v ⟨ω, p, t, B⟩ => Tri.ret ⟨rfl, ?_⟩
  have e' : ({ σ' with burnt := rid :: σ'.burnt } : Sh K) = { σ with hs := σ'.hs, burnt := rid :: σ.burnt } := by rw [B.sh]
  rw [e']
  exact ⟨⟨bn_invS H B, bn_invG H B, bn_invI H B⟩, bn_mono H B, rfl, rfl, rfl, rfl, fun _ => List.mem_cons, B.rest.1⟩
end E2E.TR
