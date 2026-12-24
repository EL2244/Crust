import Model.TK.Mid
namespace E2E.TK
set_option linter.unusedSectionVars false
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.SK.N E2E.SK.L E2E.SK.G

theorem rlG (K : Kem1) [Tb K] : StmtRLG K := fun cd U cap np nk cm pr A =>
  ⟨fun named => rforged_mono cd U cap np nk cm named pr _ _ (fun _ _ _ _ I _ h => I.level1 h) A,
   rforged_mono cd U cap np nk cm true pr _ _ (fun _ _ _ _ I fn h => I.level4 fn h) A⟩

theorem goodG (K : Kem1) [Tb K] : StmtGoodG K := fun cd U cap np nk cm named α A fin => by
  refine ⟨?_, fun S => ?_⟩ <;> unfold rplay rprog <;> refine E_mono _ fun E => ?_ <;> rw [Pr_out_bind, Pr_out_bind]
  · refine E_mono_supp fun v hv => ?_
    exact (Hr.via (I := fun s (σ : (boxGSys K cd nk cm true false).σ) => J U s σ.1 ∧ W U s) (fun s q σ ⟨a, b⟩ =>
      (step_hr cap E np s a q).mono fun r t ⟨x, _, z, _⟩ => ⟨z, (b.wake q).step x⟩) (A E) {} v
      ⟨⟨inv_init hv, fun _ h => nomatch h⟩, W.init⟩).E_le fun x t ⟨a, b⟩ => prem_le _ _ (borne a b) _
  · exact E_mono _ fun v => (rinv_all cap E np (A E)).E_le _ _ fun x t I => prem_le _ _ (holds_of_few I) _

theorem noHitG (K : Kem1) [Tb K] : StmtNoHitG K := fun cd U cap np nk cm named α A fin hA =>
  Rat.le_trans (noHit_le cd U cap np nk cm named A fin hA) (goodG K cd U cap np nk cm named α A fin).1

end E2E.TK
