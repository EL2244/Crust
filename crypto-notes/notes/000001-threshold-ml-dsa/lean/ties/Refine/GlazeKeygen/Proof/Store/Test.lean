import Refine.Glaze.Game
/-! # The test of a rest on a numbered row -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Mldsa (par)
open Nonce (restOf)

theorem test_listed [glaze.Ext] {r d} (hw : Words64)
    (hr : IsListed r) (ed : params.derive r = ok d) (rest : key.Rest)
    (sz : rest.x.length = (par (setOf r.format)).l + (par (setOf r.format)).k ∧ 1 ≤ rest.scale.val ∧ rest.scale.val ≤ 2520) :
    key.test r d rest ⦃ y => match Listed.check (Listed.rowOf d) (rest.x.val.map ip) rest.scale.val with
      | .ok κ => ∃ T, y = .Ok T ∧ ip T.kappa = κ.1 ∧ Keeps Glaze.Start.reciprocal Glaze.Start.root r d rest T.kappa T ∧ Small 31 (ip T.kappa) ∧
          Nonce.KeyIn (par (setOf r.format)).l (par (setOf r.format)).k (restOf T)
      | .error _ => ∃ e, y = .Err e ⦄ := by
  have good := (Wide.listed_good hr).1.derives
  rw [ed] at good
  obtain ⟨D, S⟩ := (spec_ok _).1 good
  have ef := D.format.1
  have sz' : rest.x.length = (Listed.rowOf d).l + (Listed.rowOf d).k ∧ 1 ≤ rest.scale.val ∧ rest.scale.val ≤ 2520 := by
    simpa only [Listed.rowOf, KeyCheck.rowOf, ef] using sz
  have fit := (Listed.claim.1.1 d rest (Listed.claim.2.2.1 r d (.inr hr) D).1).2.2 r
  rw [if_pos ⟨sz.1, ef.symm, sz.2.1⟩, Listed.verdict, if_pos sz', key.design] at fit
  unfold key.test
  refine spec_bind fit ?_
  rintro (⟨κ, g⟩ | e) h <;> rw [← h] <;> simp only [Listed.told, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  · have P := (passed_of Listed.claim.2.1 Listed.claim.2.2.1 (.inr hr) D S (rest := rest) (by rw [Listed.verdict, if_pos sz']; exact h.symm)).2.2
    refine spec_bind (shaped.1 r d _ κ _ hw P) fun T ⟨keeps, kin, _⟩ => (spec_ok _).2 ?_
    have c2 := keeps.copied.2.1
    refine ⟨T, rfl, by rw [c2], c2 ▸ keeps, ?_, ef ▸ kin⟩
    rw [c2]
    refine small_iff.2 fun i hi => ?_
    have := P.short.le i hi
    rw [← getElem!_pos _ i hi, ip_get! _ _ hi]
    omega
  · simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.Glaze.Play
