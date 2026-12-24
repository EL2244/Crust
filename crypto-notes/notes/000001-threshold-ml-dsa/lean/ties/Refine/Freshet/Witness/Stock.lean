import Refine.Freshet.Statement.Live
import Refine.Nilas.Proof.Stock.Join
import Refine.Mldsa.Proof.VerifyBase
/-! # Forgers of the standard, and signatures that the judge takes -/
noncomputable section
namespace Refine.Freshet.Code
open Common Fips204 Fips204.Derived MeasureTheory
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Refine.Nilas.Code (Layout Stream standardAt long_blocks fixed_sample fixed_serve_two fixed_read lazy_read ofReal_euf)

theorem fixed_forge {Λ : Layout} {G : Stream} {P P'} (hP : P.Standard G Λ ml65) (B : (Keys.drawing P P').scheme.Forger (Bytes × Bytes))
    (T : Bytes → Long) : Common.fixed (Λ.blocks T) (forgeProg false (Keys.drawing P P').scheme B) True ≤
      Common.fixed T (forgeProg false (standardAt G ml65 T) (toStandard Λ B)) True := by
  obtain ⟨h1, h2, h3⟩ := hP (Λ.blocks T)
  rw [long_blocks] at h1 h2 h3
  rw [← mean_ind_true, ← mean_ind_true]
  simp only [forgeProg, standardAt, Keys.drawing, fixed_bind, fixed_map, fixed_sample, fixed_pure, h1, h3, PMF.pure_map,
    mean_bind, mean_pure]
  refine mean_mono _ fun seed _ => ?_
  rcases e : Refine.Nilas.screened _ (keyGenInternal ml65 (xofOf T G) Mldsa.used (List.ofFn seed)) with _ | ⟨pk, sk⟩
  · exact (mean_le _ fun r _ => (ind_neg fun c => absurd c.1.1.1 (by decide)).le).trans zero_le
  rw [(Option.filter_eq_some_iff.1 e).1]
  refine (mean_mono _ fun r _ => ind_mono fun c => And.intro c.1.2 c.2).trans (le_of_eq (congrArg (mean · _) ?_))
  rw [toStandard, serve_via]
  refine fixed_serve_two ?_ _ _
  rintro (y | m) log
  · rfl
  · simp only [serve_call, SigScheme.oracle, fixed_map, Keys.drawing, fixed_bind, fixed_sample, fixed_pure, h2]
theorem stockForgers : StockForgers := fun Λ G P P' B hP => by
  have e1 : (Keys.drawing P P').scheme.euf World.rom.env B =
      (∫⁻ T, Common.fixed (Λ.blocks T) (forgeProg false (Keys.drawing P P').scheme B) True ∂tables).toReal := by
    simp only [← fixed_read]
    rw [lintegral_fixed, env0, Env.law_random, lazy_read, ← Env.law_random]
    exact forge_eq false _ _ B
  have : IsProbabilityMeasure tables := by unfold tables; infer_instance
  rw [e1, Refine.Nilas.Code.againstStandard]
  refine ENNReal.toReal_mono ?_ (lintegral_mono fun T => (fixed_forge hP B T).trans (ofReal_euf _ T _).ge)
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun T => ?_).trans_eq (lintegral_one.trans measure_univ))
  exact (ofReal_euf _ T _).trans_le (PMF.coe_le_one _ _)

theorem judgeTakes : JudgeTakes := fun X O c M salt σ p z w1 hO hp hs hk e => by
  have v := Fips204.assembleSound ml65 (.inr (.inl rfl)) X _ _ _ _ z w1 σ hk rfl e
  have l : σ.length = 3309 := (Refine.Mldsa.Verifier.verifyMu_needs v).2.1
  refine ⟨p, hp, by rw [List.length_append, hs, l], ?_⟩
  rw [List.take_left' hs, List.drop_left' hs]
  exact (hO.stock ..).2 v

end Refine.Freshet.Code
