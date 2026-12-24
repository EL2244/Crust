import Graupel.Proof.Tamper.Phases
open Common.Hop
/-! # Graupel after a tampered key generation: the outcome of an attempt is drawn before w -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common Graupel.Proof Graupel.Proof.Sign Phase
open Graupel.Proof.Hops.Core (avg_mul avg_add)
open Graupel.Proof.Two.Sign (avg_holders)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood

theorem Phase.worth_early (B k) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) :
    worth .hidden B k ≤ .ofReal phi ^ caps.tries * worth .early B k := by
  refine (lazy_le _ _ (running call (fun d => code caps engine.toEngine .early (d.move k)) k.pk (B k.given)) (pure false)
    (.ofReal phi ^ caps.tries) 0 fun g => ?_).trans (by simp [lazy_pure, worth])
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [fixed_running, fixed_running, ← add_zero (_ * _)]
  refine upto_le _ fun d q => ?_
  rw [add_zero, run, run, fixed_run, fixed_run]
  refine val_le_scaled (Twins engine.toEngine) (left caps engine.toEngine) (fun o s t h => ?_)
    (twins_step caps engine.toEngine g (d.move k) T G) _ _ _ ⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩
  have y (s : Cover) := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s
  rw [(yields_forges _ _ o s (y s.2)).fixed, (yields_forges _ _ o t (y t.2)).fixed, h.set, h.mus]
  exact le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_phi))
theorem hop13 : Hop13 := fun B => by
  have pos : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have fin := ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := caps.tries) (ENNReal.ofReal_ne_top (r := phi))) (worth_top .early B)
  rw [tried_eq _ fun _ => rfl, tried_eq _ fun _ => rfl, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_ofReal phi_nonneg,
    ← ENNReal.toReal_pow, ← ENNReal.toReal_mul, ← ENNReal.toReal_add fin ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ?_
  have bad : avg (Two.Sign.holders engine) (fun k => rough k.pk.A) ≤ .ofReal eSmooth := by
    rw [avg_holders]; simp only [avg_const]
    refine le_of_eq_of_le ?_ smooth_few
    rw [chance, PMF.toOuterMeasure_apply]
    exact tsum_congr fun A => by by_cases s : Smooth A <;> simp [s, rough]
  refine le_trans ?_ (add_le_add_right bad _)
  rw [← avg_mul, ← avg_add, avg_holders, avg_holders]
  refine avg_le_avg fun rho _ => avg_le_avg fun A _ => avg_le_avg fun s _ => avg_le_avg fun γ _ => avg_le_avg fun D _ => ?_
  unfold rough; split_ifs with G
  exacts [(worth_early B _ rfl G).trans le_self_add, (PMF.coe_le_one ..).trans le_add_self]
end Graupel.Tamper
