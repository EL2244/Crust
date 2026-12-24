import Moulin.Proof.Majority.Link.ComCoinTop
import MoulinUnaided.Proof.Whole.Crs.CoinMatchTop
open _root_.Common Moulin.Engine MoulinUnaided.Whole.KeyStore
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical Finset
open scoped ENNReal
open _root_.Common (avg Near)
open Shared.Gauss.Tool.Hyb (avg_add avg_const avg_le_one val_le_one)
open Moulin.Engine.Maj.Com (near_avg of_ofReal)
open MoulinUnaided.Whole.SeedLayer (Taking)
variable {G : Setup} {F : Face G} {α τ : Type} {D : Finset (Fin 256)}

theorem played_le {name} {K : Taking F α} {ρ} {k : Supply D G} {gate A h μ} {t : τ} : played name K ρ k gate A h μ t ≤ 1 :=
  avg_le_one _ fun _ => val_le_one _ _ (fun _ _ => PMF.coe_le_one _ _) _ _
theorem near_both {a a' b b' x e s s' : ℝ} (h : Near a' b' x e) (ha : a ≤ a' + s) (hb : b' ≤ b + s') (h0 : 0 ≤ a') (hy : 0 ≤ b' + e)
    (hx : 0 ≤ x) (hs : 0 ≤ s) (hs' : 0 ≤ s') : Near a b x (e + s + s') := by
  unfold Near at h ⊢
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have h2 : √(b' + e) ≤ √(b + (e + s + s')) := Real.sqrt_le_sqrt (by linarith)
  rw [Real.sq_sqrt h0, add_sq, Real.sq_sqrt hy] at h1
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (by linarith)]
  nlinarith
theorem mean_gap (hG : G.Ok) :
    avg (distM 0 (supply D (withTrapdoors D))) (fun k : Supply D G => k.1.gap) ≤ (G.R + 2) * 256 / 2 ^ 257 := by
  have e (p : M (Store D G)) : avg (distM 0 (supply D p)) (fun k : Supply D G => k.1.gap) = mean (distM 0 p) (·.gap) := by
    rw [mean_supply]; simp only [avg_const]; rfl
  exact (e _).trans_le (stored G D hG).2.2.2
theorem step_real {X : Type} {p : PMF X} {a b gap : X → ℝ≥0∞} {c δ : ℝ≥0∞} (n : ℕ) (hb : ∀ k, b k ≤ 1) (g : avg p gap ≤ c) (hc : c ≠ ⊤)
    (hδ : δ ≠ ⊤) (h : ∀ k ∈ p.support, a k ≤ b k + (n * gap k + δ)) : (avg p a).toReal ≤ (avg p b).toReal + (n * c.toReal + δ.toReal) := by
  have h1 := (Hop.avg_le_avg h).trans ((avg_add ..).trans_le (add_le_add le_rfl ((avg_add ..).trans_le
    (add_le_add ((Moulin.Base.mean_mul ..).trans_le (mul_le_mul_right g _)) (avg_const ..).le))))
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one p hb)
  have f1 : (n : ℝ≥0∞) * c ≠ ⊤ := ENNReal.mul_ne_top (by simp) hc
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.add_ne_top.2 ⟨f1, hδ⟩⟩) h1).trans_eq ?_
  rw [ENNReal.toReal_add fin (ENNReal.add_ne_top.2 ⟨f1, hδ⟩), ENNReal.toReal_add f1 hδ, ENNReal.toReal_mul, ENNReal.toReal_natCast]
theorem mean_step (hG : G.Ok) {a b : Supply D G → ℝ≥0∞} (hb : ∀ k, b k ≤ 1) (n m : ℕ)
    (h : ∀ k ∈ (distM 0 (supply D (withTrapdoors D))).support, a k ≤ b k + (n * k.1.gap + m / 2 ^ 512)) :
    (avg (distM 0 (supply D (withTrapdoors D))) a).toReal ≤
      (avg (distM 0 (supply D (withTrapdoors D))) b).toReal + (n * ((G.R + 2) * 256 / 2 ^ 257) + m / 2 ^ 512) := by
  have := step_real n hb (mean_gap hG) (ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (by simp))
    (ENNReal.div_ne_top (by simp) (by simp)) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.ofNat_ne_top] using this
theorem lands_of (names : Names) (loosens : Loosens) (defers : Defers) (boxes : Boxes) (plain : Plain) : Lands :=
  fun G F α D name gate K ρ o A v M hG hρ hN hL hP hv hM => by
  have h := near_avg (distM 0 (supply D (withTrapdoors D))) (fun k => played_le) (fun k => played_le)
    (le_max_left 0 _) (le_max_left 0 _) fun k _ =>
      (boxes G F α D name gate K ρ o A v M hG hρ hN hL hP hv hM k).mono (le_max_right _ _) (le_max_right _ _)
  have h1 := mean_step (D := D) hG (b := fun k => atBox name K ρ k gate A false) (fun _ => played_le) (3 * ρ.nb) 0 fun k hk =>
    (names G F α D name K ρ k gate A hG hρ hN hk).trans ((loosens G F α D name K ρ k gate A hG hρ hN hk).1.trans
      (add_le_add (defers G F α D name K ρ k gate A hG hρ hN hk).1 (by simp)))
  have h2 := mean_step (D := D) hG (b := fun k => atIdeal name K ρ k gate A false pledges) (fun _ => played_le) (3 * ρ.nb) (9 * ρ.nb ^ 2)
    fun k hk => (matches' G F α D name K ρ k gate A hG hρ hN hk).trans ((add_le_add ((defers G F α D name K ρ k gate A hG hρ hN hk).2.trans
      (loosens G F α D name K ρ k gate A hG hρ hN hk).2) le_rfl).trans_eq (by push_cast; rw [add_right_comm, add_assoc, add_comm (_ / _)]))
  have h3 := near_both h h1 h2 ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg (le_max_left ..)) (le_max_left ..)
    (by positivity) (by positivity)
  beta_reduce
  rw [stage_eq, show Game.chance _ _ = _ from of_ofReal (plain G F α D name K ρ gate A)]
  exact h3.mono le_rfl (le_of_eq (by push_cast; ring))
end MoulinUnaided.Whole.CrsLayer.Land
