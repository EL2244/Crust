import MoulinTracked.Proof.Game.Game
import Moulin.Proof.Lines.Chain.Stock
import Moulin.Proof.Rejection.InterD
import Moulin.Proof.Rejection.Units
open MoulinTracked.Proof.Closing MoulinTracked.Proof.Game MoulinTracked.Proof.Signs Moulin.Proof.Nonce
noncomputable section
namespace Moulin.Proof.Lines.Stock
open MeasureTheory Finset Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Outcomes Moulin.Proof.Outcomes.Blocks MoulinTracked.Rejection
open Moulin.Proof.Lines.Chain (Rejects law21 Constants)
open scoped ENNReal
attribute [local instance] kit

def W : PSrc Unit Block (Fin 11264) :=
  ⟨fun _ => 1, fun _ => zero_le_one, by simp, fun _ => srcG law rho Nonce.mixer⟩

theorem mixed_eq (b : Block) (g : Fin 11264) : Moulin.Block.mixed b g = b.nonce g := by
  simp only [Moulin.Block.mixed, Block.nonce, Moulin.Rejection.Bridge.mixer_eq, Moulin.Rejection.Bridge.value_eq]
  rfl

theorem tie : Tie (H := 11264) (Kit.src (self := kit)) W rho fun _ b g => b.nonce g where
  fits := by show 2816 * 4 ≤ 11264; norm_num
  var_pos := Kit.var_pos
  split_pos := Kit.split_pos
  rho_pos := Real.sqrt_pos.2 (by norm_num)
  rho_sq := by
    rw [rho, Real.sq_sqrt (by norm_num)]
    show (160 / 161 : ℝ) = (160 : ℝ) / ((160 : ℝ) + 1)
    norm_num
  u _ _ := rfl
  w _ _ _ := rfl
  x a s g := by
    rw [show (W.S a).x s g = _ from Moulin.Rejection.Bridge.src_x s g, Moulin.Rejection.Bridge.κ,
      Moulin.Rejection.Bridge.alpha_eq, mixed_eq]
    rfl
  nonce _ _ _ := rfl

theorem procP_unit {ι J V D β A₀ Ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Countable V] [Fintype D]
    [Fintype β] [DecidableEq β] [MeasurableSpace A₀] [Fintype Ξ] {Y : Layout ι J} (W : PSrc Unit Ξ ι) (hu : W.u () = 1)
    (ρ : ℝ) (A : β → ActsD Y V D) (μ : Measure A₀) (ch : ∀ t, HsD (A₀ × (β → Unit)) D ι t → Ad.Move β J V)
    (hch : ∀ t, Measurable (ch t)) (T : ℕ) :
    procP W ρ A μ ch hch T = procB (W.S ()) ρ A (μ.map fun a => (a, fun _ => ())) ch hch T := by
  unfold procP
  rw [Fintype.sum_unique]
  simp only [hu, prod_const_one, ENNReal.ofReal_one, one_smul]
  rfl

theorem exact : Bounded (Kit.src (self := kit)) 0.06273 ⊤ (fun n Q ε =>
    ENNReal.ofReal ((s0q : ℝ) ^ min n Q * (sigq : ℝ) ^ Q) ^ (1 / ((512 : ℕ) : ℝ)) * ε ^ (511 / 512 : ℝ) +
      (min n Q : ℕ) * ENNReal.ofReal epsq) fun _ _ => True := by
  refine bounded_of tie fun k hk A _ n O B hB A₀ _ μ _ ch hch hL T M _ hM E hE => ?_
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : IsProbabilityMeasure (μ.map fun a => (a, fun _ : Fin n => ())) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk measurable_const).aemeasurable).2 inferInstance
  have h := blocks (β := Fin n) (Fintype.card_fin _) flat_mixer (Fintype.card_fin 4).le
    (fun i => by have := (hB i).1; positivity) (fun i => by have := (hB i).1; have := (hB i).2.1; nlinarith)
    (fun i => by have := (hB i).1; linarith) (fun i => by have := (hB i).1; linarith) (fun _ => by positivity)
    (fun _ => le_rfl) (fun i => (hB i).2.2.1) _ (μ.map fun a => (a, fun _ => ())) ch hch hL T M hM E hE
  rw [procP_unit W rfl, procP_unit W rfl]
  rw [Fintype.card_fin, show (((512 : ℕ) : ℝ) - 1) / (512 : ℕ) = 511 / 512 by norm_num] at h
  exact h

theorem rejects : Rejects law21 := by
  have a1 : (1 : ℝ) ≤ s0q := by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ s0q)
  have a2 : (1 : ℝ) ≤ sigq := by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ sigq)
  have cast {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := (Rat.cast_le (K := ℝ)).2 h
  have b1 : (s0q : ℝ) ≤ 1 + 1 / 2 ^ 63 := by have := cast (by decide +kernel : s0q ≤ 1 + 1 / 2 ^ 63); push_cast at this; exact this
  have b2 : (sigq : ℝ) ≤ 1 + 1 / 2 ^ 60 := by have := cast (by decide +kernel : sigq ≤ 1 + 1 / 2 ^ 60); push_cast at this; exact this
  have b3 : (epsq : ℝ) ≤ 1 / 2 ^ 199 := by have := cast (by decide +kernel : epsq ≤ 1 / 2 ^ 199); push_cast at this; exact this
  refine ⟨by norm_num [law21], by norm_num [law21], by norm_num [law21], by norm_num [law21], fun n Q => min_le_left _ _, ?_⟩
  refine Bounded.mono exact (fun _ _ _ => trivial) fun n Q ε _ => ?_
  simp only [Constants.bound, law21]
  rw [show (((512 : ℕ) : ℝ) - 1) / (512 : ℕ) = 511 / 512 by norm_num]
  have : (0 : ℝ) ≤ s0q := by linarith
  have : (0 : ℝ) ≤ sigq := by linarith
  gcongr
end Moulin.Proof.Lines.Stock
