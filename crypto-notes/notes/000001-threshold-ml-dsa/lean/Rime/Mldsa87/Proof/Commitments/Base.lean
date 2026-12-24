import Rime.Mldsa87.Proof.Commitments.Spec
import Rime.Mldsa87.Proof.Lemmas.Part3TokBase
open Rime.Lemmas.Tokens
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF piPMF_apply)
variable {α β : Type}

theorem Ex_bias {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ≥0∞) :
    Ex (bias p) f = ENNReal.ofReal p * f true + ENNReal.ofReal (1 - p) * f false := by
  have h : bias p = bern (ENNReal.ofReal p) := rfl
  rw [h, Ex_bern _ (ENNReal.ofReal_le_one.2 h1), ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
theorem Ex_mix {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (μ ν : PMF α) (f : α → ℝ≥0∞) :
    Ex (mix p μ ν) f = ENNReal.ofReal p * Ex μ f + ENNReal.ofReal (1 - p) * Ex ν f := Tokens.Ex_mix h0 h1 μ ν f
theorem mix_apply {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (μ ν : PMF α) (a : α) :
    mix p μ ν a = ENNReal.ofReal p * μ a + ENNReal.ofReal (1 - p) * ν a := Tokens.mix_apply h0 h1 μ ν a
theorem Ex_ne_top (p : PMF α) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : Ex p f ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (Ex_le_const p h)
theorem ind_mul_le (P : Prop) (x : ℝ≥0∞) : ind P * x ≤ x := by
  unfold ind; split_ifs <;> simp
theorem Ex_split (ν : PMF α) (P : α → Prop) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) :
    Ex ν f ≤ Ex ν (fun a => ind (P a) * f a) + Ex ν (fun a => ind (¬ P a)) := by
  rw [← Ex_add]
  refine Ex_mono _ fun a => ?_
  unfold ind; by_cases hP : P a <;> simp [hP, h a]
theorem Ex_unif_add {G : Type} [AddCommGroup G] [Fintype G] (g : G) (f : G → ℝ≥0∞) :
    Ex (unif G) (fun D => f (g + D)) = Ex (unif G) f := by
  unfold Ex
  simp only [PMF.uniformOfFintype_apply]
  exact (Equiv.addLeft g).tsum_eq fun D => (Fintype.card G : ℝ≥0∞)⁻¹ * f D

variable {U Y X Hn Dm Dt M : Type} {n : ℕ} [Fintype M]
theorem W_update (V : Table n M U Y X Hn Dm Dt) (μ : Fin n → PMF (Tape M U Y X Hn Dm Dt)) (θ : Fin n)
    (p : PMF (Tape M U Y X Hn Dm Dt)) :
    W V (update μ θ p) = Ex p fun t => Ex (piPMF μ) fun ts => ∑ a, V (update ts θ t) a := by
  rw [W, Ex_pi_update]
theorem W_update_bind (V : Table n M U Y X Hn Dm Dt) (μ : Fin n → PMF (Tape M U Y X Hn Dm Dt)) (θ : Fin n)
    (p : PMF α) (g : α → PMF (Tape M U Y X Hn Dm Dt)) :
    W V (update μ θ (p.bind g)) = Ex p fun a => W V (update μ θ (g a)) := by
  simp only [W_update, Ex_bind]
theorem W_update_mix (V : Table n M U Y X Hn Dm Dt) (μ : Fin n → PMF (Tape M U Y X Hn Dm Dt)) (θ : Fin n)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (q r : PMF (Tape M U Y X Hn Dm Dt)) :
    W V (update μ θ (mix p q r)) =
      ENNReal.ofReal p * W V (update μ θ q) + ENNReal.ofReal (1 - p) * W V (update μ θ r) := by
  simp only [W_update, Ex_mix h0 h1]
theorem W_le_one {V : Table n M U Y X Hn Dm Dt} (h : ∀ ts, ∑ a, V ts a ≤ 1) (μ) : W V μ ≤ 1 := Ex_le_const _ h
theorem W_le {V : Table n M U Y X Hn Dm Dt} {μ ν : Fin n → PMF (Tape M U Y X Hn Dm Dt)} {c : Fin n → ℝ≥0∞}
    (h : ∀ k t, μ k t ≤ c k * ν k t) : W V μ ≤ (∏ k, c k) * W V ν := Ex_pi_le h _
theorem upon_le (V : Table n M U Y X Hn Dm Dt) (θ : Fin n) (asked : Bool) (ts a) : upon V θ asked ts a ≤ V ts a := by
  unfold upon; split_ifs <;> simp
theorem upon_mass {V : Table n M U Y X Hn Dm Dt} (h : ∀ ts, ∑ a, V ts a ≤ 1) (θ : Fin n) (asked : Bool) (ts) :
    ∑ a, upon V θ asked ts a ≤ 1 := (Finset.sum_le_sum fun a _ => upon_le V θ asked ts a).trans (h ts)
theorem W_upon (V : Table n M U Y X Hn Dm Dt) (θ : Fin n) (μ) :
    W V μ = W (upon V θ true) μ + W (upon V θ false) μ := by
  simp only [W, ← Ex_add, ← Finset.sum_add_distrib]
  congr 1; funext ts; refine Finset.sum_congr rfl fun a _ => ?_
  unfold upon; cases (a θ).isSome <;> simp
end Rime.Lemmas.OneRound.Tok
