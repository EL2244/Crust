import Rime.Mldsa87.Proof.Commitments.Base
import Rime.Proof.Lemmas.Binding.Sm
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF piPMF_apply prodPMF_apply)
variable {α β : Type}

theorem bind_le_left {p q : PMF α} {c : ℝ≥0∞} (h : ∀ a, p a ≤ c * q a) (g : α → PMF β) (t : β) :
    (p.bind g) t ≤ c * (q.bind g) t := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun a => by rw [← mul_assoc]; gcongr; exact h a
theorem bind_le_right {p : PMF α} {g g' : α → PMF β} {c : ℝ≥0∞} (h : ∀ a t, g a t ≤ c * g' a t) (t : β) :
    (p.bind g) t ≤ c * (p.bind g') t := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun a => by rw [mul_left_comm]; gcongr; exact h a t
theorem bind_mix (r : ℝ) (p : PMF α) (f g : α → PMF β) :
    (p.bind fun a => mix r (f a) (g a)) = mix r (p.bind f) (p.bind g) := by
  unfold mix
  rw [PMF.bind_comm]
  congr 1; funext b; cases b <;> rfl
theorem mix_map (r : ℝ) (μ ν : PMF α) (f : α → β) : (mix r μ ν).map f = mix r (μ.map f) (ν.map f) := by
  unfold mix
  rw [PMF.map_bind]
  congr 1; funext b; cases b <;> rfl
theorem mix_same (r : ℝ) (μ : PMF α) : mix r μ μ = μ := by
  unfold mix
  simp only [ite_self, PMF.bind_const]
theorem mix_split {p q : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (μ ν : PMF α) :
    mix (1 - (1 - p) * (1 - q)) μ ν = mix p μ (mix q μ ν) := by
  have a0 : 0 ≤ 1 - p := by linarith
  have b0 : 0 ≤ 1 - q := by linarith
  have h0 : 0 ≤ 1 - (1 - p) * (1 - q) := by nlinarith
  have h1 : 1 - (1 - p) * (1 - q) ≤ 1 := by nlinarith
  ext a
  rw [mix_apply h0 h1, mix_apply p0 p1, mix_apply q0 q1, mul_add, ← mul_assoc, ← mul_assoc, ← add_assoc, ← add_mul,
    ← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_add p0 (mul_nonneg a0 q0)]
  congr 3 <;> ring
theorem unif_prod (α β : Type) [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    unif (α × β) = prodPMF (unif α) (unif β) := by
  ext ⟨a, b⟩
  rw [prodPMF_apply]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  exact ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))
theorem toReal_mix {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    (ENNReal.ofReal r * x + ENNReal.ofReal (1 - r) * y).toReal = r * x.toReal + (1 - r) * y.toReal := by
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
theorem sum_steps {n : ℕ} (f : ℕ → ℝ) (g : Fin n → ℝ) (h : ∀ k : Fin n, f (k + 1) = f k + g k) :
    f n = f 0 + ∑ k, g k := by
  have key : ∀ m (hm : m ≤ n), f m = f 0 + ∑ k : Fin m, g (Fin.castLE hm k) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc, ← add_assoc]
      have e := h ⟨m, hm⟩
      have i := ih (Nat.le_of_succ_le hm)
      simp only at e
      rw [e, i]; rfl
  simpa using key n le_rfl

variable {U Y X Hn Dm Dt M : Type} {n : ℕ} [Fintype M]
theorem W_update_le (V : Table n M U Y X Hn Dm Dt) (μ : Fin n → PMF (Tape M U Y X Hn Dm Dt)) (θ : Fin n)
    {p q : PMF (Tape M U Y X Hn Dm Dt)} {c : ℝ≥0∞} (h : ∀ t, p t ≤ c * q t) :
    W V (update μ θ p) ≤ c * W V (update μ θ q) := by
  rw [W_update, W_update]; exact Ex_le_of_le h _
theorem tape_hide (D : Dm) (d : Dt) (L : PMF (Entry U Y X Hn)) :
    (tape (M := M) D d L).map (hide none) = tape D d (L.map fun e => (e.1, none)) := by
  unfold tape
  rw [← piPMF_map (fun _ : M => L) fun _ e => ((e.1, none) : Entry U Y X Hn), PMF.map_comp, PMF.map_comp]
  rfl
theorem upon_hide {ok : U → Prop} {pass : Y → Prop} {V : Table n M U Y X Hn Dm Dt} (h : Sound ok pass V) (θ : Fin n)
    (ts : Fin n → Tape M U Y X Hn Dm Dt) (t : Tape M U Y X Hn Dm Dt) (a : Fin n → Option M) :
    upon V θ false (update ts θ t) a = upon V θ false (update ts θ (hide none t)) a := by
  unfold upon
  split_ifs with ha
  · have hn : a θ = none := by simpa using ha
    rw [h.reads (update ts θ t), h.reads (update ts θ (hide none t))]
    congr 1
    funext k
    by_cases hk : k = θ
    · subst hk; simp [hn, hide]
    · simp [update_of_ne hk]
  · rfl
theorem W_never {ok : U → Prop} {pass : Y → Prop} {V : Table n M U Y X Hn Dm Dt} (h : Sound ok pass V) (θ : Fin n)
    (μ : Fin n → PMF (Tape M U Y X Hn Dm Dt)) {p q : PMF (Tape M U Y X Hn Dm Dt)}
    (e : p.map (hide none) = q.map (hide none)) :
    W (upon V θ false) (update μ θ p) = W (upon V θ false) (update μ θ q) := by
  have key : ∀ r : PMF (Tape M U Y X Hn Dm Dt), W (upon V θ false) (update μ θ r) =
      W (upon V θ false) (update μ θ (r.map (hide none))) := fun r => by
    rw [W_update, W_update, Ex_map]
    exact congrArg _ (funext fun t => congrArg _ (funext fun ts => Finset.sum_congr rfl fun a _ => upon_hide h θ ts t a))
  rw [key p, key q, e]
end Rime.Lemmas.OneRound.Tok
