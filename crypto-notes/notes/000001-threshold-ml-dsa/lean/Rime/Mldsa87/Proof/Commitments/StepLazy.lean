import Rime.Mldsa87.Proof.Commitments.Base
import Rime.Mldsa87.Proof.Commitments.Plan
import Rime.Mldsa87.Proof.Lemmas.TokenInd
open Common
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF piPMF_apply prodPMF_apply)
variable {𝒜 Rm X Gf U Y Cn Dm Dt Hn M : Type} {n : ℕ} [Fintype M] [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y]

theorem tv_bind_le {α β : Type} (p q : PMF α) (g : α → PMF β) : Rime.tv (p.bind g) (q.bind g) ≤ Rime.tv p q := by
  unfold Rime.tv
  calc ∑' t, ((p.bind g) t - (q.bind g) t) ≤ ∑' t, ∑' a, (p a - q a) * g a t := by
        refine ENNReal.tsum_le_tsum fun t => ?_
        rw [tsub_le_iff_right, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun a => ?_
        rw [← add_mul]; gcongr; exact le_tsub_add
    _ = ∑' a, (p a - q a) := by
        rw [ENNReal.tsum_comm]
        simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
theorem near_linear {l r x e y : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (he : 0 ≤ e) (hy : 0 < y) (h : Near l r x e) :
    l ≤ (1 + y) * (r + e) + (1 + 1 / y) * x ^ 2 := by
  unfold Near at h
  have s0 := Real.sqrt_nonneg l
  have h1 : l ≤ (√(r + e) + x) ^ 2 := by
    calc l = √l ^ 2 := (Real.sq_sqrt hl).symm
      _ ≤ _ := pow_le_pow_left₀ s0 h 2
  have h2 : √(r + e) ^ 2 = r + e := Real.sq_sqrt (add_nonneg hr he)
  set s := √(r + e)
  have h3 : 2 * s * x ≤ y * s ^ 2 + 1 / y * x ^ 2 := by
    have h4 : 0 ≤ (y * s - x) ^ 2 / y := by positivity
    have h5 : (y * s - x) ^ 2 / y = y * s ^ 2 + 1 / y * x ^ 2 - 2 * s * x := by field_simp; ring
    linarith
  rw [← h2]; nlinarith
theorem near_linear' {l r : ℝ≥0∞} {x e y : ℝ} (hl : l ≠ ⊤) (hr : r ≠ ⊤) (he : 0 ≤ e) (hy : 0 < y)
    (h : Near l.toReal r.toReal x e) :
    l ≤ ENNReal.ofReal (1 + y) * (r + ENNReal.ofReal e) + ENNReal.ofReal ((1 + 1 / y) * x ^ 2) := by
  have h1 := near_linear ENNReal.toReal_nonneg ENNReal.toReal_nonneg he hy h
  have y1 : 0 ≤ 1 + y := by linarith
  calc l = ENNReal.ofReal l.toReal := (ENNReal.ofReal_toReal hl).symm
    _ ≤ ENNReal.ofReal ((1 + y) * (r.toReal + e) + (1 + 1 / y) * x ^ 2) := ENNReal.ofReal_le_ofReal h1
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul y1,
          ENNReal.ofReal_add ENNReal.toReal_nonneg he, ENNReal.ofReal_toReal hr]
namespace Hop
variable [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf]
  (H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n)

theorem lazy : H.Lazy := by
  intro F x e y hy he A hA hE μ θ asked R
  let ent : (Dt → PMF (U × Option (X × Gf))) → Dt → PMF (Entry U Y X Hn) := fun L d =>
    (prodPMF (L d) (unif Y)).map fun p => ((p.1.1, p.2), p.1.2.map fun w => (w.1, (H.S A).hint R p.1.1 w.2))
  let val : (Fin n → Tape M U Y X Hn Dm Dt) → Dt → PMF (Entry U Y X Hn) → ℝ≥0∞ := fun ts d P =>
    Ex (tape ((H.S A).D true R) d P) fun t => ∑ a, upon (H.V A) θ asked (update ts θ t) a
  have hW : ∀ L, W (upon (H.V A) θ asked) (update μ θ (H.gadget A L R)) =
      Ex (H.S A).mu fun d => Ex (piPMF μ) fun ts => val ts d (ent L d) := fun L => by
    rw [gadget, W_update_bind]
    refine congrArg _ (funext fun d => ?_)
    rw [W_update, Ex_comm]
  have v1 : ∀ ts d P, val ts d P ≤ 1 := fun ts d P =>
    Ex_le_const _ fun t => upon_mass (F.sound A).mass θ asked _
  have step : ∀ d ts, val ts d (ent (H.late A) d) ≤
      ENNReal.ofReal (1 + y) * (val ts d (ent (H.opened A) d) + ENNReal.ofReal e) +
        ENNReal.ofReal ((1 + 1 / y) * x ^ 2) + ind (¬ H.serves A d) := fun d ts => by
    by_cases hd : H.serves A d
    · have hfar : Rime.tv (ent (H.late A) d) (ent (H.opened A) d) ≤ H.far := by
        refine le_trans ?_ (le_iSup₂_of_le A d (le_iSup_of_le ⟨hA, hd⟩ le_rfl))
        simp only [ent, prodPMF, PMF.map_bind]
        exact tv_bind_le _ _ _
      have h := hE (update ts θ ((H.S A).D true R, d, (ts θ).2.2)) θ asked _ _ hfar
      simp only [update_self, update_idem] at h
      exact (near_linear' (ne_top_of_le_ne_top ENNReal.one_ne_top (v1 ts d _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (v1 ts d _)) he hy h).trans le_self_add
    · rw [ind_true hd]; exact (v1 ts d _).trans le_add_self
  rw [hW, hW]
  refine (Ex_mono _ fun d => Ex_mono _ fun ts => step d ts).trans_eq ?_
  simp only [Ex_add, Ex_mul_left, Ex_const]
end Hop
end Rime.Lemmas.OneRound.Tok
