import Rime.Mldsa87.Proof.Commitments.Base
import Rime.Mldsa87.Proof.Lemmas.TokenInd
import Rime.Proof.Lemmas.Binding.Sm
open Rime.Lemmas.Hybrids Rime.Lemmas.Tokens
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF piPMF_apply tsum_pi_prod)
open Rime.Lemmas.Hybrids (cond wP)
variable {α β γ κ : Type}

theorem pi_bind [Fintype κ] (p : κ → PMF α) (g : κ → α → PMF β) :
    ((piPMF p).bind fun a => piPMF fun k => g k (a k)) = piPMF fun k => (p k).bind (g k) := by
  ext y
  rw [PMF.bind_apply, piPMF_apply]
  simp only [PMF.bind_apply, piPMF_apply, ← Finset.prod_mul_distrib]
  exact tsum_pi_prod κ fun k a => p k a * g k a (y k)
theorem Ex_pi_bind [Fintype κ] (p : κ → PMF α) (g : κ → α → PMF β) (F : (κ → β) → ℝ≥0∞) :
    Ex (piPMF p) (fun a => Ex (piPMF fun k => g k (a k)) F) = Ex (piPMF fun k => (p k).bind (g k)) F := by
  rw [← pi_bind, Ex_bind]
theorem Ex_pi_map [Fintype κ] (p : κ → PMF α) (g : κ → α → β) (F : (κ → β) → ℝ≥0∞) :
    Ex (piPMF p) (fun a => F fun k => g k (a k)) = Ex (piPMF fun k => (p k).map (g k)) F := by
  rw [← piPMF_map, Ex_map]
theorem Ex_pi_eval [Fintype κ] (p : κ → PMF α) (k : κ) (F : α → ℝ≥0∞) : Ex (piPMF p) (fun a => F (a k)) = Ex (p k) F := by
  rw [Ex_pi_self p k]
  simp
theorem Ex_unif_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (F : α × β → ℝ≥0∞) :
    Ex (unif (α × β)) F = Ex (unif α) fun a => Ex (unif β) fun b => F (a, b) := by
  unfold Ex
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun a => tsum_congr fun b => ?_
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]
theorem Ex_unif_share [Fintype α] [Nonempty α] (s : Finset α) (hs : s.Nonempty) {F : α → ℝ≥0∞}
    (h : ∀ a, a ∉ s → F a = 0) :
    Ex (unif α) F = ENNReal.ofReal ((s.card : ℝ) / Fintype.card α) * Ex (PMF.uniformOfFinset s hs) F := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h0 : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  unfold Ex
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ s
  · rw [PMF.uniformOfFintype_apply, PMF.uniformOfFinset_apply_of_mem hs ha, ← mul_assoc, div_eq_mul_inv,
      mul_right_comm (s.card : ℝ≥0∞), ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_mul]
  · simp [h a ha]
theorem Ex_le_cond [Inhabited α] (P : PMF α) (r : α → β) (μ : PMF β) {c : ℝ≥0∞} (h : ∀ d, P.map r d ≤ c * μ d)
    (F : β → α → ℝ≥0∞) : Ex P (fun w => F (r w) w) ≤ c * Ex μ fun d => Ex (Hybrids.cond P fun w => r w = d) (F d) := by
  have e : Ex P (fun w => F (r w) w) = ∑' d, ∑' w, (if r w = d then P w else 0) * F d w := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun w => ?_
    rw [tsum_eq_single (r w)]
    · simp
    · intro d hd; simp [Ne.symm hd]
  rw [e]
  unfold Ex
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [← mul_assoc, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  have hZ : ∑' w, (if r w = d then P w else 0) = P.map r d := by
    rw [PMF.map_apply]
    exact tsum_congr fun w => by simp only [eq_comm]
  by_cases h0 : ∑' w, (if r w = d then P w else 0) = 0
  · exact (ENNReal.tsum_eq_zero.1 h0 w).le.trans zero_le
  · have ht : ∑' w, (if r w = d then P w else 0) ≠ ⊤ := by rw [hZ]; exact PMF.apply_ne_top _ _
    have hc : Hybrids.cond P (fun w => r w = d) w = (if r w = d then P w else 0) * (∑' w, (if r w = d then P w else 0))⁻¹ := by
      unfold Hybrids.cond wP
      rw [dif_pos ⟨by convert h0, by convert ht⟩, PMF.normalize_apply]
    calc (if r w = d then P w else 0)
        = (∑' w, (if r w = d then P w else 0)) * Hybrids.cond P (fun w => r w = d) w := by
          rw [hc, mul_left_comm, ENNReal.mul_inv_cancel h0 ht, mul_one]
      _ ≤ _ := by rw [hZ]; exact mul_le_mul' (h d) le_rfl
theorem mix_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {μ μ' : PMF α} (ν : PMF α) {c : ℝ≥0∞} (hc : 1 ≤ c)
    (h : ∀ a, μ a ≤ c * μ' a) (a : α) : mix p μ ν a ≤ c * mix p μ' ν a := by
  rw [mix_apply h0 h1, mix_apply h0 h1, mul_add, mul_left_comm]
  exact add_le_add (mul_le_mul' le_rfl (h a)) (le_mul_of_one_le_left' hc)
theorem bind_le {μ μ' : PMF α} (g : α → PMF β) {c : ℝ≥0∞} (h : ∀ a, μ a ≤ c * μ' a) (b : β) :
    μ.bind g b ≤ c * μ'.bind g b := by
  rw [PMF.bind_apply, PMF.bind_apply]
  exact Ex_le_of_le h fun a => g a b
def butOne {n : ℕ} (θ : Fin n) (c : ℝ≥0∞) : ℝ≥0∞ := ∏ k, if k = θ then 1 else c
theorem butOne_mul {n : ℕ} (θ : Fin n) (c : ℝ≥0∞) : butOne θ c * c = c ^ n := by
  have e : butOne θ c = ∏ _k ∈ Finset.univ.erase θ, c := by
    unfold butOne
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ θ), if_pos rfl, one_mul]
    exact Finset.prod_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
  rw [e, Finset.prod_erase_mul Finset.univ (fun _ => c) (Finset.mem_univ θ)]
  simp

variable {U Y X Hn Dm Dt M : Type} {n : ℕ} [Fintype M]
def onEntry (V : Table n M U Y X Hn Dm Dt) (θ : Fin n) (m : M) : Table n M U Y X Hn Dm Dt :=
  fun ts a => if a θ = some m then V ts a else 0
theorem W_upon_true (V : Table n M U Y X Hn Dm Dt) (θ : Fin n) (μ) : W (upon V θ true) μ = ∑ m, W (onEntry V θ m) μ := by
  simp only [W]
  rw [← Ex_sum]
  congr 1; funext ts
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold upon onEntry
  cases h : a θ with
  | none => simp
  | some m => simp
theorem W_le_butOne (V : Table n M U Y X Hn Dm Dt) (θ : Fin n) {μ ν : Fin n → PMF (Tape M U Y X Hn Dm Dt)} {c : ℝ≥0∞}
    (h : ∀ k t, μ k t ≤ c * ν k t) (L) : W V (update μ θ L) ≤ butOne θ c * W V (update ν θ L) := by
  refine W_le fun k t => ?_
  by_cases hk : k = θ
  · subst hk; simp
  · simp only [update_of_ne hk, if_neg hk]; exact h k t
theorem W_mean (V : Table n M U Y X Hn Dm Dt) (θ : Fin n) (Q : PMF α) (g : Fin n → α → PMF (Tape M U Y X Hn Dm Dt))
    (L : α → PMF (Tape M U Y X Hn Dm Dt)) :
    Ex (piPMF fun _ => Q) (fun q => W V (update (fun k => g k (q k)) θ (L (q θ)))) =
      Ex Q fun r => W V (update (fun k => Q.bind (g k)) θ (L r)) := by
  have e : ∀ q : Fin n → α, update (fun k => g k (q k)) θ (L (q θ)) = fun k => update g θ L k (q k) := fun q => by
    funext k
    by_cases hk : k = θ
    · subst hk; simp
    · simp [update_of_ne hk]
  have e' : (fun k => Q.bind (update g θ L k)) = update (fun k => Q.bind (g k)) θ (Q.bind L) := by
    funext k
    by_cases hk : k = θ
    · subst hk; simp
    · simp [update_of_ne hk]
  simp only [e]
  rw [← W_update_bind, ← e']
  exact Ex_pi_bind (fun _ => Q) (update g θ L) _
def valueAt (V : Table n M U Y X Hn Dm Dt) (θ : Fin n) (m : M) (μ : Fin n → PMF (Tape M U Y X Hn Dm Dt))
    (t : Tape M U Y X Hn Dm Dt) : ℝ≥0∞ := Ex (piPMF μ) fun ts => ∑ a, onEntry V θ m (update ts θ t) a
theorem W_valueAt (V : Table n M U Y X Hn Dm Dt) (θ : Fin n) (m : M) (μ L) :
    W (onEntry V θ m) (update μ θ L) = Ex L (valueAt V θ m μ) := W_update _ μ θ L
variable {ok : U → Prop} {pass : Y → Prop} {V : Table n M U Y X Hn Dm Dt}
theorem valueAt_zero (hV : Sound ok pass V) (θ : Fin n) (m : M) (μ) (t : Tape M U Y X Hn Dm Dt)
    (h : ¬ (ok (t.2.2 m).1.1 ∧ pass (t.2.2 m).1.2)) : valueAt V θ m μ t = 0 := by
  refine Ex_zero _ fun ts => Finset.sum_eq_zero fun a _ => ?_
  unfold onEntry
  split_ifs with ha
  · exact hV.tests _ a θ m ha (by simpa using h)
  · rfl
theorem valueAt_strip (hV : Sound ok pass V) (θ : Fin n) (m : M) (μ) (D : Dm) (d : Dt) (f : M → Entry U Y X Hn) (e) :
    valueAt V θ m μ (D, d, update f m e) = valueAt V θ m μ (D, d, update (fun k => ((f k).1, none)) m e) := by
  unfold valueAt
  congr 1; funext ts
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold onEntry
  split_ifs with ha
  · rw [hV.reads, hV.reads (update ts θ (D, d, update (fun k => ((f k).1, none)) m e))]
    congr 1; funext k
    by_cases hk : k = θ
    · subst hk
      simp only [update_self, hide, ha, Prod.mk.injEq, true_and]
      funext j
      by_cases hj : j = m
      · subst hj; simp
      · simp [update_of_ne hj, Ne.symm hj]
    · simp [update_of_ne hk]
  · rfl
theorem Ex_tape_at (hV : Sound ok pass V) (θ : Fin n) (m : M) (μ) (D : Dm) (d : Dt) {L B : PMF (Entry U Y X Hn)}
    (hL : L.map (fun e => (e.1, none)) = B) : Ex (tape D d L) (valueAt V θ m μ) =
      Ex L fun e => Ex (piPMF fun _ : M => B) fun f => valueAt V θ m μ (D, d, update f m e) := by
  rw [tape, Ex_map, Ex_pi_self _ m]
  congr 1; funext e
  simp only [valueAt_strip hV θ m μ D d _ e]
  rw [Ex_pi_map (fun _ : M => L) (fun _ e => ((e.1, none) : Entry U Y X Hn))
    (fun f => valueAt V θ m μ (D, d, update f m e)), hL]
  congr 1; funext f
  exact valueAt_strip hV θ m μ D d f e
end Rime.Lemmas.OneRound.Tok
