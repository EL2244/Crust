import Gyre.Party.Proof.SeedDefs
import Gyre.Links.Proof.SplitTools
/-! # Guess: secrets under a potential, and single guesses -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open Gyre.Party.Bridge
open scoped ENNReal
section
variable {Q α σ ι K : Type} {R : Q → Type} [Fintype (ι → K)] [DecidableEq ι] [Fintype K] [Nonempty K]
/-- The host reads the secrets only where the next state shows them, and the potential `Ψ` does not grow in the mean. -/
theorem secrets_pot (h : (ι → K) → (x : Q) → σ → PMF (R x × σ)) (S : σ → Set ι) (o o' : Q → Bool) (Inv : ℕ → σ → Prop)
    (Ψ : ℕ → σ → (ι → K) → ℝ≥0∞) (F : (ι → K) → α × σ → ℝ≥0∞)
    (keep : ∀ κ x s m, Inv m s → (o' x).toNat ≤ m → ∀ r ∈ (h κ x s).support, Inv (m - (o' x).toNat) r.2 ∧ S s ⊆ S r.2)
    (reads : ∀ κ κ' x s m r, Inv m s → (o' x).toNat ≤ m → S s ⊆ S r.2 → (∀ i ∈ S r.2, κ i = κ' i) → h κ x s r = h κ' x s r)
    (step : ∀ x s m n κ₀, Inv m s → (o' x).toNat ≤ m → (o x).toNat ≤ n → mean (unif (ι → K)) (fun κ =>
      mean (h ((S s).piecewise κ₀ κ) x s) fun r => Ψ (n - (o x).toNat) r.2 ((S s).piecewise κ₀ κ)) ≤ Ψ n s κ₀)
    (last : ∀ a s m n κ₀, Inv m s → mean (unif (ι → K)) (fun κ => F ((S s).piecewise κ₀ κ) (a, s)) ≤ Ψ n s κ₀)
    (p : Prog Q R α) (n m : ℕ) (c : p.Calls o n) (c' : p.Calls o' m) (s : σ) (hs : Inv m s) (κ₀ : ι → K) :
    mean (unif (ι → K)) (fun κ => mean (lawWith (h ((S s).piecewise κ₀ κ)) p s) (F ((S s).piecewise κ₀ κ))) ≤ Ψ n s κ₀ := by
  induction p generalizing s κ₀ n m with
  | ret a => simpa [lawWith] using last a s m n κ₀ hs
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact mean_le _ fun b _ => ih b n m (c b) (c' b) s hs κ₀
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    let W (κ : ι → K) := (S s).piecewise κ₀ κ
    let G (κ : ι → K) (r : R x × σ) := mean (lawWith (h κ) (k r.1) r.2) (F κ)
    have key (r : R x × σ) : mean (unif (ι → K)) (fun κ => h (W κ) x s r * G (W κ) r) ≤
        mean (unif (ι → K)) fun κ => h (W κ) x s r * Ψ (n - (o x).toNat) r.2 (W κ) := by
      by_cases hr : Inv (m - (o' x).toNat) r.2 ∧ S s ⊆ S r.2
      · rw [Links.mean_piecewise (S r.2)]
        refine mean_mono _ fun a _ => ?_
        have e (b : ι → K) : W ((S r.2).piecewise a b) = (S r.2).piecewise (W a) b := by
          ext i
          by_cases h1 : i ∈ S s
          · simp [W, h1, hr.2 h1]
          · by_cases h2 : i ∈ S r.2 <;> simp [W, h1, h2]
        have e' (b : ι → K) : h ((S r.2).piecewise (W a) b) x s r = h (W a) x s r :=
          reads _ _ x s m r hs c'.1 hr.2 fun i hi => by simp [hi]
        simp only [e, e', mean_mul]
        gcongr
        exact ih r.1 _ _ (c.2 _) (c'.2 _) r.2 hr.1 (W a)
      · refine mean_mono _ fun κ _ => ?_
        have : h (W κ) x s r = 0 := by
          by_contra h0
          exact hr (keep _ x s m hs c'.1 r ((PMF.mem_support_iff _ _).2 h0))
        simp [this]
    show mean _ (fun κ => mean (h (W κ) x s) (G (W κ))) ≤ _
    calc _ = ∑' r, mean (unif (ι → K)) fun κ => h (W κ) x s r * G (W κ) r := by
          simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
      _ ≤ ∑' r, mean (unif (ι → K)) fun κ => h (W κ) x s r * Ψ (n - (o x).toNat) r.2 (W κ) := ENNReal.tsum_le_tsum key
      _ = mean (unif (ι → K)) fun κ => mean (h (W κ) x s) fun r => Ψ (n - (o x).toNat) r.2 (W κ) := by
          simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
      _ ≤ _ := step x s m n κ₀ hs c'.1 c.1
theorem mean_update (i : ι) (G : (ι → K) → ℝ≥0∞) : mean (unif (ι → K)) G = mean (unif (ι → K)) fun κ => mean (unif K) fun c => G (update κ i c) := by
  let e : (ι → K) × K ≃ (ι → K) × K := ⟨fun y => (update y.1 i y.2, y.1 i), fun y => (update y.1 i y.2, y.1 i),
    fun y => by simp, fun y => by simp⟩
  have h := mean_unif_equiv e fun y => G y.1
  rw [mean_unif_prod, mean_unif_prod] at h
  simp only [mean_const] at h; exact h.symm
/-- A test of one coordinate, against a value that the other coordinates fix. -/
theorem coord_le {i : ι} {G : (ι → K) → ℝ≥0∞} {μ : ℝ≥0∞} (h : ∀ κ, mean (unif K) (fun c => G (update κ i c)) ≤ μ) :
    mean (unif (ι → K)) G ≤ μ := by rw [mean_update i]; exact mean_le _ fun κ _ => h κ
theorem one_le (P : K → Prop) (h : ∀ a b, P a → P b → a = b) : mean (unif K) (fun a => ind (P a)) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
  by_cases e : ∃ a, P a
  · obtain ⟨a, ha⟩ := e
    exact (mean_ind_mono _ fun b _ hb => h b a hb ha).trans ((mean_ind_eq _ a).trans (unif_apply a)).le
  · simp only [not_exists] at e; simp [ind_neg (e _)]
theorem pairs_le {n : ℕ} {γ : Type} (l : PMF γ) (P : Fin n → Fin n → γ → Prop) {μ : ℝ≥0∞} (h : ∀ i j, i ≠ j → mean l (fun a => ind (P i j a)) ≤ μ) :
    mean l (fun a => ind (∃ i j, i ≠ j ∧ P i j a)) ≤ n ^ 2 * μ := by
  refine (mean_ind_mono (E' := fun a => ∃ y ∈ (Finset.univ : Finset (Fin n × Fin n)), y.1 ≠ y.2 ∧ P y.1 y.2 a) _
    fun a _ ⟨i, j, c⟩ => ⟨(i, j), Finset.mem_univ _, c⟩).trans ((mean_ind_exists_le ..).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ μ fun y _ => ?_).trans (by simp [sq])
  by_cases c : y.1 = y.2
  · simp [c]
  · exact (mean_ind_mono _ fun _ _ => And.right).trans (h _ _ c)
theorem some_le {n : ℕ} {γ : Type} (l : PMF γ) (P : Fin n → γ → Prop) {μ : ℝ≥0∞} (h : ∀ i, mean l (fun a => ind (P i a)) ≤ μ) :
    mean l (fun a => ind (∃ i, P i a)) ≤ n * μ := by
  refine (mean_ind_mono (E' := fun a => ∃ y ∈ (Finset.univ : Finset (Fin n)), P y a) _
    fun a _ ⟨i, c⟩ => ⟨i, Finset.mem_univ _, c⟩).trans ((mean_ind_exists_le ..).trans ?_)
  exact (Finset.sum_le_card_nsmul _ _ μ fun y _ => h y).trans (by simp)
theorem list_le {β γ : Type} (l : PMF γ) (L : List β) (P : β → γ → Prop) (μ : β → ℝ≥0∞) (h : ∀ y ∈ L, mean l (fun a => ind (P y a)) ≤ μ y) :
    mean l (fun a => ind (∃ y ∈ L, P y a)) ≤ (L.map μ).sum := by
  induction L with
  | nil => simp
  | cons y L ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    exact (mean_ind_or_le ..).trans (add_le_add (h y (.head _)) (ih fun z hz => h z (.tail _ hz)))
end
abbrev μ₁ : ℝ≥0∞ := (2 ^ 256)⁻¹
abbrev μ₂ : ℝ≥0∞ := (2 ^ 512)⁻¹
def halves : Seed32 × Seed32 ≃ Seed := ⟨fun y => glue y.1 y.2, fun v => (lo v, hi v),
  fun y => Prod.ext (funext fun k => by simp [lo, glue]) (funext fun k => by simp [hi, glue]),
  fun v => funext fun k => by
    simp only [glue, lo, hi]; split
    · rfl
    · congr 2; omega⟩
theorem mean_halves (G : Seed → ℝ≥0∞) : mean (unif Seed) G = mean (unif Seed32) fun a => mean (unif Seed32) fun b => G (glue a b) := by
  rw [← mean_unif_congr halves, mean_unif_prod]; rfl
theorem lo_glue (a b) : lo (glue a b) = a := congrArg Prod.fst (halves.left_inv (a, b))
theorem hi_glue (a b) : hi (glue a b) = b := congrArg Prod.snd (halves.left_inv (a, b))
theorem one32 (P : Seed32 → Prop) (h : ∀ a b, P a → P b → a = b) : mean (unif Seed32) (fun a => ind (P a)) ≤ μ₁ :=
  (one_le P h).trans (le_of_eq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num))
theorem one64 (P : Seed → Prop) (h : ∀ a b, P a → P b → a = b) : mean (unif Seed) (fun a => ind (P a)) ≤ μ₂ :=
  (one_le P h).trans (le_of_eq (by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]; push_cast; rfl))
theorem one_lo (P : Seed32 → Prop) (h : ∀ a b, P a → P b → a = b) : mean (unif Seed) (fun a => ind (P (lo a))) ≤ μ₁ := by
  rw [mean_halves]; simpa only [lo_glue, mean_const] using one32 P h
theorem one_hi (P : Seed32 → Prop) (h : ∀ a b, P a → P b → a = b) : mean (unif Seed) (fun a => ind (P (hi a))) ≤ μ₁ := by
  rw [mean_halves]; simpa only [hi_glue, mean_const] using one32 P h
end Gyre.Party.Seeds
