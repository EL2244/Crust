import Common.Laws
import Common.Tools.Mean
import Graupel.Reshare.Statement.Range
open Common
noncomputable section
namespace Graupel.Reshare.Range
open Classical Finset Function
open Common (unif each mean ind mean_mono mean_le mean_mul mean_comm mean_map' mean_bind' mean_pure' mean_unif_set mean_each_update ind_mono ind_le_one)
open scoped ENNReal
variable {α : Type} {Q n : ℕ}

theorem chance_eq (p : PMF α) (E : α → Prop) : chance p E = mean p fun x => ind (E x) := by
  rw [chance, PMF.toOuterMeasure_apply, mean]
  congr 1; funext x
  by_cases h : E x <;> simp [Set.indicator, ind, h]
theorem chance_mono (p : PMF α) {E E' : α → Prop} (h : ∀ x ∈ p.support, E x → E' x) : chance p E ≤ chance p E' := by
  rw [chance_eq, chance_eq]; exact mean_mono _ fun x hx => ind_mono (h x hx)
theorem ind_and (p p' : Prop) : ind (p ∧ p') = ind p * ind p' := by
  by_cases h : p <;> by_cases h' : p' <;> simp [ind, h, h']

theorem under_iff [NeZero Q] {B : ℕ} {x : ZMod Q} : Under B x ↔ ∃ e : ℤ, |e| < B ∧ (e : ZMod Q) = x := by
  refine ⟨fun h => ⟨x.valMinAbs, ?_, ZMod.coe_valMinAbs x⟩, fun ⟨e, he, hx⟩ => ?_⟩
  · rw [Int.abs_eq_natAbs]; exact_mod_cast h
  · have := ZMod.natAbs_min_of_le_div_two Q x.valMinAbs e (by rw [ZMod.coe_valMinAbs, hx]) (ZMod.natAbs_valMinAbs_le x)
    rw [Int.abs_eq_natAbs] at he
    exact lt_of_le_of_lt this (by exact_mod_cast he)
theorem under_nat [NeZero Q] {B z : ℕ} : Under B (z : ZMod Q) ↔ min (z % Q) (Q - z % Q) < B := by
  rw [Under, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]

theorem mean_weight (g : ℤ → ℝ≥0∞) : mean weight g = mean (unif (Fin 256)) fun k => g ((k.val : ℤ) - 128) := by
  rw [weight, mean_map']
theorem weight_range {r : ℤ} (h : r ∈ weight.support) : -128 ≤ r ∧ r < 128 := by
  rw [weight, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at h
  obtain ⟨k, -, rfl⟩ := h
  have := k.isLt
  omega
theorem mean_each_succ {m : ℕ} (p : Fin (m + 1) → PMF α) (g : (Fin (m + 1) → α) → ℝ≥0∞) :
    mean (each (m + 1) p) g = mean (p 0) fun a => mean (each m fun i => p i.succ) fun v => g (Fin.cons a v) := by
  simp only [each, mean_bind', mean_pure']
theorem each_support {m : ℕ} {p : Fin m → PMF α} {v : Fin m → α} (h : v ∈ (each m p).support) (i : Fin m) :
    v i ∈ (p i).support := by
  rw [PMF.mem_support_iff, each_apply] at h
  exact (Finset.prod_ne_zero_iff.1 h) i (mem_univ i)

theorem class_card (m : ℕ) (S : Set (Fin 256)) (h : ∀ a ∈ S, ∀ b ∈ S, (m : ℤ) ∣ (a.val : ℤ) - b.val) :
    S.encard ≤ ((255 / m + 1 : ℕ) : ℕ∞) := by
  have h1 : ((255 / m + 1 : ℕ) : ℕ∞) = (↑(range (255 / m + 1)) : Set ℕ).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, card_range]
  rw [h1]
  refine Set.encard_le_encard_of_injOn (f := fun a => a.val / m) (fun a _ => ?_) (fun a ha b hb hab => ?_)
  · have : a.val / m ≤ 255 / m := Nat.div_le_div_right (by have := a.isLt; omega)
    simp only [coe_range, Set.mem_Iio]; omega
  · have h2 : b.val % m = a.val % m := (Nat.modEq_iff_dvd.2 (h a ha b hb))
    have h3 : a.val / m = b.val / m := hab
    apply Fin.ext
    rw [← Nat.div_add_mod a.val m, ← Nat.div_add_mod b.val m, h2, h3]
theorem weight_class (m : ℕ) (g : ℤ → ℝ≥0∞) (A : ℝ≥0∞) (hA : ∀ r, g r ≤ A)
    (h : ∀ a b : Fin 256, g ((a.val : ℤ) - 128) ≠ 0 → g ((b.val : ℤ) - 128) ≠ 0 → (m : ℤ) ∣ (a.val : ℤ) - b.val) :
    mean weight g ≤ A * (((255 / m + 1 : ℕ) : ℝ≥0∞) / 256) := by
  rw [mean_weight]
  calc _ ≤ mean (unif (Fin 256)) fun k => A * ind (k ∈ {k : Fin 256 | g ((k.val : ℤ) - 128) ≠ 0}) := by
        refine mean_mono _ fun k _ => ?_
        by_cases hk : g ((k.val : ℤ) - 128) = 0
        · simp [hk]
        · simpa [ind, hk] using hA _
    _ ≤ _ := by
        rw [mean_mul]
        have := mean_unif_set _ _ (class_card m {k : Fin 256 | g ((k.val : ℤ) - 128) ≠ 0} fun a ha b hb => h a b ha hb)
        rw [Fintype.card_fin] at this
        exact mul_le_mul_right (by simpa using this) _

theorem inner_cons (r : ℤ) (rho : Fin n → ℤ) (w : Fin (n + 1) → ZMod Q) :
    inner (Fin.cons r rho : Fin (n + 1) → ℤ) w = r * w 0 + inner rho fun k => w k.succ := by
  simp [inner, Fin.sum_univ_succ]
theorem inner_update (rho : Fin n → ℤ) (w : Fin n → ZMod Q) (k : Fin n) (r : ℤ) :
    inner (update rho k r) w = inner rho w - rho k * w k + r * w k := by
  unfold inner
  rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ (fun j => (rho j : ZMod Q) * w j) (mem_univ k), update_self,
    sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]]
  ring
theorem one_place (w : Fin n → ZMod Q) (k : Fin n) (E : ZMod Q → Prop) (beta : ZMod Q)
    (h : ∀ (x : ZMod Q) (a b : ℤ), |a - b| < 256 → E (x + a * w k) → E (x + b * w k) → a = b) :
    chance (weights n) (fun rho => E (inner rho w + beta)) ≤ 1 / 256 := by
  rw [chance_eq, weights, mean_each_update _ k, mean_comm]
  refine mean_le _ fun v _ => ?_
  have := weight_class 256 (fun r => ind (E (inner (update v k r) w + beta))) 1
    (fun _ => ind_le_one _) fun a b ha hb => by
      have key : ∀ r : ℤ, ind (E (inner (update v k r) w + beta)) ≠ 0 → E (inner v w - v k * w k + beta + r * w k) := by
        intro r hr
        rw [show inner v w - v k * w k + beta + r * w k = inner (update v k r) w + beta by rw [inner_update]; ring]
        by_contra hn; exact hr (by simp [ind, hn])
      have := h _ _ _ (by have := a.isLt; have := b.isLt; rw [abs_lt]; omega) (key _ ha) (key _ hb)
      rw [show (a.val : ℤ) - b.val = 0 by omega]; exact dvd_zero _
  simpa using this

theorem each_earlier (p : PMF α) (c : ℝ≥0∞) : ∀ (m : ℕ) (E : Fin m → (Fin m → α) → α → Prop),
    (∀ l v v', (∀ l' < l, v l' = v' l') → E l v = E l v') → (∀ l v, chance p (E l v) ≤ c) →
    chance (each m fun _ => p) (fun v => ∀ l, E l v (v l)) ≤ c ^ m
  | 0, _, _, _ => by rw [chance_eq, pow_zero]; exact mean_le _ fun _ _ => ind_le_one _
  | m + 1, E, hE, hc => by
    obtain ⟨a₀, -⟩ := p.support_nonempty
    rw [chance_eq, mean_each_succ, pow_succ]
    refine le_trans (mean_mono _ (g' := fun a => c ^ m * ind (E 0 (fun _ => a₀) a)) fun a _ => ?_) ?_
    · have e : ∀ v : Fin m → α, ind (∀ l, E l (Fin.cons a v) ((Fin.cons a v : Fin (m + 1) → α) l)) =
          ind (E 0 (fun _ => a₀) a) * ind (∀ l : Fin m, E l.succ (Fin.cons a v) (v l)) := fun v => by
        rw [← ind_and, Fin.forall_fin_succ, hE 0 _ (fun _ => a₀) fun l' hl' => absurd hl' (Fin.not_lt_zero _)]
        simp
      simp only [e, mean_mul]
      rw [mul_comm, ← chance_eq]
      refine mul_le_mul_left (each_earlier p c m (fun l v => E l.succ (Fin.cons a v)) (fun l v v' h => hE _ _ _ ?_)
        fun l v => hc _ _) _
      intro l'
      refine Fin.cases (fun _ => rfl) (fun j hj => ?_) l'
      simpa using h j (Fin.succ_lt_succ_iff.1 hj)
    · rw [mean_mul, ← chance_eq]
      exact mul_le_mul_right (hc _ _) _

end Graupel.Reshare.Range
