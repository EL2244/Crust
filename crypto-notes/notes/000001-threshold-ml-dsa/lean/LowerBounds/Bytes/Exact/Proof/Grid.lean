import LowerBounds.Bytes.Exact.Statement
/-! # The inequality on the grid, by induction on the dimension -/
noncomputable section
namespace LowerBounds.Bytes.Exact
open Finset Classical
open scoped Pointwise

/-- A bound on the growth of sets gives a bound on sums of weights, layer by layer. -/
theorem layers {α β : Type} (T : Finset β) (rel : α → β → Prop) {κ δ : ℝ} (hδ : 0 ≤ δ) (O : Finset α)
    (grow : ∀ X ⊆ O, X.Nonempty → ∃ S : Finset β, (∀ b ∈ S, b ∈ T ∧ ∃ a ∈ X, rel a b) ∧ κ * #X + δ ≤ #S) (g : α → ℝ) (μ : β → ℝ)
    (g0 : ∀ a ∈ O, 0 ≤ g a) (μ0 : ∀ b ∈ T, 0 ≤ μ b) (h : ∀ a ∈ O, ∀ b ∈ T, rel a b → g a ≤ μ b) (t : ℝ)
    (ht : t ≤ 0 ∨ ∃ a ∈ O, t ≤ g a) : κ * ∑ a ∈ O, g a + δ * t ≤ ∑ b ∈ T, μ b := by
  induction O using Finset.strongInduction generalizing g μ t with
  | H O ih =>
    rcases O.eq_empty_or_nonempty with rfl | hO
    · have : t ≤ 0 := by simpa using ht
      simpa using (mul_nonpos_of_nonneg_of_nonpos hδ this).trans (sum_nonneg μ0)
    obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image O g hO
    have m0 := g0 a₀ ha₀
    have := ih (O.erase a₀) (erase_ssubset ha₀) (fun X hX => grow X (hX.trans (erase_subset _ _))) (fun a => g a - g a₀)
      (fun b => μ b - if ∃ a ∈ O, rel a b then g a₀ else 0) (fun a ha => sub_nonneg.2 (hmin a (mem_of_mem_erase ha)))
      (fun b hb => by
        split_ifs with e
        · obtain ⟨a, ha, r⟩ := e; exact sub_nonneg.2 ((hmin a ha).trans (h a ha b hb r))
        · simpa using μ0 b hb)
      (fun a ha b hb r => by
        rw [if_pos ⟨a, mem_of_mem_erase ha, r⟩]; exact sub_le_sub_right (h a (mem_of_mem_erase ha) b hb r) _)
      (t - g a₀) (by
        rcases ht with ht | ⟨a, ha, ht⟩
        · exact .inl (by linarith)
        · by_cases e : a = a₀
          · subst e; exact .inl (by linarith)
          · exact .inr ⟨a, mem_erase.2 ⟨e, ha⟩, by linarith⟩)
    rw [sum_erase _ (by simp), sum_sub_distrib, sum_sub_distrib, sum_const, ← sum_filter, sum_const, nsmul_eq_mul,
      nsmul_eq_mul] at this
    obtain ⟨S, hS, hc⟩ := grow O Subset.rfl hO
    have hc' : (#S : ℝ) ≤ #{b ∈ T | ∃ a ∈ O, rel a b} := by exact_mod_cast card_le_card fun b hb => mem_filter.2 (hS b hb)
    nlinarith [mul_le_mul_of_nonneg_right (hc.trans hc') m0]

theorem amgm (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y ^ m ≤ ((x + m * y) / (m + 1)) ^ (m + 1) := by
  rcases hy.eq_or_lt with rfl | hy
  · cases m with
    | zero => simp
    | succ m => rw [zero_pow (by omega), mul_zero]; positivity
  have h := one_add_mul_le_pow (a := (x + m * y) / (m + 1) / y - 1) (by
    have : 0 ≤ (x + m * y) / (m + 1) / y := by positivity
    linarith) (m + 1)
  rw [add_sub_cancel, div_pow, le_div_iff₀ (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  push_cast; field_simp; ring

/-- Mahler's inequality for one factor `1 + a` and `m` factors `1 + b`. -/
theorem mahler (m : ℕ) {a b g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (h : g ^ (m + 1) ≤ a * b ^ m) :
    (1 + g) ^ (m + 1) ≤ (1 + a) * (1 + b) ^ m := by
  set P := (1 + a) * (1 + b) ^ m with hP
  have P0 : 0 < P := by positivity
  obtain ⟨π, π0, e⟩ : ∃ π : ℝ, 0 < π ∧ π ^ (m + 1) = P :=
    ⟨P ^ (((m + 1 : ℕ) : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow P0.le (by omega)⟩
  have h1 := amgm m (x := 1 / (1 + a)) (y := 1 / (1 + b)) (by positivity) (by positivity)
  have h2 := amgm m (x := a / (1 + a)) (y := b / (1 + b)) (by positivity) (by positivity)
  have e1 : (1 / π) ^ (m + 1) = 1 / (1 + a) * (1 / (1 + b)) ^ m := by
    rw [div_pow, e, hP, div_pow, one_pow, one_pow]; field_simp
  have e2 : (g / π) ^ (m + 1) ≤ a / (1 + a) * (b / (1 + b)) ^ m := by
    rw [div_pow, e, hP, div_pow, div_mul_div_comm]; gcongr
  have i1 := le_of_pow_le_pow_left₀ (by omega) (by positivity) (e1.le.trans h1)
  have i2 := le_of_pow_le_pow_left₀ (by omega) (by positivity) (e2.trans h2)
  have s : (1 / (1 + a) + m * (1 / (1 + b))) / (m + 1) + (a / (1 + a) + m * (b / (1 + b))) / (m + 1) = 1 := by
    field_simp; ring
  rw [← e]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← div_le_one π0, add_div]; linarith

/-- The points of `X` whose first coordinate is `t`, without that coordinate. -/
def slice {n : ℕ} (X : Finset (Fin (n + 1) → ℤ)) (t : ℤ) : Finset (Fin n → ℤ) := {x ∈ X | x 0 = t}.image Fin.tail

theorem mem_slice {n : ℕ} {X : Finset (Fin (n + 1) → ℤ)} {t v} : v ∈ slice X t ↔ Fin.cons t v ∈ X := by
  refine ⟨fun h => ?_, fun h => mem_image.2 ⟨_, mem_filter.2 ⟨h, rfl⟩, rfl⟩⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.1 h
  rw [← (mem_filter.1 hx).2, Fin.cons_self_tail]; exact (mem_filter.1 hx).1

theorem card_slices {n : ℕ} (X : Finset (Fin (n + 1) → ℤ)) : (#X : ℝ) = ∑ t ∈ X.image (· 0), (#(slice X t) : ℝ) := by
  rw [card_eq_sum_card_image (· 0) X, Nat.cast_sum]
  refine sum_congr rfl fun t _ => congrArg _ (card_image_of_injOn fun x hx y hy e => ?_).symm
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, e, (mem_filter.1 hx).2, (mem_filter.1 hy).2]

theorem cons_mem {n D : ℕ} {X : Finset (Fin (n + 1) → ℤ)} {t s : ℤ} {v w} (hv : v ∈ slice X t) (hw : w ∈ box n D)
    (h : t ≤ s ∧ s ≤ t + D) : Fin.cons s (v + w) ∈ X + box (n + 1) D := by
  refine mem_add.2 ⟨_, mem_slice.1 hv, Fin.cons (s - t) w, Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => Fintype.mem_piFinset.1 hw i) i
    exact mem_Icc.2 ⟨by simp; omega, by simp; omega⟩
  · funext i; refine Fin.cases ?_ (fun i => rfl) i; simp

theorem zero_mem_box (n D : ℕ) : 0 ∈ box n D := Fintype.mem_piFinset.2 fun _ => mem_Icc.2 ⟨le_rfl, by simp⟩

theorem gridSum : GridSum := fun n D => by
  induction n with
  | zero => exact fun X ρ _ _ => by simpa using card_le_card_add_right ⟨0, zero_mem_box 0 D⟩
  | succ n ih =>
    intro X ρ ρ0 hX
    rcases X.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨t₀, ht₀, hmax⟩ := exists_max_image (X.image (· 0)) (fun t => #(slice X t)) (hne.image _)
    have ne : ∀ t ∈ X.image (· 0), (slice X t).Nonempty := fun t ht => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
      exact ⟨Fin.tail x, mem_slice.2 (by rwa [Fin.cons_self_tail])⟩
    have M0 : (0 : ℝ) < #(slice X t₀) := by exact_mod_cast (ne t₀ ht₀).card_pos
    have N0 : (0 : ℝ) < #X := by exact_mod_cast hne.card_pos
    obtain ⟨σ, σ0, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ n = #(slice X t₀) := by
      cases n with
      | zero =>
        have := (ne t₀ ht₀).card_pos
        have := (card_le_univ (slice X t₀)).trans_eq Fintype.card_unique
        exact ⟨1, one_pos, by rw [show #(slice X t₀) = 1 by omega]; simp⟩
      | succ n => exact ⟨_, Real.rpow_pos_of_pos M0 _, Real.rpow_inv_natCast_pow M0.le (by omega)⟩
    have key := layers ((X + box (n + 1) D).image (· 0)) (fun t s : ℤ => t ≤ s ∧ s ≤ t + D) (κ := 1) (δ := D)
      (Nat.cast_nonneg D) (X.image (· 0)) (fun A hA hAne => by
        have mem : ∀ t ∈ A, ∀ s, t ≤ s ∧ s ≤ t + D → s ∈ (X + box (n + 1) D).image (· 0) ∧
            ∃ a ∈ A, a ≤ s ∧ s ≤ a + D := fun t ht s hs => by
          obtain ⟨v, hv⟩ := ne t (hA ht)
          exact ⟨mem_image.2 ⟨_, cons_mem hv (zero_mem_box n D) hs, rfl⟩, t, ht, hs⟩
        refine ⟨A ∪ Ioc (A.max' hAne) (A.max' hAne + D), fun s hs => (mem_union.1 hs).elim
          (fun hs => mem s hs s ⟨le_rfl, by omega⟩)
          fun hs => mem _ (A.max'_mem hAne) s ⟨(mem_Ioc.1 hs).1.le, (mem_Ioc.1 hs).2⟩, ?_⟩
        rw [card_union_of_disjoint (disjoint_left.2 fun t ht ht' => (A.le_max' t ht).not_gt (mem_Ioc.1 ht').1),
          Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast]
        simp)
      (fun t => #(slice X t) * (1 + D / σ) ^ n) (fun s => #(slice (X + box (n + 1) D) s)) (fun _ _ => by positivity)
      (fun _ _ => Nat.cast_nonneg _) (fun t ht s _ r => (ih _ σ σ0 (by rw [hσ]; exact_mod_cast hmax t ht)).trans (by
        refine Nat.cast_le.2 (card_le_card fun z hz => ?_)
        obtain ⟨v, hv, w, hw, rfl⟩ := mem_add.1 hz
        exact mem_slice.2 (cons_mem hv hw r)))
      _ (.inr ⟨t₀, ht₀, le_rfl⟩)
    rw [← card_slices, ← sum_mul, ← card_slices] at key
    have m := mahler n (a := D * #(slice X t₀) / #X) (b := D / σ) (g := D / ρ) (by positivity) (by positivity)
      (by positivity) (by
        rw [div_pow, div_pow, hσ, show (D : ℝ) * #(slice X t₀) / #X * (D ^ n / #(slice X t₀)) = D ^ (n + 1) / #X by
          field_simp; ring]
        gcongr)
    refine le_trans ((mul_le_mul_of_nonneg_left m N0.le).trans_eq ?_) key
    field_simp

end LowerBounds.Bytes.Exact
