import Ml87.Glaze.Moulin.Proof.Engine.FormDef
import Ml87.Glaze.Moulin.Proof.Engine.FormNormBase
-- A copy of `Moulin.Proof.Engine.FormNormProj`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {κ : Type} (D : Scene G) (j : Party G) (c : Coin3)
attribute [local irreducible] co poly lenSq

namespace Lengths
theorem entry_sq_le (r : Fin 256) (s : Slot G) (n : ℕ) : D.entry r s n ^ 2 ≤ 1 := by
  unfold Scene.entry nth
  split_ifs with h
  · exact (by decide : ∀ i : Fin 4, (![0, 0, 1, -1] i : ℤ) ^ 2 ≤ 1) _
  · simp
theorem proj_add (v w : Slot G → O) (i : Fin 3) (r : Fin 256) : D.proj (v + w) i r = D.proj v i r + D.proj w i r := by
  simp only [Scene.proj, Pi.add_apply, co_add, mul_add, sum_add_distrib]
theorem proj_sq_le [Fintype κ] {d : ℕ} (hd : d ∣ 16384) (v : Slot G → O) (i : Fin 3) (e : κ → Slot G) (he : e.Injective)
    (hv : ∀ s, v s ≠ 0 → ∃ k, e k = s) (hin : ∀ k, In d (v (e k))) (r : Fin 256) :
    D.proj v i r ^ 2 ≤ (Fintype.card κ * (16384 / d) : ℕ) * len2 (v ∘ e) := by
  let T := univ.filter fun k => D.Has i (e k)
  have h1 : D.proj v i r = ∑ x ∈ T ×ˢ range (16384 / d), D.entry r (e x.1) (d * x.2) * co (v (e x.1)) (d * x.2) := by
    rw [sum_product, Scene.proj, ← sum_subset (s₁ := T.image e), sum_image fun a _ b _ h => he h]
    · exact sum_congr rfl fun k _ => sum_In hd (hin k) (fun n z => D.entry r (e k) n * z) fun _ => mul_zero _
    · intro s hs
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hs
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2⟩
    · intro s hs hs'
      have : v s = 0 := by
        by_contra h
        obtain ⟨k, rfl⟩ := hv s h
        exact hs' (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2⟩))
      simp only [this, co_zero, mul_zero, sum_const_zero]
  rw [h1]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  · refine (sum_le_card_nsmul _ _ 1 fun x _ => entry_sq_le D r _ _).trans ?_
    rw [card_product, card_range, nsmul_one]
    exact_mod_cast Nat.mul_le_mul_right _ (card_le_univ T)
  · rw [sum_product, len2_eq]
    refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_))
      (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun k _ _ => lenSq_nonneg _)
    unfold lenSq
    exact (sum_In hd (hin k) (fun _ z => z ^ 2) fun _ => by simp).symm
theorem len2_proj [Fintype κ] {d : ℕ} (hd : d ∣ 16384) (v : Slot G → O) (i : Fin 3) (e : κ → Slot G) (he : e.Injective)
    (hv : ∀ s, v s ≠ 0 → ∃ k, e k = s) (w : κ → O) (hw : v ∘ e = w) (hin : ∀ k, In d (w k)) :
    (len2 fun r => (D.proj v i r : O) : ℝ) ≤ (256 * (Fintype.card κ * (16384 / d) : ℕ) : ℝ) * len2 w := by
  subst hw
  have h := sum_le_card_nsmul univ _ _ fun r _ => proj_sq_le D hd v i e he hv hin r
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← len2_intCast] at h
  generalize Fintype.card κ * (16384 / d) = K at h ⊢
  generalize len2 (v ∘ e) = a at h ⊢
  generalize len2 (fun r => (D.proj v i r : O)) = b at h ⊢
  exact_mod_cast h
theorem slot_add (n n' : Fin 176 → O) (b b' : Fin 4 → O) (c c' : Fin 44 → O) :
    slot j (n + n') (b + b') (c + c') = slot j n b c + slot j n' b' c' := by
  funext s
  cases s <;> simp only [slot, part, noise, Pi.add_apply, nth_add] <;> split_ifs <;> simp only [add_zero]
theorem nth_zero {n : ℕ} (i : ℕ) : nth (0 : Fin n → O) i = 0 := by unfold nth; split_ifs <;> rfl
def slotOf (k : Fin 44) : Slot G :=
  if h : k.val < 6 then .rk j ⟨k, h⟩ else if h' : k.val < 12 then .e2 j ⟨k - 6, by omega⟩ else .e3 ⟨k - 12, by omega⟩
theorem strides_dvd (i : Fin 86) : strides i ∣ 128 := by unfold strides; split_ifs <;> norm_num
end Lengths
open Moulin.Engine.Hiding.Lengths

theorem paid_n0 : Paid (fun _ : Fin 176 => 1) q 0.0324 (.wide 21 182778553957199204) (fun _ : Fin 256 => 16384)
    fun v r => (D.proj (slot j v 0 0) 0 r : ℤ) := by
  refine paid_of (256 * (176 * 16384)) (3554141 * 10 ^ 28) (by exact_mod_cast squared_21.1) (by norm_num) squared_21.2
    (by norm_num) (fun _ => one_dvd _) (fun _ => dvd_rfl) (fun v w => funext fun r => ?_) (fun v _ r => In_intCast dvd_rfl _)
    (fun v hv => ?_) (by norm_num)
  · rw [Pi.add_apply, ← Int.cast_add, ← proj_add, ← slot_add, add_zero, add_zero]
  · refine (len2_proj D (one_dvd _) _ 0 Slot.ph (fun _ _ h => Slot.ph.inj h) (fun s hs => ?_) v rfl hv).trans (by norm_num)
    cases s <;> first | exact ⟨_, rfl⟩ | simp [slot, part, noise, nth_zero] at hs
theorem paid_b2 : Paid (fun _ : Fin 4 => 1) 1 0.0026 (.wide 5 5778) (fun _ : Fin 256 => 16384)
    fun v r => (D.proj (slot j 0 v 0) 1 r : ℤ) := by
  refine paid_of (256 * (4 * 16384)) 37175439 (by rw [squared_5]; norm_num) (by norm_num) (by rw [squared_5]; decide +kernel)
    (by norm_num) (fun _ => one_dvd _) (fun _ => dvd_rfl) (fun v w => funext fun r => ?_) (fun v _ r => In_intCast dvd_rfl _)
    (fun v hv => ?_) (by norm_num)
  · rw [Pi.add_apply, ← Int.cast_add, ← proj_add, ← slot_add, add_zero, add_zero]
  · refine (len2_proj D (one_dvd _) _ 1 ![.sk, .uk, .e0 0, .e1 0] ?_ (fun s hs => ?_) v ?_
      hv).trans (by norm_num)
    · intro a b; fin_cases a <;> fin_cases b <;> simp
    · rcases s with _ | _ | _ | r | r | _ | _ | _
      · simp [slot] at hs
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · fin_cases r; exact ⟨2, rfl⟩
      · fin_cases r; exact ⟨3, rfl⟩
      all_goals simp [slot, part, noise, nth_zero] at hs
    · funext k; fin_cases k <;> rfl
theorem paid_c0 : Paid (fun _ : Fin 44 => 16) 1 0.0004 (.wide 6 0) (fun _ : Fin 256 => 16384)
    fun v r => (D.proj (slot j 0 0 v) 2 r : ℤ) := by
  refine paid_of (256 * (44 * 1024)) 178056556 (by rw [squared_6]; norm_num) (by norm_num) (by rw [squared_6]; decide +kernel)
    (by norm_num) (fun _ => by norm_num) (fun _ => dvd_rfl) (fun v w => funext fun r => ?_) (fun v _ r => In_intCast dvd_rfl _)
    (fun v hv => ?_) (by norm_num)
  · rw [Pi.add_apply, ← Int.cast_add, ← proj_add, ← slot_add, add_zero, add_zero]
  · refine (len2_proj D (d := 16) (by norm_num) _ 2 (slotOf j) ?_ (fun s hs => ?_) v ?_ hv).trans (by norm_num)
    · intro a b h
      unfold slotOf at h
      split_ifs at h <;> simp only [Slot.rk.injEq, Slot.e2.injEq, Slot.e3.injEq, Fin.mk.injEq, true_and] at h <;>
        exact Fin.ext (by omega)
    · rcases s with _ | _ | _ | _ | _ | ⟨i, e⟩ | ⟨i, e⟩ | g
      iterate 5 simp [slot, nth_zero] at hs
      · obtain rfl : i = j := by by_contra h; simp [slot, part, h] at hs
        exact ⟨⟨e, by omega⟩, by simp [slotOf]⟩
      · obtain rfl : i = j := by by_contra h; simp [slot, noise, h] at hs
        exact ⟨⟨6 + e, by omega⟩, by simp [slotOf, show 6 + e.val < 12 by omega]⟩
      · exact ⟨⟨12 + g, by omega⟩, by simp [slotOf, show ¬ 12 + g.val < 6 by omega]⟩
    · funext k
      simp only [Function.comp_apply, slotOf]
      split_ifs with h h'
      · simp [slot, part, nth]
      · simp [slot, noise, nth, show 6 + (k.val - 6) = k by omega]
      · simp [slot, noise, nth, show 12 + (k.val - 12) = k by omega]

theorem Lengths.paid_times [Fintype κ] {k : ℕ} {d : κ → ℕ} {d' : Fin k → ℕ} (hd : ∀ i, d i ∣ 16384) (hd' : ∀ i, d' i ∣ 128)
    (g : (κ → O) → Fin k → O) (hadd : ∀ v w, g (v + w) = g v + g w)
    (hin : ∀ v, (∀ i, In (d i) (v i)) → ∀ r, In (d' r) (g v r)) (hg : ∀ v, len2 (g v) ≤ len2 v) :
    Paid d 1 0.0035 (.wide 3 0) d' fun v => challenge c • g v := by
  refine paid_of 1024 1718 (by rw [squared_3]; norm_num) (by norm_num) (by rw [squared_3]; decide +kernel) (by norm_num) hd
    (fun r => (hd' r).trans (by norm_num)) (fun v w => by rw [hadd, smul_add]) (fun v hv r => ?_) (fun v _ => ?_) (by norm_num)
  · exact In.mul ((hd' r).trans (by norm_num)) ((In_gamma c).mono (by norm_num) (hd' r)) (hin v hv r)
  · exact_mod_cast (len2_gamma c (g v)).trans (mul_le_mul_of_nonneg_left (hg v) (by norm_num))
theorem paid_cover : Paid strides 1 0.0035 (.wide 3 0) strides (challenge c • ·) :=
  paid_times c (fun i => (strides_dvd i).trans (by norm_num)) strides_dvd id (fun _ _ => rfl) (fun _ h => h) fun _ => le_rfl
theorem paid_c1 : Paid (fun _ : Fin 44 => 16) 1 0.0035 (.wide 3 0) (fun _ => 16) (challenge c • ·) :=
  paid_times c (fun _ => by norm_num) (fun _ => by norm_num) id (fun _ _ => rfl) (fun _ h => h) fun _ => le_rfl
theorem paid_b3 : Paid (fun _ : Fin 4 => 1) 1 0.0035 (.wide 3 0) (fun _ : Fin 2 => 1) fun b i => challenge c * nth b i := by
  refine paid_times c (fun _ => one_dvd _) (fun _ => one_dvd _) (fun (b : Fin 4 → O) (i : Fin 2) => nth b i)
    (fun v w => funext fun i => nth_add v w i) (fun _ _ _ => In_all _) fun v => ?_
  rw [len2_eq, len2_eq, Fin.sum_univ_two, Fin.sum_univ_four]
  have := fun i => lenSq_nonneg (v i)
  change lenSq (v 0) + lenSq (v 1) ≤ _
  linarith [this 2, this 3]
end Moulin.Engine.Hiding
