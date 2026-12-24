import Block.Engine.Proof.Caps
import Block.Engine.Proof.FormDef
import Block.Engine.Proof.FormNormBase
import Moulin.Proof.Engine.FormNormProj
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Hiding.Lengths.len2_intCast Hiding.Lengths.nth_zero Hiding.Lengths.paid_of
  Hiding.Lengths.squared_5 Hiding.Lengths.squared_6 Hiding.Lengths.sum_In Hiding.Paid In_intCast co_add co_zero
  len2_eq lenSq_nonneg nth_add)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hiding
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
    (hv : ∀ s, v s ≠ 0 → ∃ k, e k = s) (hin : ∀ k, In d (v (e k))) {K : ℕ} (hK : #{k | D.Has i (e k)} ≤ K) (r : Fin 256) :
    D.proj v i r ^ 2 ≤ (K * (16384 / d) : ℕ) * len2 (v ∘ e) := by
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
    exact_mod_cast Nat.mul_le_mul_right _ hK
  · rw [sum_product, len2_eq]
    refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_))
      (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun k _ _ => lenSq_nonneg _)
    unfold lenSq
    exact (sum_In hd (hin k) (fun _ z => z ^ 2) fun _ => by simp).symm
theorem len2_proj [Fintype κ] {d : ℕ} (hd : d ∣ 16384) (v : Slot G → O) (i : Fin 3) (e : κ → Slot G) (he : e.Injective)
    (hv : ∀ s, v s ≠ 0 → ∃ k, e k = s) (w : κ → O) (hw : v ∘ e = w) (hin : ∀ k, In d (w k)) {K : ℕ}
    (hK : #{k | D.Has i (e k)} ≤ K) : (len2 fun r => (D.proj v i r : O) : ℝ) ≤ (256 * (K * (16384 / d) : ℕ) : ℝ) * len2 w := by
  subst hw
  have h := sum_le_card_nsmul univ _ _ fun r _ => proj_sq_le D hd v i e he hv hin hK r
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← len2_intCast] at h
  generalize K * (16384 / d) = N at h ⊢
  generalize len2 (v ∘ e) = a at h ⊢
  generalize len2 (fun r => (D.proj v i r : O)) = b at h ⊢
  exact_mod_cast h
theorem slot_add (n n' : Fin 656 → O) (b b' : Fin 4 → O) (c c' : Fin 44 → O) :
    slot j (n + n') (b + b') (c + c') = slot j n b c + slot j n' b' c' := by
  funext s
  cases s <;> simp only [slot, part, noise, Pi.add_apply, nth_add] <;> split_ifs <;> simp only [add_zero]
def slotOf (k : Fin 44) : Slot G :=
  if h : k.val < 6 then .rk j ⟨k, h⟩ else if h' : k.val < 12 then .e2 j ⟨k - 6, by omega⟩ else .e3 ⟨k - 12, by omega⟩
end Lengths
open MoulinBlock.Engine.Hiding.Lengths

theorem paid_n0 (hL : D.L.Fits D.t) : Paid (fun _ : Fin 656 => 1) q 0.0324 (projMask D.L.block) (fun _ : Fin 256 => 16384)
    fun v r => (D.proj (slot j v 0 0) 0 r : ℤ) := by
  have h1 (v w : Fin 656 → O) : (fun r => ((D.proj (slot j (v + w) 0 0) 0 r : ℤ) : O)) =
      (fun r => ((D.proj (slot j v 0 0) 0 r : ℤ) : O)) + fun r => ((D.proj (slot j w 0 0) 0 r : ℤ) : O) := funext fun r => by
    rw [Pi.add_apply, ← Int.cast_add, ← proj_add, ← slot_add, add_zero, add_zero]
  have h2 (v : Fin 656 → O) (hv : ∀ i, In 1 (v i)) := len2_proj D (one_dvd _) (slot j v 0 0) 0 Slot.ph
    (fun _ _ h => Slot.ph.inj h) (fun s hs => by cases s <;> first | exact ⟨_, rfl⟩ | simp [slot, part, noise, nth_zero] at hs)
    v rfl hv ((card_le_card fun k hk => (mem_filter.1 hk).2.2).trans (card_cts hL))
  revert h2
  cases D.L.block <;> intro h2
  · exact paid_of _ (3554141 * 10 ^ 28) (by exact_mod_cast Moulin.Engine.Hiding.Lengths.squared_21.1) (by norm_num)
      Moulin.Engine.Hiding.Lengths.squared_21.2 (by norm_num) (fun _ => one_dvd _) (fun _ => dvd_rfl) h1
      (fun v _ r => In_intCast dvd_rfl _) h2 (by norm_num [ctCap])
  · exact paid_of _ (1355379 * 10 ^ 29) (by exact_mod_cast squared_22.1) (by norm_num) squared_22.2 (by norm_num)
      (fun _ => one_dvd _) (fun _ => dvd_rfl) h1 (fun v _ r => In_intCast dvd_rfl _) h2 (by norm_num [ctCap])
theorem paid_b2 : Paid (fun _ : Fin 4 => 1) 1 0.0026 (.wide 5 5778) (fun _ : Fin 256 => 16384)
    fun v r => (D.proj (slot j 0 v 0) 1 r : ℤ) := by
  refine paid_of (256 * (4 * 16384)) 37175439 (by rw [squared_5]; norm_num) (by norm_num) (by rw [squared_5]; decide +kernel)
    (by norm_num) (fun _ => one_dvd _) (fun _ => dvd_rfl) (fun v w => funext fun r => ?_) (fun v _ r => In_intCast dvd_rfl _)
    (fun v hv => ?_) (by norm_num)
  · rw [Pi.add_apply, ← Int.cast_add, ← proj_add, ← slot_add, add_zero, add_zero]
  · refine (len2_proj D (one_dvd _) _ 1 ![.sk, .uk, .e0 0, .e1 0] ?_ (fun s hs => ?_) v ?_
      hv (card_le_univ _)).trans (by norm_num)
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
  · refine (len2_proj D (d := 16) (by norm_num) _ 2 (slotOf j) ?_ (fun s hs => ?_) v ?_ hv (card_le_univ _)).trans (by norm_num)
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

end MoulinBlock.Engine.Hiding
