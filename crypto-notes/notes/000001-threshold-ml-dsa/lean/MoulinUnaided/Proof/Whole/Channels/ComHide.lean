import Moulin.Proof.Engine.BaseEach
import Moulin.Proof.Engine.FactsCong
import MoulinUnaided.Proof.Whole.Channels.ComHideCount
import MoulinUnaided.Proof.Whole.Channels.ComUnit
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical Finset Function
open _root_.Common (each)
open scoped ENNReal
variable {α : Type} {n : ℕ}
attribute [local irreducible] elt poly co

theorem mean_once (μ : PMF α) (P : α → Prop) {m : ℝ≥0∞} (hm : ∀ a, μ a ≤ m)
    (h : ∀ a ∈ μ.support, ∀ a' ∈ μ.support, P a → P a' → a = a') : (mean μ fun a => if P a then 1 else 0) ≤ m := by
  by_cases hP : ∃ a ∈ μ.support, P a
  · obtain ⟨a, ha, pa⟩ := hP
    refine ((mean_mono _ fun b hb => ?_).trans_eq (mean_point μ a)).trans (hm a)
    by_cases pb : P b
    · rw [if_pos pb, if_pos (h b hb a ha pb pa)]
    · rw [if_neg pb]; exact zero_le
  · exact mean_le _ fun a ha => by rw [if_neg fun pa => hP ⟨a, ha, pa⟩]; exact zero_le
theorem co_small (v : Fin 256 → Fin n) (i : ℕ) : co (small v) i = if 64 ∣ i then nth (fun k => ((v k).val : ℤ)) (i / 64) else 0 := by
  rw [small, co_poly]
  by_cases h : 64 ∣ i
  · by_cases h' : i / 64 < 16384 / 64
    · rw [if_pos ⟨h, h'⟩, if_pos h]
    · rw [if_neg fun e => h' e.2, if_pos h, nth, dif_neg h']
  · rw [if_neg fun e => h e.1, if_neg h]
theorem unit_sub {v v' : Fin 256 → Fin 2} (h : v ≠ v') : ∃ u, Cong p ((small v - small v') * u) 1 := by
  have hd : 64 ∣ 16384 := by norm_num
  have bit (w : Fin 256 → Fin 2) (i : ℕ) : 0 ≤ co (small w) i ∧ co (small w) i ≤ 1 := by
    rw [co_small, nth]
    split_ifs with h1 h2
    · have := (w ⟨i / 64, h2⟩).isLt
      omega
    all_goals omega
  have ne : small v - small v' ≠ 0 := fun e => h (funext fun k => by
    have := congrArg (co · (64 * k)) (sub_eq_zero.1 e)
    simp only [co_small, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (by norm_num : 0 < 64), nth, k.isLt,
      dif_pos, Fin.eta] at this
    exact Fin.ext (by exact_mod_cast this))
  obtain ⟨u, -, hu⟩ := units (small v - small v') ((In_poly hd _).sub hd (In_poly hd _))
    (size_le_iff.2 fun i => by have := bit v i; have := bit v' i; rw [co_sub]; omega) ne
  exact ⟨u, hu⟩

def entryLaw : PMF O := distM 0 (elt 64 (below p))
theorem entry_apply (x : O) : entryLaw x =
    if In 64 x ∧ ∀ i < 256, 0 ≤ co x (64 * i) ∧ co x (64 * i) < p then ((p : ℝ≥0∞) ^ 256)⁻¹ else 0 := by
  rw [entryLaw, lawM_eq]; exact lawOf_elt_below _ (by norm_num) (by norm_num) x
variable (r r' : Bits)
def Meets (w : Fin 142 → O) : Prop :=
  ∀ k : Fin 256, (co (∑ i, w i * small (r i)) (64 * k) : ZMod p) = co (∑ i, w i * small (r' i)) (64 * k)
variable {r r'} {j : Fin 142}
theorem meets_once (h : r j ≠ r' j) (w : Fin 142 → O) :
    (mean entryLaw fun a => if Meets r r' (update w j a) then 1 else 0) ≤ ((p : ℝ≥0∞) ^ 256)⁻¹ := by
  have hd : 64 ∣ 16384 := by norm_num
  refine mean_once _ _ (fun a => by rw [entry_apply]; split_ifs <;> simp) fun a ha a' ha' m m' => ?_
  rw [PMF.mem_support_iff, entry_apply] at ha ha'
  obtain ⟨ia, ra⟩ := (ite_ne_right_iff.1 ha).1
  obtain ⟨ia', ra'⟩ := (ite_ne_right_iff.1 ha').1
  obtain ⟨u, hu⟩ := unit_sub h
  have split (b : O) (v : Bits) : ∑ i, update w j b i * small (v i) = b * small (v j) + ∑ i ∈ univ.erase j, w i * small (v i) := by
    rw [← add_sum_erase _ _ (mem_univ j), update_self]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)])
  have inδ : In 64 (small (r j) - small (r' j)) := (In_poly hd _).sub hd (In_poly hd _)
  have off (x : O) (hx : In 64 x) (i : ℕ) (hi : ¬ (64 ∣ i ∧ i < 16384)) : co x i = 0 := by
    by_cases h64 : 64 ∣ i
    · exact co_eq_zero _ (not_lt.1 fun e => hi ⟨h64, e⟩)
    · exact (In_iff hd).1 hx i h64
  have key : Cong p ((small (r j) - small (r' j)) * a) ((small (r j) - small (r' j)) * a') := by
    refine (cong_iff _ _ _).2 fun i => ?_
    by_cases hi : 64 ∣ i ∧ i < 16384
    · obtain ⟨⟨k, rfl⟩, hk⟩ := hi
      have e := m ⟨k, by omega⟩
      have e' := m' ⟨k, by omega⟩
      rw [split, split, co_add, co_add] at e e'
      rw [← ZMod.intCast_eq_intCast_iff, sub_mul, sub_mul, co_sub, co_sub, mul_comm _ a, mul_comm _ a, mul_comm _ a',
        mul_comm _ a']
      push_cast at e e' ⊢
      linear_combination e - e'
    · rw [off _ (inδ.mul hd ia) i hi, off _ (inδ.mul hd ia') i hi]
  have same := (cong_iff _ _ _).1 (Cong.cancel hu key)
  refine ext_co fun i hi => ?_
  by_cases h64 : 64 ∣ i
  · obtain ⟨k, rfl⟩ := h64
    have h1 := ra k (by omega)
    have h2 := ra' k (by omega)
    have := same (64 * k)
    rwa [Int.ModEq, Int.emod_eq_of_lt h1.1 h1.2, Int.emod_eq_of_lt h2.1 h2.2] at this
  · rw [(In_iff hd).1 ia i h64, (In_iff hd).1 ia' i h64]
theorem mean_key (g : ComKey → ℝ≥0∞) : (mean (distM 0 (comKey False)) fun k => g k.1) =
    mean (each 142 fun _ => each 6 fun _ => entryLaw) fun A => mean (each 142 fun _ => entryLaw) fun b => g (A, b) := by
  simp only [comKey, if_false, entryLaw, lawM_eq, lawOf_bind, mean_bind, Base.lawOf_each_eq, lawOf_pure, mean_pure]
theorem collide (h : r ≠ r') : (mean (distM 0 (comKey False)) fun k => if com k.1 0 r = com k.1 0 r' then 1 else 0) ≤
    (((p : ℝ≥0∞) ^ 256) ^ 7)⁻¹ := by
  obtain ⟨j, hj⟩ := ne_iff.1 h
  generalize hm : ((p : ℝ≥0∞) ^ 256)⁻¹ = m
  have once := fun w => hm ▸ meets_once hj w
  let I (w : Fin 142 → O) : ℝ≥0∞ := if Meets r r' w then 1 else 0
  have last : mean (each 142 fun _ => entryLaw) I ≤ m := by
    rw [Base.mean_each_update _ j, mean_comm]
    exact mean_le _ fun w _ => once w
  have rows : (mean (each 142 fun _ => each 6 fun _ => entryLaw) fun A => ∏ g, I fun i => A i g) ≤ m ^ 6 := by
    rw [Base.mean_each_update _ j, mean_comm]
    refine mean_le _ fun A _ => ?_
    have e (b : Fin 6 → O) (g : Fin 6) : (fun i => update A j b i g) = update (fun i => A i g) j (b g) :=
      funext fun i => by by_cases hi : i = j <;> simp [hi]
    simp only [e]
    rw [Base.mean_each_prod _ fun g a => I (update (fun i => A i g) j a)]
    exact (prod_le_pow_card _ _ _ fun g _ => once _).trans_eq (by rw [card_univ, Fintype.card_fin])
  rw [mean_key fun K => if com K 0 r = com K 0 r' then 1 else 0, ENNReal.inv_pow, hm]
  calc _ ≤ mean (each 142 fun _ => each 6 fun _ => entryLaw) fun A => mean (each 142 fun _ => entryLaw) fun b =>
        (∏ g, I fun i => A i g) * I b := mean_mono _ fun A _ => mean_mono _ fun b _ => by
        split_ifs with e
        · have hA (g : Fin 6) : Meets r r' fun i => A i g := fun k => by
            simpa only [com, Fin.snoc_castSucc] using congrFun (congrFun e g.castSucc) k
          have hb : Meets r r' b := fun k => by
            have := congrFun (congrFun e (Fin.last 6)) k
            simp only [com, Fin.snoc_last, co_add] at this
            push_cast at this
            exact add_right_cancel this
          simp only [I, if_pos (hA _), if_pos hb, prod_const_one, mul_one, le_refl]
        · exact zero_le
    _ ≤ mean (each 142 fun _ => each 6 fun _ => entryLaw) fun A => m * ∏ g, I fun i => A i g :=
        mean_mono _ fun A _ => by rw [mean_mul, mul_comm]; gcongr
    _ ≤ m ^ 7 := by rw [mean_mul, pow_succ']; gcongr

theorem card_value : Fintype.card Value = (p ^ 256) ^ 7 := by
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
theorem card_bits : Fintype.card Bits = (2 ^ 256) ^ 142 := by simp only [Fintype.card_fun, Fintype.card_fin]
theorem hiding_holds : Hiding := by
  have h := leftover (distM 0 (comKey False)) (fun k r => com k.1 0 r) (t := 1 / 2 ^ 256) (by positivity) ?_
    fun r r' h => (collide h).trans_eq (by rw [card_value, Nat.cast_pow, Nat.cast_pow])
  · refine h.trans_eq ?_
    rw [div_div, ← pow_succ, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
  · rw [card_value, card_bits, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have e : ((p : ℕ) : ℝ) ^ 256 ≤ (2 ^ 256) ^ 20 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by norm_num) _
    have pos : (0 : ℝ) < 2 ^ 256 := by positivity
    generalize (2 : ℝ) ^ 256 = T at e pos
    calc _ ≤ (T ^ 20) ^ 7 := pow_le_pow_left₀ (by positivity) e _
      _ = _ := by field_simp
end MoulinUnaided.Whole.LatticeCommit
