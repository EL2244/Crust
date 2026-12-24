import Ml87.Glaze.Centred.Game.Proof.Engine.Defs
-- A copy of `Glaze.Centred.Game.Proof.Engine.Masks` at the constants of ML-DSA-87.
/-! # The pool on the engine: masks and reads -/
noncomputable section
namespace Glaze.Game.OnEngine
open Sign Fresh Finset
open Moulin (Fp)
variable {n s s' i j : ℕ} {a : Sign} {m : Fresh}

/-! ## Which value masks which round -/
@[simp] theorem bit_mem_signs : bit i ∈ signs n ↔ i < n := by simp [signs]
@[simp] theorem index_mem_signs : index i ∈ signs n ↔ i < 7 := by simp [signs]
@[simp] theorem masks_source : ¬ Masks n s (source a) := by
  rcases s with _ | _ | _ | _ | _ | s <;> simp [Masks, opens]
@[simp] theorem masks_bit : Masks n s (twin (bit i) j) ↔ i + 3 + s = n ∧ j = 0 := by
  rcases s with _ | _ | _ | _ | _ | s <;> simp [Masks, opens] <;> omega
@[simp] theorem masks_index : Masks n s (twin (index i) j) ↔ s = 0 ∧ i = 2 ∧ j = 0 ∨ s = 1 ∧ (i = 4 ∨ i = 5) ∧ j < 4 ∨
    s = 2 ∧ i = 6 ∧ j < 4 ∨ s = 3 ∧ (i = 4 ∨ i = 5) ∧ j = 4 ∨ s = 4 ∧ i = 3 ∧ j = 0 := by
  rcases s with _ | _ | _ | _ | _ | s <;> simp [Masks, opens] <;> omega
@[simp] theorem masks_key {b : Bool} : Masks n s (key b j) ↔ s = 0 ∧ b = true ∧ j < 3 := by
  rcases s with _ | _ | _ | _ | _ | s <;> cases b <;> simp [Masks, opens]
@[simp] theorem masks_mask : Masks n s (mask j) ↔ s = max (n - 2) 5 ∧ j = 0 := by
  rcases s with _ | _ | _ | _ | _ | s <;> simp [Masks, opens]
  omega

theorem Masks.round (h : Masks n s m) (h' : Masks n s' m) : s = s' := by
  rcases m with _ | ⟨_ | _, _⟩ | _ | _ <;> simp at h h' <;> omega
theorem Masks.used (h : Masks n s m) : m.Used n := by
  rcases m with _ | ⟨_ | _, _⟩ | _ | _ <;> simp [Fresh.Used] at h ⊢ <;> omega
theorem Masks.early (h : Masks n s' m) (lt : s' < s) : Early n s m := ⟨h.used, fun _ h' => h.round h' ▸ lt⟩
theorem early_source (h : a ∈ signs n) : Early n s (source a) := ⟨h, by simp⟩
theorem early_key (h : j < 3) : Early n s (key false j) := ⟨h, by simp⟩

/-! ## Pairs -/
theorem paired_self (h : a ∈ signs n) : Paired n (source a) (source a) := by
  refine ⟨h, h, rfl, rfl, ?_⟩
  rcases a with i | i <;> simp only [bit_mem_signs, index_mem_signs, Fresh.unit, Sign.unit] at h ⊢
  · split_ifs
    · simp [Kind.pairs]
    · obtain h | h : i + 2 - n = 0 ∨ i + 2 - n = 1 := by omega
      all_goals rw [h]; decide
  · interval_cases i <;> simp [Kind.pairs]
theorem paired_last (hn : 3 ≤ n) : Paired n (source (bit (n - 2))) (source (bit (n - 1))) := by
  have h2 : ¬ n - 2 + 2 < n := by omega
  have h1 : ¬ n - 1 + 2 < n := by omega
  have e2 : n - 2 + 2 - n = 0 := by omega
  have e1 : n - 1 + 2 - n = 1 := by omega
  simp only [Paired, Fresh.Used, Fresh.unit, Sign.unit, bit_mem_signs, h1, h2, e1, e2, if_false, true_and]
  exact ⟨by omega, by omega, by decide⟩
theorem paired_base (h : i < j) (hj : j < 3) : Paired n (source (index i)) (source (index j)) := by
  interval_cases j <;> interval_cases i <;> simp [Paired, Fresh.Used, Fresh.unit, Sign.unit, Kind.pairs]
theorem Masks.signed (h : Masks n s (twin a j)) : a ∈ signs n := by
  rcases a with i | i <;> simp at h ⊢ <;> omega
theorem Masks.paired (h : Masks n s (twin a j)) : Paired n (source a) (twin a j) := by
  refine ⟨h.signed, h.used, rfl, rfl, ?_⟩
  have u := h.used
  rcases a with i | i <;> simp only [Fresh.Used, Fresh.unit, Sign.unit] at u ⊢
  · simp [u, Kind.pairs]
  · obtain ⟨rfl | rfl, rfl⟩ | ⟨h4, h7, h5⟩ := u
    · simp [Kind.pairs]
    · simp [Kind.pairs]
    · interval_cases i <;> interval_cases j <;> simp [Kind.pairs]
theorem paired_key {v l : ℕ} (hv : v < 5) (hl : l < 3) : Paired n (key (3 ≤ v) l) (mask v) := by
  interval_cases v <;> interval_cases l <;> simp [Paired, Fresh.Used, Fresh.unit] <;> decide

/-! ## Counts -/
theorem opens_nodup : (opens n s).Nodup := by
  unfold opens
  rcases s with _ | _ | _ | _ | _ | s <;> split_ifs <;> simp [List.range_succ] at *
theorem length_opens : (opens n s).length = (if s = 0 then 3 else 0) + (if s + 3 ≤ n then 1 else 0) +
    [1, 8, 4, 2, 1].getD s 0 + if s = max (n - 2) 5 then 1 else 0 := by
  unfold opens
  rcases s with _ | _ | _ | _ | _ | s <;> split_ifs <;> simp at *
theorem sum_opens (hn : 3 ≤ n) : ∑ s ∈ range (max (n - 1) 6), (opens n s).length = n + 18 := by
  obtain ⟨k, hk⟩ : ∃ k, max (n - 1) 6 = k + 6 := ⟨max (n - 1) 6 - 6, by omega⟩
  have bits : (range (k + 6)).filter (· + 3 ≤ n) = range (n - 2) := by ext; simp; omega
  simp only [length_opens, sum_add_distrib, hk]
  rw [sum_ite_eq', sum_ite_eq', ← card_filter, bits, if_pos (by simp), if_pos (by simp; omega), card_range]
  simp [sum_range_succ']
  omega

theorem masking : Masking := fun _ hn => ⟨fun _ => opens_nodup, fun _ _ _ => Masks.round, fun _ m h =>
  ⟨h.used, by rintro _ rfl; simp at h, by rintro _ rfl; simp at h, by rintro _ rfl; exact (masks_mask.1 h).2⟩,
  fun _ => paired_self, sum_opens hn⟩

/-! ## What an opened value reads -/
section Reads
variable (n s) (w : Wires) (V : Submodule Fp Form) (t' : Fresh → Fp)
/-- The space holds what round `s` may read, and the second list of opened values agrees on earlier rounds. -/
structure Reads : Prop where
  one : 1 ∈ V
  x : ∀ y, Early n s y → w.x y ∈ V
  xx : ∀ y y', Paired n y y' → y ≠ y' → Early n s y → Early n s y' → w.xx y y' ∈ V
  t : ∀ s' < s, ∀ y, Masks n s' y → t' y = w.t y
/-- A formula lies in the space and is the same on both lists. -/
def Kept (F : Wires → Form) : Prop := F w ∈ V ∧ F { w with t := t' } = F w
variable {n s w V t'} {F G : Wires → Form}
theorem Kept.add (h : Kept w V t' F) (h' : Kept w V t' G) : Kept w V t' fun w => F w + G w :=
  ⟨add_mem h.1 h'.1, congrArg₂ _ h.2 h'.2⟩
theorem Kept.smul (c : Fp) (h : Kept w V t' F) : Kept w V t' fun w => c • F w := ⟨V.smul_mem c h.1, congrArg _ h.2⟩
namespace Reads
variable (R : Reads n s w V t') (far : Fp)
include R
theorem const : Kept w V t' fun _ => 1 := ⟨R.one, rfl⟩
theorem sign (h : a ∈ signs n) : Kept w V t' (·.sign a) := ⟨V.smul_mem _ (R.x _ (early_source h)), rfl⟩
theorem both {a' : Sign} (h : Paired n (source a) (source a')) (ne : a ≠ a') : Kept w V t' (·.both a a') :=
  ⟨V.smul_mem _ (R.xx _ _ h (by simpa) (early_source h.1) (early_source h.2.1)), rfl⟩
theorem times (s' : ℕ) (h : Masks n s' (twin a j)) (lt : s' < s) : Kept w V t' (·.times a j) :=
  ⟨V.smul_mem _ (add_mem (V.smul_mem _ (R.x _ (early_source h.signed)))
    (R.xx _ _ h.paired (by simp) (early_source h.signed) (h.early lt))), by simp only [Wires.times, R.t _ lt _ h]⟩
theorem chain (hn : 3 ≤ n) : ∀ d ≤ s, d + 2 ≤ n → Kept w V t' (·.chain n far d)
  | 0, _, _ => ((R.const.add (R.sign (by simp; omega))).smul _).add
      (((R.sign (by simp; omega)).add (R.both (paired_last hn) (by simp; omega))).smul _)
  | d + 1, h, h' => ((R.const.add (chain hn d (by omega) (by omega))).add (R.times d (by simp; omega) h)).smul _
theorem form (h : 0 < s) (T : ℕ) : Kept w V t' (·.form T) := by
  have b {i j} (h : i < j) (hj : j < 3) := R.both (paired_base h hj) (by simp; omega)
  unfold Wires.form
  simp only [Fin.sum_univ_eight]
  exact (((((((R.const.smul _).add ((R.sign (by simp)).smul _)).add ((R.sign (by simp)).smul _)).add
    ((b (by simp) (by simp)).smul _)).add ((R.sign (by simp)).smul _)).add ((b (by simp) (by simp)).smul _)).add
    ((b (by simp) (by simp)).smul _)).add ((R.times 0 (by simp) h).smul _)
theorem leaf (h : 1 < s) {b x z : ℕ} (hb : b < 2) (hx : x < 2) (hz : z < 2) : Kept w V t' (·.leaf b x z) :=
  (R.form (by omega) _).add (R.times 1 (by simp; omega) h)
theorem node (h : 2 < s) {b x : ℕ} (hb : b < 2) (hx : x < 2) : Kept w V t' (·.node b x) :=
  (R.leaf (by omega) hb hx (by omega)).add (R.times 2 (by simp; omega) h)
theorem side (h : 3 < s) {b : ℕ} (hb : b < 2) : Kept w V t' (·.side b) :=
  (R.node (by omega) hb (by omega)).add (R.times 3 (by simp; omega) h)
theorem carried (hn : 3 ≤ n) (h : Masks n s m) : Kept w V t' (·.carried n far m) := by
  rcases m with _ | ⟨i | i, j⟩ | ⟨b, l⟩ | v
  · simp at h
  · rw [masks_bit] at h
    exact R.const.add (R.chain far hn _ (by omega) (by omega))
  · obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl | rfl, hj⟩ | ⟨rfl, rfl, hj⟩ | ⟨rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := masks_index.1 h
    · exact R.both (paired_base (by omega) (by omega)) (by simp)
    · simpa only [Wires.carried, if_neg hj.ne] using R.form (by omega) _
    · simpa only [Wires.carried, if_neg hj.ne] using R.form (by omega) _
    · exact R.leaf (by omega) (by omega) (by omega) (by omega)
    · exact R.node (b := 0) (by omega) (by omega) (by omega)
    · exact R.node (b := 1) (by omega) (by omega) (by omega)
    · exact R.side (by omega) (by omega)
  · exact ⟨R.x _ (early_key (masks_key.1 h).2.2), rfl⟩
  · rw [masks_mask] at h
    exact ((R.chain far hn _ (by omega) (by omega)).smul _).add ((R.side (by omega) (by omega)).add (R.times 4 (by simp) (by omega)))
end Reads
end Reads

theorem reading : Reading := fun _ far _ _ _ hn h =>
  ⟨fun _ h1 hx hxx => (Reads.carried ⟨h1, hx, hxx, fun _ _ _ _ => rfl⟩ far hn h).1,
   fun _ ht => (Reads.carried (V := ⊤) ⟨trivial, fun _ _ => trivial, fun _ _ _ _ _ _ => trivial, ht⟩ far hn h).2⟩

end Glaze.Game.OnEngine
