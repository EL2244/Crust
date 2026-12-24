import Ml87.Glaze.Joined.Proof.Engine.Defs
-- A copy of `Glaze.Joined.Proof.Engine.Masks` at the constants of ML-DSA-87.
/-! # The pool in a session of the engine: twins and reads -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Sign Fresh Finset
open Moulin (Fp)
variable {n s s' i j : ℕ} {w : Bool} {a : Sign} {m : Fresh}

/-! ## Which value masks which round -/
@[simp] theorem bit_mem_signs : bit i ∈ signs n w ↔ i < n := by simp [signs]
@[simp] theorem index_mem_signs : index i ∈ signs n w ↔ i < 6 + w.toNat := by simp [signs]
@[simp] theorem masks_source : ¬ Masks n w s (source a) := by
  cases w <;> rcases s with _ | _ | _ | _ | _ | s <;> simp [Masks, opens]
@[simp] theorem masks_mask : ¬ Masks n w s mask := by
  cases w <;> rcases s with _ | _ | _ | _ | _ | s <;> simp [Masks, opens]
@[simp] theorem masks_bit : Masks n w s (twin (bit i) j) ↔ i + 3 + s = n ∧ j = 0 := by
  cases w <;> rcases s with _ | _ | _ | _ | _ | s <;> simp [Masks, opens] <;> omega
@[simp] theorem masks_index : Masks n w s (twin (index i) j) ↔ s = 0 ∧ i = 2 ∧ j = 0 ∨ s = 1 ∧ (i = 4 ∨ i = 5) ∧ j < 2 + 2 * w.toNat ∨
    w.toNat = 1 ∧ s = 2 ∧ i = 6 ∧ j < 4 ∨ s = 2 + w.toNat ∧ (i = 4 ∨ i = 5) ∧ j = 2 + 2 * w.toNat ∨ s = 3 + w.toNat ∧ i = 3 ∧ j = 0 := by
  cases w <;> rcases s with _ | _ | _ | _ | _ | s <;> simp [Masks, opens] <;> omega

theorem Masks.round (h : Masks n w s m) (h' : Masks n w s' m) : s = s' := by
  rcases m with _ | ⟨_ | _, _⟩ | _ <;> simp at h h' <;> omega
theorem Masks.used (h : Masks n w s m) : m.Used n w := by
  cases w <;> rcases m with _ | ⟨_ | _, _⟩ | _ <;> simp [Fresh.Used] at h ⊢ <;> omega
theorem Masks.prior (h : Masks n w s' m) (lt : s' < s) : Prior n w s m := ⟨h.used, by rintro rfl; simp at h, fun _ h' => h.round h' ▸ lt⟩
theorem prior_source (h : a ∈ signs n w) : Prior n w s (source a) := ⟨h, nofun, by simp⟩

/-! ## Pairs -/
theorem paired_self (h : a ∈ signs n w) : Paired n w (source a) (source a) := by
  refine ⟨h, h, rfl, rfl, ?_⟩
  rcases a with i | i <;> simp only [bit_mem_signs, index_mem_signs, Fresh.unit, unitOf] at h ⊢
  · split_ifs
    · simp [Kind.pairs]
    · obtain h | h : i + 2 - n = 0 ∨ i + 2 - n = 1 := by omega
      all_goals rw [h]; simp [Kind.pairs]
  · cases w <;> simp only [Bool.toNat_true, Bool.toNat_false] at h <;> interval_cases i <;> simp [Kind.pairs, Kind.width]
theorem paired_last (hn : 3 ≤ n) : Paired n w (source (bit (n - 2))) (source (bit (n - 1))) := by
  have h2 : ¬ n - 2 + 2 < n := by omega
  have h1 : ¬ n - 1 + 2 < n := by omega
  have e2 : n - 2 + 2 - n = 0 := by omega
  have e1 : n - 1 + 2 - n = 1 := by omega
  simp only [Paired, Fresh.Used, Fresh.unit, unitOf, bit_mem_signs, h1, h2, e1, e2, if_false, true_and]
  exact ⟨by omega, by omega, by simp [Kind.pairs]⟩
theorem paired_base (h : i < j) (hj : j < 3) : Paired n w (source (index i)) (source (index j)) := by
  interval_cases j <;> interval_cases i <;> simp [Paired, Fresh.Used, Fresh.unit, unitOf, Kind.pairs] <;> omega
theorem Masks.signed (h : Masks n w s (twin a j)) : a ∈ signs n w := by
  cases w <;> rcases a with i | i <;> simp at h ⊢ <;> omega
theorem Masks.paired (h : Masks n w s (twin a j)) : Paired n w (source a) (twin a j) := by
  refine ⟨h.signed, h.used, rfl, rfl, ?_⟩
  have u := h.used
  rcases a with i | i <;> simp only [Fresh.Used, Fresh.unit, unitOf] at u ⊢
  · simp [u, Kind.pairs]
  · obtain ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, h5⟩ | ⟨rfl, hw, h5⟩ := u
    · simp [Kind.pairs]
    · simp [Kind.pairs]
    all_goals cases w <;> simp [Kind.pairs, Kind.width] at * <;> omega

/-! ## Counts -/
theorem opens_nodup : (opens n w s).Nodup := by
  unfold opens
  cases w <;> rcases s with _ | _ | _ | _ | _ | s <;> split_ifs <;> simp [List.range_succ] at *
theorem length_opens : (opens n w s).length = (if s + 3 ≤ n then 1 else 0) + (if w then [1, 8, 4, 2, 1] else [1, 4, 2, 1]).getD s 0 := by
  unfold opens
  cases w <;> rcases s with _ | _ | _ | _ | _ | s <;> split_ifs <;> simp at *
theorem sum_opens (hn : 3 ≤ n) : ∑ s ∈ range (max (n - 2) (4 + w.toNat)), (opens n w s).length = n + 6 + 8 * w.toNat := by
  obtain ⟨k, hk⟩ : ∃ k, max (n - 2) (4 + w.toNat) = k + (4 + w.toNat) := ⟨max (n - 2) (4 + w.toNat) - (4 + w.toNat), by omega⟩
  have bits : (range (k + (4 + w.toNat))).filter (· + 3 ≤ n) = range (n - 2) := by ext; simp; omega
  simp only [length_opens, sum_add_distrib, hk]
  rw [← card_filter, bits, card_range]
  cases w <;> simp [sum_range_succ'] <;> omega

/-! ## What an opened value reads -/
section Reads
variable (n w s) (v : Wires) (V : Submodule Fp Form) (t' : Fresh → Fp)
/-- The space holds what round `s` may read, and the second list of opened values agrees on earlier rounds. -/
structure Reads : Prop where
  one : 1 ∈ V
  x : ∀ y, Prior n w s y → v.x y ∈ V
  xx : ∀ y y', Paired n w y y' → y ≠ y' → Prior n w s y → Prior n w s y' → v.xx y y' ∈ V
  t : ∀ s' < s, ∀ y, Masks n w s' y → t' y = v.t y
/-- A formula lies in the space and is the same on both lists. -/
def Kept (F : Wires → Form) : Prop := F v ∈ V ∧ F { v with t := t' } = F v
variable {n w s v V t'} {F G : Wires → Form}
theorem Kept.add (h : Kept v V t' F) (h' : Kept v V t' G) : Kept v V t' fun v => F v + G v :=
  ⟨add_mem h.1 h'.1, congrArg₂ _ h.2 h'.2⟩
theorem Kept.smul (c : Fp) (h : Kept v V t' F) : Kept v V t' fun v => c • F v := ⟨V.smul_mem c h.1, congrArg _ h.2⟩
namespace Reads
variable (R : Reads n s w v V t') (far : Fp)
include R
theorem const : Kept v V t' fun _ => 1 := ⟨R.one, rfl⟩
theorem sign (h : a ∈ signs n w) : Kept v V t' (·.sign a) := ⟨V.smul_mem _ (R.x _ (prior_source h)), rfl⟩
theorem both {a' : Sign} (h : Paired n w (source a) (source a')) (ne : a ≠ a') : Kept v V t' (·.both a a') :=
  ⟨V.smul_mem _ (R.xx _ _ h (by simpa) (prior_source h.1) (prior_source h.2.1)), rfl⟩
theorem times (s' : ℕ) (h : Masks n w s' (twin a j)) (lt : s' < s) : Kept v V t' (·.times a j) :=
  ⟨V.smul_mem _ (add_mem (V.smul_mem _ (R.x _ (prior_source h.signed)))
    (R.xx _ _ h.paired (by simp) (prior_source h.signed) (h.prior lt))), by simp only [Wires.times, R.t _ lt _ h]⟩
theorem chain (hn : 3 ≤ n) : ∀ d ≤ s, d + 2 ≤ n → Kept v V t' (·.chain n far d)
  | 0, _, _ => ((R.const.add (R.sign (by simp; omega))).smul _).add
      (((R.sign (by simp; omega)).add (R.both (paired_last hn) (by simp; omega))).smul _)
  | d + 1, h, h' => ((R.const.add (chain hn d (by omega) (by omega))).add (R.times d (by simp; omega) h)).smul _
theorem form (h : 0 < s) (T : ℕ) : Kept v V t' (·.form w T) := by
  have b {i j} (h : i < j) (hj : j < 3) := R.both (paired_base h hj) (by simp; omega)
  have g {i} (h : i < 3) := R.sign (a := index i) (by simp; omega)
  unfold Wires.form
  simp only [Fin.sum_univ_eight]
  exact (((((((R.const.smul _).add ((g (by simp)).smul _)).add ((g (by simp)).smul _)).add
    ((b (by simp) (by simp)).smul _)).add ((g (by simp)).smul _)).add ((b (by simp) (by simp)).smul _)).add
    ((b (by simp) (by simp)).smul _)).add ((R.times 0 (by simp) h).smul _)
theorem leaf (h : 1 < s) {b j : ℕ} (hb : b < 2) (hj : j < 2 + 2 * w.toNat) : Kept v V t' (·.leaf w b j) :=
  (R.form (by omega) _).add (R.times 1 (by simp; omega) h)
theorem node (h : 1 + w.toNat < s) {b x : ℕ} (hb : b < 2) (hx : x < 2) : Kept v V t' (·.node w b x) := by
  cases w
  · exact R.leaf (by omega) hb (by omega)
  · exact (R.leaf (by omega) hb (by simp; omega)).add (R.times 2 (by simp; omega) h)
theorem side (h : 2 + w.toNat < s) {b : ℕ} (hb : b < 2) : Kept v V t' (·.side w b) :=
  (R.node (by omega) hb (by omega)).add (R.times _ (by cases w <;> simp <;> omega) h)
theorem carried (hn : 3 ≤ n) (h : Masks n w s m) : Kept v V t' (·.carried n far w m) := by
  have pw : 2 ^ (1 + w.toNat) = 2 + 2 * w.toNat := by cases w <;> rfl
  rcases m with _ | ⟨i | i, j⟩ | _
  · simp at h
  · rw [masks_bit] at h
    exact R.const.add (R.chain far hn _ (by omega) (by omega))
  · obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl | rfl, hj⟩ | ⟨hw, rfl, rfl, hj⟩ | ⟨rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := masks_index.1 h
    · exact R.both (paired_base (by omega) (by omega)) (by simp)
    · simpa only [Wires.carried, pw, if_neg hj.ne] using R.form (by omega) _
    · simpa only [Wires.carried, pw, if_neg hj.ne] using R.form (by omega) _
    · exact R.leaf (by omega) (by omega) (by omega)
    · simpa only [Wires.carried, pw, if_true] using R.node (b := 0) (by omega) (by omega) (by omega)
    · simpa only [Wires.carried, pw, if_true] using R.node (b := 1) (by omega) (by omega) (by omega)
    · exact R.side (by omega) (by omega)
  · simp at h
theorem coin (hn : 3 ≤ n) (h : max (n - 2) (4 + w.toNat) ≤ s) : Kept v V t' (·.E n far w) :=
  ((R.chain far hn _ (by omega) (by omega)).smul _).add ((R.side (by omega) (by omega)).add (R.times (3 + w.toNat) (by simp) (by omega)))
end Reads
end Reads

/-- An opened value reads no twin of its own round or a later one, no square and no mask, and opened values of earlier rounds alone. -/
theorem reading (far : Fp) (v : Wires) (hn : 3 ≤ n) (h : Masks n w s m) :
    (∀ V : Submodule Fp Form, 1 ∈ V → (∀ y, Prior n w s y → v.x y ∈ V) →
      (∀ y y', Paired n w y y' → y ≠ y' → Prior n w s y → Prior n w s y' → v.xx y y' ∈ V) → v.carried n far w m ∈ V) ∧
    ∀ t', (∀ s' < s, ∀ y, Masks n w s' y → t' y = v.t y) → ({ v with t := t' } : Wires).carried n far w m = v.carried n far w m :=
  ⟨fun _ h1 hx hxx => (Reads.carried ⟨h1, hx, hxx, fun _ _ _ _ => rfl⟩ far hn h).1,
   fun _ ht => (Reads.carried (V := ⊤) ⟨trivial, fun _ _ => trivial, fun _ _ _ _ _ _ => trivial, ht⟩ far hn h).2⟩
/-- A coin reads no mask. -/
theorem reading_coin (far : Fp) (v : Wires) (hn : 3 ≤ n) (V : Submodule Fp Form) (h1 : 1 ∈ V) (hx : ∀ y, y.Used n w → y ≠ mask → v.x y ∈ V)
    (hxx : ∀ y y', Paired n w y y' → y ≠ mask → y' ≠ mask → v.xx y y' ∈ V) : v.E n far w ∈ V :=
  (Reads.coin (s := max (n - 2) (4 + w.toNat)) (t' := v.t) ⟨h1, fun y hy => hx y hy.1 hy.2.1, fun y y' h _ a b => hxx y y' h a.2.1 b.2.1, fun _ _ _ _ => rfl⟩ far hn le_rfl).1

end Glaze.Game.Joined.OnEngine
