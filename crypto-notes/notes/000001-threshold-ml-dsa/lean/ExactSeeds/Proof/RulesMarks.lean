import ExactSeeds.Statement.Simulator
import ExactSeeds.Proof.ValuesTools
/-! # The forms on a slot

Shift is the mask plus a term that reads neither the mask nor the number of the slot. Mark is a function of the leak. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common Protocol
open scoped BigOperators

/-- A one-hot vector picks one term of a sum. -/
theorem sum_unit {α : Type} [Semiring α] {i n : ℕ} (hi : i < n) (f : ℕ → α) :
    ∑ h ∈ range n, unit (some i) h * f h = f i := by
  rw [sum_eq_single i]
  · simp [unit]
  · intro b _ hb; simp [unit, hb.symm]
  · intro h; exact absurd (mem_range.2 hi) h

/-- A slot whose table vector is zero has its bit as its mark. -/
theorem mark_idle (a b : ℕ → Fp) (ζ : Fp) (B : ℕ → ZMod 2) (lam : ZMod 2) (v : Fp) :
    (Slot.mk a b ζ 0 B lam).mark v = lam := by simp [Slot.mark]

/-- A slot with the number `m` reads the table at `m + v`. -/
theorem mark_number (a b : ℕ → Fp) (ζ : Fp) {m : ℕ} (hm : m < 1088) (v : Fp) :
    (Slot.mk a b ζ (unit (some (m / 32))) (unit (some (m % 32))) 0).mark v = if Table ((m : Fp) + v) then 1 else 0 := by
  simp only [Slot.mark, zero_add, mul_assoc, ← mul_sum]
  rw [sum_unit (by omega), sum_unit (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod]

/-- Shift on one-hot vectors of the place `i` is the mask plus the entry and the error there. -/
theorem shift_place {n : ℕ} (P : Part) (hP : P.width * P.height = n * 256) (i : Fin (n * 256)) (e : Vec n ℤ) (ζ : Fp)
    (A B : ℕ → ZMod 2) (lam : ZMod 2) (δ : ℕ → Fp) :
    (Slot.mk (unit (some (i.val / P.width))) (unit (some (i.val % P.width))) ζ A B lam).shift P (entry e P.width) δ =
      ζ + (e i + δ (i.val / P.width)) := by
  have hw : 0 < P.width := by cases P <;> decide
  have hh : i.val / P.width < P.height := by
    rw [Nat.div_lt_iff_lt_mul hw]; exact i.2.trans_eq (hP.symm.trans (Nat.mul_comm _ _))
  simp only [Slot.shift, Slot.fetch]
  rw [sum_unit hh, sum_unit (Nat.mod_lt _ hw)]
  simp [entry, Nat.div_add_mod]

section Slots
variable {n : ℕ} (σ : Sorting n) (w : ℕ) (x : Vec n (Kind × ℤ)) (j : ℕ) (ζ ζ' : Fp) (o : Choice) (m : Fin 1088)
theorem slotOf_zeta : (slotOf σ w x j ζ o).zeta = ζ := by
  unfold slotOf; dsimp only; split
  · rfl
  · split
    · rfl
    · split <;> rfl
theorem slotOf_a : (slotOf σ w x j ζ o).a = (slotOf σ w x j ζ' (o.1, m)).a := by
  unfold slotOf; dsimp only; split
  · rfl
  · split
    · rfl
    · split <;> rfl
theorem slotOf_b : (slotOf σ w x j ζ o).b = (slotOf σ w x j ζ' (o.1, m)).b := by
  unfold slotOf; dsimp only; split
  · rfl
  · split
    · rfl
    · split <;> rfl
/-- The part of Shift that reads neither the mask nor the number of the slot. -/
def offset (p : Option ℕ × Option ℕ) (P : Part) (e : ℕ → ℕ → Fp) (δ : ℕ → Fp) : Fp :=
  (slotOf σ w x j 0 (p, 0)).shift P e δ
/-- Shift is the mask plus a term that reads neither the mask nor the number. -/
theorem shift_slotOf (P : Part) (e : ℕ → ℕ → Fp) (δ : ℕ → Fp) :
    (slotOf σ w x j ζ o).shift P e δ = ζ + offset σ w x j o.1 P e δ := by
  simp only [offset, Slot.shift, Slot.fetch, slotOf_zeta, zero_add, slotOf_a σ w x j ζ 0 o 0, slotOf_b σ w x j ζ 0 o 0]
end Slots

/-- The near places of a leak are those of the kinds. -/
theorem near_leak {n : ℕ} (x : Vec n (Kind × ℤ)) (e : Vec n ℤ) :
    near (fun i => leakAt (x i).1 (x i).2 (e i) : Leak n) = ({i | (x i).1 ≠ .far} : Finset (Fin (n * 256))) := rfl

/-- After any errors `δ`, and on a reply that lies `d` off the value of Shift, the mark follows from the leak. -/
theorem mark_slotOf {n : ℕ} (σ : Sorting n) (P : Part) (hP : P.width * P.height = n * 256) (x : Vec n (Kind × ℤ))
    (e : Vec n ℤ) (j : ℕ) (ζ : Fp) (o : Choice) (δ : ℕ → Fp) (d : Fp) :
    (slotOf σ P.width x j ζ o).mark ((slotOf σ P.width x j ζ o).shift P (entry e P.width) δ + d) =
      markOf σ P.width (fun i => leakAt (x i).1 (x i).2 (e i)) j δ d := by
  unfold slotOf markOf
  rw [near_leak]; dsimp only
  generalize ({i | (x i).1 ≠ .far} : Finset (Fin (n * 256))) = S
  by_cases hO : σ.Over S
  · simp only [hO, if_true, mark_idle]
    by_cases hj : j = 0 <;> simp [hj]
  · simp only [hO, if_false]
    cases (S.sort (· ≤ ·))[j]? with
    | none => simp [mark_idle]
    | some i =>
      dsimp only
      by_cases hl : (x i).1 = .live
      · have hm : ∀ m : ℕ, m = (if (o.2.val : Fp) = (x i).2 - ζ then o.2.val else (((x i).2 : Fp) - ζ).val) →
            m < 1088 ∧ (m : Fp) = (x i).2 - ζ := by
          rintro m rfl
          split
          · exact ⟨o.2.2, ‹_›⟩
          · exact ⟨(ZMod.val_lt _).trans (by norm_num), ZMod.natCast_zmod_val _⟩
        obtain ⟨h1, h2⟩ := hm _ rfl
        rw [if_pos hl, mark_number _ _ _ h1, shift_place P hP, h2]
        have : ((x i).2 : Fp) - ζ + (ζ + ((e i : Fp) + δ (i.val / P.width)) + d) =
            (((x i).2 + e i : ℤ) : Fp) + δ (i.val / P.width) + d := by push_cast; ring
        simp only [this, leakAt, hl, if_true, reduceCtorEq, false_or, true_and]
      · rw [if_neg hl, mark_idle]
        simp [leakAt, hl]
/-- The same for any reply `v` to Shift. -/
theorem mark_reply {n : ℕ} (σ : Sorting n) (P : Part) (hP : P.width * P.height = n * 256) (x : Vec n (Kind × ℤ))
    (e : Vec n ℤ) (j : ℕ) (ζ : Fp) (o : Choice) (δ : ℕ → Fp) (v : Fp) :
    (slotOf σ P.width x j ζ o).mark v = markOf σ P.width (fun i => leakAt (x i).1 (x i).2 (e i)) j δ
      (v - (slotOf σ P.width x j ζ o).shift P (entry e P.width) δ) := by
  rw [← mark_slotOf σ P hP x e j ζ o, add_sub_cancel]

/-- With no error and a true reply, all marks of a part are 0 exactly if the part is clear. -/
theorem markOf_clear {n : ℕ} (σ : Sorting n) (w : ℕ) (l : Leak n) :
    (∀ j < σ.slots, markOf σ w l j 0 0 = 0) ↔ σ.Clear l := by
  unfold Sorting.Clear markOf
  by_cases hO : σ.Over (near l)
  · simp only [hO, if_true, not_true, false_and, iff_false, not_forall]
    exact ⟨0, σ.pos, by simp⟩
  simp only [hO, if_false, not_false_iff, true_and, Pi.zero_apply, add_zero]
  constructor
  · intro h i hi
    have hn : i ∈ near l := by
      rcases hi with hi | hi <;> simp [near, hi]
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ((mem_sort (· ≤ ·)).2 hn)
    have hlt : j < σ.slots := by
      have h1 := (List.getElem?_eq_some_iff.1 hj).1
      rw [length_sort] at h1
      exact h1.trans_le (not_lt.1 fun h2 => hO (σ.full _ h2))
    have := h j hlt
    simp only [hj] at this
    rw [if_pos (by exact hi)] at this
    exact one_ne_zero this
  · intro h j _
    split
    · rfl
    · rename_i i _
      exact if_neg (h i)
/-- A slot beyond the count of slots has the mark 0. -/
theorem markOf_beyond {n : ℕ} (σ : Sorting n) (w : ℕ) (l : Leak n) {j : ℕ} (hj : σ.slots ≤ j) (δ : ℕ → Fp) (d : Fp) :
    markOf σ w l j δ d = 0 := by
  unfold markOf
  split
  · exact if_neg (by have := σ.pos; omega)
  · rename_i hO
    have : ((near l).sort (· ≤ ·))[j]? = none :=
      List.getElem?_eq_none (by rw [length_sort]; exact (not_lt.1 fun h2 => hO (σ.full _ h2)).trans hj)
    simp only [this]

/-! ## The three parts of an attempt -/

section Parts
variable (σ : Slots) (s : Pair) (c : Chal) (j : ℕ) (ζ : Fp) (o : Choice) (δ : ℕ → Fp) (v : Fp)
theorem mark_low (w : Vec 6 Fq) : (slotOf σ.low 64 (spotsW w) j ζ o).mark v = markOf σ.low 64 (leakW w (scale c s.2)) j δ
    (v - (slotOf σ.low 64 (spotsW w) j ζ o).shift .low (shiftsOf s c .low) δ) := by
  have e : leakW w (scale c s.2) = fun i => leakAt (spotsW w i).1 (spotsW w i).2 (scale c s.2 i) := by
    funext i; simp only [leakW, spotsW]
  rw [e]
  exact mark_reply σ.low .low rfl (spotsW w) (scale c s.2) j ζ o δ v
theorem mark_kept (k : Vec 3 ℤ) (f : Vec 2 ℤ) : (slotOf σ.kept 32 (spotsY k) j ζ o).mark v =
    markOf σ.kept 32 (keptOf (leakY (join k f) (scale c s.1))) j δ
      (v - (slotOf σ.kept 32 (spotsY k) j ζ o).shift .kept (shiftsOf s c .kept) δ) := by
  rw [keptOf_leakY, keptOf_join]
  exact mark_reply σ.kept .kept rfl (spotsY k) (keptOf (scale c s.1)) j ζ o δ v
theorem mark_fresh (k : Vec 3 ℤ) (f : Vec 2 ℤ) : (slotOf σ.fresh 32 (spotsY f) j ζ o).mark v =
    markOf σ.fresh 32 (freshOf (leakY (join k f) (scale c s.1))) j δ
      (v - (slotOf σ.fresh 32 (spotsY f) j ζ o).shift .fresh (shiftsOf s c .fresh) δ) := by
  rw [freshOf_leakY, freshOf_join]
  exact mark_reply σ.fresh .fresh rfl (spotsY f) (freshOf (scale c s.1)) j ζ o δ v
end Parts
/-- The marks on the low side are all 0 exactly if the low part is clear. -/
theorem onSlots_low (σ : Slots) (l : Leak 6) (g : PerSlot (ZMod 2)) (hg : ∀ j, g .low j = markOf σ.low 64 l j 0 0) :
    onSlots σ false g = 0 ↔ σ.low.Clear l := by
  rw [← markOf_clear σ.low 64 l]
  constructor
  · intro h j hj
    have := congrFun (congrFun h .low) j
    simpa [onSlots, OnSide, Slots.count, hj, hg] using this
  · intro h; funext P j
    cases P <;> simp [onSlots, OnSide, Slots.count, hg]
    exact h j
/-- The marks on the side of the nonce are all 0 exactly if both of its parts are clear. -/
theorem onSlots_nonce (σ : Slots) (l : Leak 5) (g : PerSlot (ZMod 2))
    (hk : ∀ j, g .kept j = markOf σ.kept 32 (keptOf l) j 0 0) (hf : ∀ j, g .fresh j = markOf σ.fresh 32 (freshOf l) j 0 0) :
    onSlots σ true g = 0 ↔ σ.ClearY l := by
  rw [Slots.ClearY, ← markOf_clear σ.kept 32, ← markOf_clear σ.fresh 32]
  constructor
  · refine fun h => ⟨fun j hj => ?_, fun j hj => ?_⟩
    · simpa [onSlots, OnSide, Slots.count, hj, hk] using congrFun (congrFun h .kept) j
    · simpa [onSlots, OnSide, Slots.count, hj, hf] using congrFun (congrFun h .fresh) j
  · rintro ⟨h1, h2⟩; funext P j
    cases P <;> simp [onSlots, OnSide, Slots.count, hk, hf]
    exacts [h1 j, h2 j]

theorem marks : Marks := fun _ σ P x e ζ o hP =>
  ⟨fun j δ d => mark_slotOf σ P hP x e j (ζ j) (o j) δ d, markOf_clear σ _ _⟩
end ExactSeeds.Proof
