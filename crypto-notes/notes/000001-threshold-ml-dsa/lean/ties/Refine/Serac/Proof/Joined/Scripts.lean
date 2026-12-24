import Refine.Serac.Proof.TablesTrue.Forms
import Refine.NunatakCores.Proof.Circuit.TotalAdd
/-! # The scripts of the tables return on steady gates -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Classical
open _root_.MoulinCores.Circuits
open Refine.NunatakCores (Script item Gate.xor Gate.keep)
open Refine.NunatakCores.Proof (Steady seq item_spec item_then foldlM_spec mapM_spec spec_of_eq)
open Refine.SeedEngine.Batch.Build (vec)
open Refine.Serac.Proof.OnBits
variable {C B P : Type}

/-- Steady gates with sums. -/
structure Summed (S : tables.Sums C B P) (St : C → ℕ → Prop) (Ext : C → C → Prop) (Has : C → B → Prop) (Pub : C → P → Prop) (M : ℕ) : Prop
    extends Steady (Draw.gates S) St Ext Has Pub M where
  sum : ∀ {c n l b}, St c n → n + (l.length + 1) < 2 ^ 31 → l ≠ [] → (∀ w ∈ l, Has c w) →
    S.sum c (vec l).slice b ⦃ w c' => St c' (n + (l.length + 1)) ∧ Ext c c' ∧ Has c' w ⦄
  big : 70 ≤ M
/-- A table on n bits whose thresholds have a bit under t, and whose aliases differ from the index in more than a constant. -/
def Usable (cells : List Cell) (n t : ℕ) : Prop := n ≤ 6 ∧ cells.length = 2 ^ n ∧ (∃ k < t, ∃ j < 2 ^ n, bitAt (cells.map (·.1))[j]! k = 1) ∧
  ∀ i < n, ∃ j < 2 ^ n, bitAt (cells.map (·.2))[j]! i + bitAt j i ≠ bitAt (cells.map (·.2))[0]! i + bitAt 0 i
instance (cells n t) : Decidable (Usable cells n t) := by unfold Usable; infer_instance
/-- The form names a product that is not the empty one. -/
def Names (L form : ℕ) : Prop := ∃ a, 0 < a ∧ a < L ∧ form.testBit a
theorem pow_le64 {n : ℕ} (h : n ≤ 6) : 2 ^ n ≤ 64 := Nat.pow_le_pow_right (by norm_num) h
theorem names_or_one {n k j : ℕ} {values : List ℕ} (hn : n ≤ 6) (hl : values.length = 2 ^ n) (hj : j < 2 ^ n) (h : bitAt values[j]! k = 1) :
    Names (2 ^ n) (column values k) ∨ column values k = 1 := by
  by_cases c : Names (2 ^ n) (column values k)
  · exact .inl c
  have no : ∀ a, 0 < a → a < 2 ^ n → ¬ (column values k).testBit a := fun a h1 h2 h3 => c ⟨a, h1, h2, h3⟩
  have e := (ev_const no j).symm.trans ((ev_column hn hl k hj).trans h)
  refine .inr (Nat.eq_of_testBit_eq fun a => ?_)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · revert e; cases (column values k).testBit 0 <;> simp [val2]
  · rw [show Nat.testBit 1 a = false from Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]
    rcases lt_or_ge a (2 ^ n) with h | h
    exacts [by simpa using no a ha h, by simpa using column_high hl k h]
theorem names_flip {n i j : ℕ} {values : List ℕ} (hn : n ≤ 6) (hl : values.length = 2 ^ n) (hi : i < n) (hj : j < 2 ^ n)
    (h : bitAt values[j]! i + bitAt j i ≠ bitAt values[0]! i + bitAt 0 i) : Names (2 ^ n) (column values i ^^^ 2 ^ 2 ^ i) := by
  by_contra c
  have no : ∀ a, 0 < a → a < 2 ^ n → ¬ (column values i ^^^ 2 ^ 2 ^ i).testBit a := fun a h1 h2 h3 => c ⟨a, h1, h2, h3⟩
  have lt : 2 ^ i < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hi
  have top := pow_le64 hn
  have one (y : ℕ) (hy : y < 2 ^ n) := (ev_const no y).symm.trans (ev_flip lt _ y)
  have a := one j hj
  have b := one 0 (Nat.two_pow_pos n)
  rw [ev_column hn hl i hj, inside_pow i (by omega) j (by omega)] at a
  rw [ev_column hn hl i (Nat.two_pow_pos n), inside_pow i (by omega) 0 (by omega)] at b
  exact h (a.symm.trans b)
theorem ones_lt : ∀ a < 64, (ones a).length = 1 → 2 ^ (ones a)[0]! ≤ a := by decide +kernel
theorem lowest_lt : ∀ a < 64, 0 < a → (ones a).length ≠ 1 → 0 < lowest a ∧ lowest a < a := by decide +kernel

variable {S : tables.Sums C B P} {St Ext Has Pub M} (T : Summed S St Ext Has Pub M) {c : C} {n : ℕ}
include T

theorem products_total {bits : List B} (h : St c n) (h0 : bits ≠ []) (h6 : bits.length ≤ 6) (hn : n + 2 ^ bits.length * (4 * M) < 2 ^ 31)
    (hb : ∀ w ∈ bits, Has c w) : Draw.products (Draw.gates S) bits c ⦃ out c' => St c' (n + 2 ^ bits.length * (4 * M)) ∧ Ext c c' ∧
      out.length = 2 ^ bits.length ∧ ∀ w ∈ out, Has c' w ⦄ := by
  have l0 := List.length_pos_iff.2 h0
  have top := pow_le64 h6
  have pos := Nat.two_pow_pos bits.length
  unfold Draw.products
  refine item_then l0 (spec_mono (foldlM_spec _ _ (fun pre s d => St d (n + pre.length * (4 * M)) ∧ Ext c d ∧ s.length = pre.length + 1 ∧
    ∀ w ∈ s, Has d w) _ c ⟨by simpa using h, T.refl _, rfl, by simpa using hb _ (List.getElem_mem l0)⟩ ?_) ?_)
  · rintro pre a post s d e ⟨h1, h2, h3, h4⟩
    have lt : pre.length < 2 ^ bits.length - 1 := by have := congrArg List.length e; simp at this; omega
    have ea : a = pre.length + 1 := by
      have := congrArg (·[pre.length]?) e
      simp [List.getElem?_range' lt] at this; omega
    have cost : (pre.length + 1) * (4 * M) ≤ 2 ^ bits.length * (4 * M) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at cost
    refine seq (R := fun w d' => St d' (n + pre.length * (4 * M) + 4 * M) ∧ Ext d d' ∧ Has d' w) ?_ ?_
    · split
      · have := ones_lt a (by omega) ‹_›
        have hi : (ones a)[0]! < bits.length := by
          by_contra q; have := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 q); omega
        exact spec_mono (item_spec d hi) fun ⟨x, d'⟩ ⟨u, v⟩ => by
          subst u v; exact ⟨T.mono h1 (by omega), T.refl _, T.has h2 (hb _ (List.getElem_mem hi))⟩
      · have := lowest_lt a (by omega) (by omega) ‹_›
        refine item_then (by omega) (item_then (by omega) (T.keep h1 (by simp; omega) (by simp) ?_ (by simp)))
        simp only [List.mem_singleton, forall_eq]
        exact ⟨h4 _ (List.getElem_mem _), h4 _ (List.getElem_mem _)⟩
    · rintro w d' ⟨u, v, x⟩
      refine .ret ⟨by simpa [Nat.add_mul, Nat.add_assoc] using u, T.trans h2 v, by simp [h3], fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      exacts [T.has v (h4 y hy), List.mem_singleton.1 hy ▸ x]
  · rintro ⟨out, d⟩ ⟨h1, h2, h3, h4⟩
    simp only [List.length_range'] at h1 h3
    exact ⟨T.mono h1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _), h2, by show out.length = _; omega, h4⟩

theorem terms_total {all further : List B} {form : ℕ} (h : St c n) (hn : n + M < 2 ^ 31) (hl : all.length ≤ 64) (hf : further.length ≤ 1)
    (ha : ∀ w ∈ all, Has c w) (hw : ∀ w ∈ further, Has c w) : Draw.terms S all form further c ⦃ o c' => St c' (n + M) ∧ Ext c c' ∧
      (∀ w ∈ o, Has c' w) ∧ (o = none → ¬ Names all.length form) ⦄ := by
  have big := T.big
  unfold Draw.terms
  split
  · rename_i e
    refine .ret ⟨T.mono h (by omega), T.refl _, by simp, fun _ ⟨a, h1, h2, h3⟩ => ?_⟩
    simp only [List.isEmpty_iff, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at e
    exact e.2 (all[a], a) (List.mem_zipIdx_iff_getElem?.2 (by simp [h2])) (by simp [h1, h3])
  · rename_i e
    have len : ((all.zipIdx.filter fun x => 0 < x.2 ∧ form.testBit x.2).map (·.1)).length ≤ 64 := by
      rw [List.length_map]; exact (List.length_filter_le ..).trans (by simpa using hl)
    refine spec_bind (T.sum h (by rw [List.length_append]; omega) (by simpa using e) fun w m => ?_) ?_
    · rcases List.mem_append.1 m with m | m
      · exact hw w m
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
        exact ha _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hx).1))
    · rintro ⟨w, d⟩ ⟨u, v, x⟩
      exact .ret ⟨T.mono u (by rw [List.length_append]; omega), v, by simpa using x, by simp⟩

theorem below_total {cells : List Cell} {all fair : List B} (h : St c n) (hn : n + fair.length * (6 * M) < 2 ^ 31) (hl : all.length ≤ 64)
    (ha : ∀ w ∈ all, Has c w) (hw : ∀ w ∈ fair, Has c w)
    (hk : ∃ k < fair.length, Names all.length (column (cells.map (·.1)) k) ∨ column (cells.map (·.1)) k = 1) :
    Draw.below S cells all fair c ⦃ w c' => St c' (n + fair.length * (6 * M)) ∧ Ext c c' ∧ Has c' w ⦄ := by
  have big := T.big
  obtain ⟨k, k1, k2⟩ := hk
  unfold Draw.below
  refine seq (foldlM_spec _ _ (fun pre (s : Option B) d => St d (n + pre.length * (6 * M)) ∧ Ext c d ∧ (∀ w ∈ s, Has d w) ∧ (k < pre.length → s ≠ none))
    _ c ⟨by simpa using h, T.refl _, by simp, by simp⟩ ?_) ?_
  · rintro pre ⟨y, i⟩ post s d e ⟨h1, h2, h3, h4⟩
    have lt : pre.length < fair.length := by have := congrArg List.length e; simp at this; omega
    have ea : fair[pre.length]? = some y ∧ i = pre.length := by
      have := congrArg (·[pre.length]?) e
      simpa [lt, eq_comm] using this
    obtain ⟨ey, rfl⟩ := ea
    have hy : Has d y := T.has h2 (hw _ (List.mem_of_getElem? ey))
    have ha' : ∀ {d'}, Ext c d' → ∀ w ∈ all, Has d' w := fun x w m => T.has x (ha w m)
    have cost : (pre.length + 1) * (6 * M) ≤ fair.length * (6 * M) := Nat.mul_le_mul_right _ (by omega)
    have fin : ∀ {d' m}, St d' m → m ≤ n + pre.length * (6 * M) + 6 * M → St d' (n + (pre ++ [(y, pre.length)]).length * (6 * M)) :=
      fun u v => T.mono u (by simpa [Nat.add_mul, Nat.add_assoc] using v)
    rw [Nat.add_mul] at cost
    cases s with
    | some x =>
      have hx := h3 x rfl
      refine seq (T.xor h1 (by omega) hy hx) fun left d1 ⟨u1, v1, x1⟩ => ?_
      refine seq (terms_total T u1 (by omega) hl (by simp) (ha' (T.trans h2 v1)) (by simpa using T.has v1 hx)) fun o d2 ⟨u2, v2, x2, _⟩ => ?_
      have hx2 := T.has v2 (T.has v1 hx)
      refine spec_bind (T.keep u2 (by simp; omega) (by simp) ?_ (by simpa using hx2)) ?_
      · simp only [List.mem_singleton, forall_eq]
        exact ⟨T.has v2 x1, by cases o; exacts [hx2, x2 _ rfl]⟩
      · rintro ⟨w, d3⟩ ⟨u3, v3, x3⟩
        exact .ret ⟨fin u3 (by simp; omega), T.trans h2 (T.trans v1 (T.trans v2 v3)), by simpa using x3, by simp⟩
    | none =>
      refine seq (terms_total T h1 (by omega) hl (by simp) (ha' h2) (by simp)) fun o d2 ⟨u2, v2, x2, z2⟩ => ?_
      cases o with
      | some t =>
        refine spec_bind (T.keep u2 (by simp; omega) (by simp) ?_ (by simp)) ?_
        · simp only [List.mem_singleton, forall_eq]; exact ⟨T.has v2 hy, x2 _ rfl⟩
        · rintro ⟨w, d3⟩ ⟨u3, v3, x3⟩
          exact .ret ⟨fin u3 (by simp; omega), T.trans h2 (T.trans v2 v3), by simpa using x3, by simp⟩
      | none =>
        refine .ret ⟨fin u2 (by omega), T.trans h2 v2, fun w m => ?_, fun q => ?_⟩
        · split at m
          · cases m; exact T.has v2 hy
          · cases m
        · obtain rfl : k = pre.length := by
            have : ¬ k < pre.length := fun r => h4 r rfl
            simp at q; omega
          rw [if_pos (k2.resolve_left (z2 rfl))]; simp
  · rintro o d ⟨h1, h2, h3, h4⟩
    simp only [List.length_zipIdx] at h1 h4
    obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 (h4 k1)
    exact .ret ⟨h1, h2, h3 x rfl⟩

theorem choice_total {cells : List Cell} {all further : List B} {keep : B} {m t : ℕ} (U : Usable cells m t) (h : St c n) (hn : n + 12 * M < 2 ^ 31)
    (hl : all.length = 2 ^ m) (hf : further.length ≤ 1) (ha : ∀ w ∈ all, Has c w) (hw : ∀ w ∈ further, Has c w) (hk : Has c keep) :
    Draw.choice S cells all keep further c ⦃ out c' => St c' (n + 12 * M) ∧ Ext c c' ∧ out.length = m ∧
      ∀ x ∈ out, Has c' x.1 ∧ Has c' x.2.1 ∧ ∀ w ∈ x.2.2, Has c' w ⦄ := by
  obtain ⟨h6, hc, -, hi⟩ := U
  have top := pow_le64 h6
  have cost : m * (2 * M) ≤ 12 * M := by nlinarith
  unfold Draw.choice
  rw [hc, Nat.log_pow (by norm_num)]
  refine spec_mono (T.toCounted.mapM (List.range m) _ (fun _ (x : B × B × Option B) d => Has d x.1 ∧ Has d x.2.1 ∧ ∀ w ∈ x.2.2, Has d w) (2 * M) h
    (by simp; omega) (fun _ _ _ _ e a => ⟨T.has e a.1, T.has e a.2.1, fun w m => T.has e (a.2.2 w m)⟩) ?_) ?_
  · intro i m' d k e u hk'
    have lt := List.mem_range.1 m'
    obtain ⟨j, hj, ne⟩ := hi i lt
    refine seq (terms_total T u (by omega) (by omega) (by simp) (fun w a => T.has e (ha w a)) (by simp)) fun o d1 ⟨u1, v1, x1, z1⟩ => ?_
    obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 fun q => z1 q (hl ▸ names_flip h6 (by simpa using hc) lt hj ne)
    refine item_then (l := [x]) (i := 0) (by simp) ?_
    have e1 := T.trans e v1
    refine seq (terms_total T u1 (by omega) (by omega) hf (fun w a => T.has e1 (ha w a)) fun w a => T.has e1 (hw w a)) fun o d2 ⟨u2, v2, x2, _⟩ => ?_
    exact .ret ⟨T.mono u2 (by omega), T.trans v1 v2, T.has (T.trans e1 v2) hk, T.has v2 (x1 _ rfl), x2⟩
  · rintro ⟨out, d⟩ ⟨h1, h2, h3⟩
    refine ⟨T.mono h1 (by simp; omega), h2, by simpa using h3.length_eq.symm, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (List.forall₂_iff_get.1 h3).2 i (h3.length_eq ▸ hi) hi

theorem draw_total {cells : List Cell} {bits further : List B} {m t : ℕ} (U : Usable cells m t) (h : St c n) (h0 : 0 < m)
    (hn : n + (4 * 2 ^ m + 6 * t + 12) * M < 2 ^ 31) (hl : bits.length = m + t) (hf : further.length ≤ 1) (hb : ∀ w ∈ bits, Has c w)
    (hw : ∀ w ∈ further, Has c w) : Draw.draw S cells m bits further c ⦃ out c' => St c' (n + (4 * 2 ^ m + 6 * t + 12) * M) ∧ Ext c c' ∧
      out.length = m ∧ ∀ x ∈ out, Has c' x.1 ∧ Has c' x.2.1 ∧ ∀ w ∈ x.2.2, Has c' w ⦄ := by
  have l1 : (bits.take m).length = m := by simp; omega
  have l2 : (bits.drop m).length = t := by simp; omega
  have e : (4 * 2 ^ m + 6 * t + 12) * M = 2 ^ m * (4 * M) + t * (6 * M) + 12 * M := by ring
  have top := pow_le64 U.1
  rw [e] at hn ⊢
  unfold Draw.draw
  refine seq (products_total T h (List.ne_nil_of_length_pos (by omega)) (by rw [l1]; exact U.1) (by rw [l1]; omega) fun w a => hb w (List.mem_of_mem_take a))
    fun all d ⟨u1, v1, x1, y1⟩ => ?_
  rw [l1] at u1 x1
  obtain ⟨k, hk, j, hj, b⟩ := U.2.2.1
  refine seq (below_total T u1 (by rw [l2]; omega) (by omega) y1 (fun w a => T.has v1 (hb w (List.mem_of_mem_drop a)))
    ⟨k, l2 ▸ hk, x1 ▸ names_or_one U.1 (by simpa using U.2.1) hj b⟩) fun keep d2 ⟨u2, v2, x2⟩ => ?_
  rw [l2] at u2
  refine spec_mono (choice_total T U u2 (by omega) x1 hf (fun w a => T.has v2 (y1 w a)) (fun w a => T.has (T.trans v1 v2) (hw w a)) x2) ?_
  rintro ⟨out, d3⟩ ⟨u3, v3, x3⟩
  exact ⟨T.mono u3 (by omega), T.trans (T.trans v1 v2) v3, x3⟩

omit T in
theorem nonce_usable : Usable nonceCells 5 60 := by decide +kernel

end Refine.Serac.Proof.Joined
