import Refine.Digest.Proof.Code
import Refine.Mldsa.Proof.Scalar
import Digest.Proof.PackDigits

/-! # Digits, on words -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset aggregate_digest _root_.Digest Rust

section Cells
variable {α : Type} [Inhabited α] {m : Usize}

/-- Entry u of row i. -/
def cell (x : Array (Array α 256#usize) m) (i u : ℕ) : α := x.val[i]!.val[u]!

theorem cell_eq (x : Array (Array α 256#usize) m) (i u : ℕ) (hi : i < x.val.length)
    (hu : u < x.val[i].val.length) : x.val[i].val[u] = cell x i u := by
  rw [cell, getElem!_pos x.val i hi, getElem!_pos _ u hu]

theorem cell_set (x : Array (Array α 256#usize) m) (i u : Usize) (v : α) (hi : i.val < x.val.length)
    (hu : u.val < 256) (j w : ℕ) :
    cell (x.set i (x.val[i.val].set u v)) j w = if j = i.val ∧ w = u.val then v else cell x j w := by
  have hl : x.val[i.val].val.length = 256 := by simp
  unfold cell
  by_cases h : j = i.val
  · subst h
    rw [getElem!_pos x.val _ hi, getElem!_pos (x.set i _).val _ (by simpa using hi)]
    simp only [Array.set_val_eq, List.getElem_set_self, true_and]
    split_ifs with h'
    · rw [h', getElem!_pos _ _ (by simpa using hu), List.getElem_set_self]
    · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h')]
  · simp [h, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

end Cells

theorem digit_cell (x : RustDigits) (i : ℕ) (hi : i < 11) (u : Fin 256) :
    digit (digits x) i u = (cell x i u).val := by
  interval_cases i <;> rfl

theorem bound_eq : ∀ i < 11, digits.BOUND.val[i]!.val = bound (.ofNat _ (i / 6)) (.ofNat _ i) := by
  unfold digits.BOUND
  intro i hi
  interval_cases i <;> rfl

theorem inRange_iff (x : RustDigits) :
    InRange (digits x) ↔ ∀ i < 11, ∀ u < 256, (cell x i u).val ≤ digits.BOUND.val[i]!.val := by
  constructor
  · intro h i hi u hu
    have := (h (.ofNat _ (i / 6)) (.ofNat _ i) ⟨u, hu⟩).2
    change digit (digits x) i _ ≤ _ at this
    rw [digit_cell x i hi] at this
    rw [bound_eq i hi]; exact_mod_cast this
  · intro h c g u
    by_cases e : 6 * c.val + g.val < 11
    · have := h _ e u u.isLt
      simp only [digits, Matrix.of_apply, Poly.of_apply, if_pos e]
      refine ⟨by positivity, ?_⟩
      change ((cell x (6 * c.val + g.val) u).val : ℤ) ≤ _
      rw [bound_eq _ e, show Fin.ofNat 2 ((6 * c.val + g.val) / 6) = c by ext; simp; omega,
        show Fin.ofNat 6 (6 * c.val + g.val) = g by ext; simp] at this
      exact_mod_cast this
    · simp [digits, e]

@[step] theorem in_range_spec (x : RustDigits) :
    digits.in_range x ⦃ b => b = true ↔ InRange (digits x) ⦄ := by
  rw [inRange_iff]
  unfold digits.in_range digits.in_range_loop0
  refine spec_mono (all_loop _ (fun i => ∀ u < 256, (cell x i u).val ≤ digits.BOUND.val[i]!.val) _ _ _
    (by simp) ?_ ?_) (by simp)
  · intro i it it' good _ hi e
    simp only [digits.in_range_loop0.body, e, bind_tc_ok, digits.in_range_loop0_loop0]
    refine spec_bind (all_loop _ (fun u => (cell x i u).val ≤ digits.BOUND.val[i.val]!.val) _ _ _
      (by simp) ?_ ?_) (by simp)
    · intro u jt jt' good _ hu e
      simp only [digits.in_range_loop0_loop0.body, e, bind_tc_ok]
      step*
      all_goals
        subst a_post
        rw [cell_eq] at i1_post
        rw [getElem!_pos _ _ (by scalar_tac), ← i2_post, ← i1_post]
        exact ⟨_, rfl, by simp; scalar_tac⟩
    · intro jt jt' good e
      simp [digits.in_range_loop0_loop0.body, e]
  · intro it it' good e
    simp [digits.in_range_loop0.body, e]

private theorem sub_val (a b : U32) (ha : a.val < 8380417) (hb : b.val < 8380417) :
    mldsa.ring.sub a b ⦃ r => r.val = (a.val + 8380417 - b.val) % 8380417 ⦄ := by
  refine spec_mono (Mldsa.sub_spec a b ha hb) fun r ⟨h, e⟩ => ?_
  rw [← Int.cast_natCast, ← Int.cast_natCast a.val, ← Int.cast_natCast b.val, ← Int.cast_sub,
    ZMod.intCast_eq_intCast_iff'] at e
  simp only [Common.q] at h e; omega

private theorem add_val (a b : U32) (ha : a.val < 8380417) (hb : b.val < 8380417) :
    mldsa.ring.add a b ⦃ r => r.val = (a.val + b.val) % 8380417 ⦄ := by
  refine spec_mono (Mldsa.add_spec a b ha hb) fun r ⟨h, e⟩ => ?_
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff'] at e
  simp only [Common.q] at h e; omega

attribute [local step] sub_val add_val

@[step] theorem last_digit_spec (h : Array (Array Bool 256#usize) 6#usize) (c : Array U32 256#usize)
    (u : Usize) (hu : u.val < 256) :
    digits.last_digit h c u ⦃ r => r.val = ∑ k ∈ range 6, (cell h k u).toNat * 2 ^ k +
      (if c.val[u.val]!.val = 1 then 64 else 0) + if c.val[u.val]!.val = 8380416 then 128 else 0 ⦄ := by
  unfold digits.last_digit digits.last_digit_loop
  refine spec_bind (index_loop _ (fun k x => x.val = ∑ j ∈ range k, (cell h j u).toNat * 2 ^ j ∧ x.val < 2 ^ k)
    (fun x => x.val = ∑ j ∈ range 6, (cell h j u).toNat * 2 ^ j ∧ x.val < 64) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro k it it' x hk e ⟨h1, h2⟩
    simp only [digits.last_digit_loop.body, e, bind_tc_ok]
    have : 2 ^ k.val ≤ 32 := Nat.pow_le_pow_right (by decide) (show k.val ≤ 5 by scalar_tac)
    step*
    all_goals
      subst a_post
      rw [cell_eq] at b_post
      refine ⟨_, rfl, ?_⟩
      rw [sum_range_succ, ← b_post, pow_succ]
    · rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt (by scalar_tac)] at i_post
      simp only [‹b = true›, Bool.toNat_true]; omega
    · simp only [Bool.eq_false_iff.2 ‹¬ b = true›, Bool.toNat_false]; omega
  · intro it it' x e hx
    simpa [digits.last_digit_loop.body, e] using hx
  · intro x ⟨h1, h2⟩
    unfold mldsa.ring.Q
    rw [getElem!_pos _ _ (by scalar_tac), ← h1]
    step as ⟨i, hi⟩
    rw [← hi]
    split <;> step*

@[step] theorem hint_of_spec (x : RustDigits) :
    digits.hint_of x ⦃ h => ∀ k < 6, ∀ u < 256, cell h k u = (cell x 10 u).val.testBit k ⦄ := by
  unfold digits.hint_of digits.hint_of_loop0
  refine index_loop _ (fun n h => ∀ k < n, ∀ u < 256, cell h k u = (cell x 10 u).val.testBit k) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro k it it' h hk e ih
    simp only [digits.hint_of_loop0.body, e, bind_tc_ok, digits.hint_of_loop0_loop0]
    refine spec_bind (index_loop _ (fun n h => ∀ j, ∀ u < 256, j < k.val ∨ j = k.val ∧ u < n →
      cell h j u = (cell x 10 u).val.testBit j) (fun h => ∀ j < k.val + 1, ∀ u < 256,
      cell h j u = (cell x 10 u).val.testBit j) _ _ _ (by simp) (fun j u hu hj => ih j (by simpa using hj) u hu) ?_ ?_)
      (by simp)
    · intro u jt jt' h hu e ih
      simp only [digits.hint_of_loop0_loop0.body, e, bind_tc_ok]
      step*
      subst a_post a1_post a2_post index_mut_back_post
      rw [cell_eq] at i_post
      refine ⟨_, rfl, fun j w hw hj => ?_⟩
      rw [cell_set _ _ _ _ _ (by scalar_tac)]
      split_ifs with c
      · rw [c.1, c.2, ← i_post, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← i1_post, ← i2_post]
        congr 1; ext; scalar_tac
      · exact ih j w hw (by omega)
    · intro jt jt' h e ih
      simp only [digits.hint_of_loop0_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, fun j hj u hu => ih j u hu (by scalar_tac)⟩
  · intro it it' h e ih
    simpa [digits.hint_of_loop0.body, e] using ih

@[step] theorem challenge_of_spec (x : RustDigits) :
    digits.challenge_of x ⦃ c => ∀ u < 256, c.val[u]!.val =
      ((cell x 10 u).val / 64 % 2 + 8380417 - (cell x 10 u).val / 128 % 2) % 8380417 ⦄ := by
  unfold digits.challenge_of digits.challenge_of_loop
  refine spec_mono (fill_loop _ (fun u v => v.val =
    ((cell x 10 u).val / 64 % 2 + 8380417 - (cell x 10 u).val / 128 % 2) % 8380417) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr u hu => hr.1 u (Nat.zero_le _) hu
  · intro u it it' c _ hu e _ _
    simp only [digits.challenge_of_loop.body, e, bind_tc_ok]
    step*
    subst a_post a1_post a2_post
    rw [cell_eq] at i_post i4_post
    exact ⟨_, by scalar_tac, rfl⟩
  · intro it it' c e
    simp [digits.challenge_of_loop.body, e]

@[step] theorem response_of_spec (x : RustDigits) (hx : InRange (digits x)) :
    digits.response_of x ⦃ z => ∀ m < 5, ∀ u < 256, (cell z m u).val =
      ((cell x m u).val + 1024 * (cell x (5 + m) u).val + 8380417 - 524091) % 8380417 ⦄ := by
  have top : ∀ i < 11, ∀ u < 256, (cell x i u).val ≤ 1654 := fun i hi u hu =>
    ((inRange_iff x).1 hx i hi u hu).trans (by unfold digits.BOUND; interval_cases i <;> simp)
  unfold digits.response_of digits.response_of_loop0
  refine index_loop _ (fun n z => ∀ m < n, ∀ u < 256, (cell z m u).val =
      ((cell x m u).val + 1024 * (cell x (5 + m) u).val + 8380417 - 524091) % 8380417) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro m it it' z hm e ih
    simp only [digits.response_of_loop0.body, e, bind_tc_ok, digits.response_of_loop0_loop0]
    refine spec_bind (index_loop _ (fun n z => ∀ j, ∀ u < 256, j < m.val ∨ j = m.val ∧ u < n → (cell z j u).val =
      ((cell x j u).val + 1024 * (cell x (5 + j) u).val + 8380417 - 524091) % 8380417)
      (fun z => ∀ j < m.val + 1, ∀ u < 256, (cell z j u).val =
      ((cell x j u).val + 1024 * (cell x (5 + j) u).val + 8380417 - 524091) % 8380417) _ _ _ (by simp)
      (fun j u hu hj => ih j (by simpa using hj) u hu) ?_ ?_) (by simp)
    · intro u jt jt' z hu e ih
      have h1 := top m (by scalar_tac) u (by scalar_tac)
      have h2 := top (5 + m) (by scalar_tac) u (by scalar_tac)
      simp only [digits.response_of_loop0_loop0.body, e, bind_tc_ok, digits.Z_MAX]
      step as ⟨a, ha⟩
      step as ⟨i, hi⟩
      subst ha
      rw [cell_eq] at hi
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨a1, ha1⟩
      step as ⟨i3, hi3⟩
      subst ha1
      rw [cell_eq, hi2] at hi3
      step*
      subst a2_post a3_post index_mut_back_post
      refine ⟨_, rfl, fun j w hw hj => ?_⟩
      rw [cell_set _ _ _ _ _ (by scalar_tac)]
      split_ifs with c
      · rw [c.1, c.2]; scalar_tac
      · exact ih j w hw (by omega)
    · intro jt jt' z e ih
      simp only [digits.response_of_loop0_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, fun j hj u hu => ih j u hu (by scalar_tac)⟩
  · intro it it' z e ih
    simpa [digits.response_of_loop0.body, e] using ih

/-- The code of z + 524,091, for a residue z. -/
def shiftedWord (z : Array (Array U32 256#usize) 5#usize) (m u : ℕ) : ℕ :=
  code (((cell z m u).val + 524091) % 8380417)

/-- What digits_of writes at coefficient u. -/
def Column (z : Array (Array U32 256#usize) 5#usize) (x : RustDigits) (n u : ℕ) : Prop := ∀ m < n,
  (cell x m u).val = shiftedWord z m u % 1024 + 631 * (shiftedWord z m u / 524288) ∧
  (cell x (5 + m) u).val = shiftedWord z m u / 1024 % 512 + 511 * (shiftedWord z m u / 524288)

theorem column_spec (z : Array (Array U32 256#usize) 5#usize) (x : RustDigits) (u : Usize) (hu : u.val < 256)
    (hz : ∀ m < 5, (cell z m u).val < 8380417 ∧ ((cell z m u).val + 524091) % 8380417 ≤ 1048182) :
    digits.digits_of_loop0_loop0 ⟨0#usize, 5#usize⟩ z x u ⦃ y => Column z y 5 u ∧
      ∀ i w, w ≠ u.val → cell y i w = cell x i w ⦄ := by
  unfold digits.digits_of_loop0_loop0
  refine index_loop _ (fun n y => Column z y n u ∧ ∀ i w, w ≠ u.val → cell y i w = cell x i w) _ _ _ _
    (by simp) (by simp [Column]) ?_ ?_
  · intro m it it' y hm e ⟨ih, keep⟩
    have := hz m (by scalar_tac)
    simp only [digits.digits_of_loop0_loop0.body, e, bind_tc_ok, digits.Z_MAX]
    step as ⟨a, ha⟩
    step as ⟨i, hi⟩
    subst ha
    rw [cell_eq] at hi
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨c, hc⟩
    have e1 : i2.val = ((cell z m u).val + 524091) % 8380417 := by scalar_tac
    have e2 : c.val = shiftedWord z m u := by rw [hc, shiftedWord, e1]
    have lt : c.val < 2 ^ 20 := by rw [hc, code]; split_ifs <;> omega
    step*
    subst a1_post a2_post index_mut_back_post a3_post a4_post index_mut_back1_post
    have v7 : i7.val = c.val % 1024 + 631 * (c.val / 524288) := by scalar_tac
    have v14 : i14.val = c.val / 1024 % 512 + 511 * (c.val / 524288) := by scalar_tac
    have hm' : m.val < 5 := by scalar_tac
    refine ⟨_, rfl, fun j hj => ?_, fun j w hw => ?_⟩
    · rw [cell_set _ _ _ _ _ hu, cell_set _ _ _ _ _ hu, cell_set _ _ _ _ _ hu, cell_set _ _ _ _ _ hu]
      simp only [i13_post, and_true]
      by_cases c : j = m.val
      · rw [if_neg (by omega), if_pos c, if_pos (by omega), c, v7, v14, e2]; exact ⟨rfl, rfl⟩
      · rw [if_neg (by omega), if_neg c, if_neg (by omega), if_neg (by omega)]; exact ih j (by omega)
    · rw [cell_set _ _ _ _ _ hu, cell_set _ _ _ _ _ hu, if_neg (hw ·.2), if_neg (hw ·.2), keep j w hw]
  · intro it it' y e ih
    simpa [digits.digits_of_loop0_loop0.body, e] using ih

@[step] theorem digits_of_spec (z : Array (Array U32 256#usize) 5#usize) (h : Array (Array Bool 256#usize) 6#usize)
    (c : Array U32 256#usize)
    (hz : ∀ m < 5, ∀ u < 256, (cell z m u).val < 8380417 ∧ ((cell z m u).val + 524091) % 8380417 ≤ 1048182) :
    digits.digits_of z h c ⦃ x => ∀ u < 256, Column z x 5 u ∧ (cell x 10 u).val =
      ∑ k ∈ range 6, (cell h k u).toNat * 2 ^ k +
      (if c.val[u]!.val = 1 then 64 else 0) + if c.val[u]!.val = 8380416 then 128 else 0 ⦄ := by
  unfold digits.digits_of digits.digits_of_loop0
  refine index_loop _ (fun n x => ∀ u < n, Column z x 5 u ∧ (cell x 10 u).val =
      ∑ k ∈ range 6, (cell h k u).toNat * 2 ^ k +
      (if c.val[u]!.val = 1 then 64 else 0) + if c.val[u]!.val = 8380416 then 128 else 0) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro u it it' x hu e ih
    have hu : u.val < 256 := hu
    simp only [digits.digits_of_loop0.body, e, bind_tc_ok]
    refine spec_bind (column_spec z x u hu fun m hm => hz m hm u hu) fun y ⟨hy, keep⟩ => ?_
    step*
    subst a1_post index_mut_back_post
    have set := cell_set y 10#usize u i (by simp) hu
    rw [show y.val[(10#usize).val] = a from a_post.symm] at set
    refine ⟨_, rfl, fun w hw => ?_⟩
    by_cases c : w = u.val
    · subst c
      refine ⟨fun m hm => ?_, by rw [set, if_pos ⟨rfl, rfl⟩, i_post]⟩
      rw [set, set, if_neg (by scalar_tac), if_neg (by scalar_tac)]
      exact hy m hm
    · simp only [Column, set, c, and_false, if_false, keep _ w c]
      exact ih w (by omega)
  · intro it it' x e ih
    simp only [digits.digits_of_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, ih⟩

/-- Two digit matrices agree if their eleven digits do and their last places are zero. -/
theorem digits_ext {X Y : Digits} (h : ∀ i < 11, digit X i = digit Y i) (hX : X 1 5 = 0) (hY : Y 1 5 = 0) :
    X = Y := by
  ext c g : 2
  have e : ∀ Z : Digits, digit Z (6 * c.val + g.val) = Z c g := fun Z => by
    fin_cases c <;> fin_cases g <;> rfl
  by_cases l : 6 * c.val + g.val < 11
  · rw [← e X, ← e Y, h _ l]
  · obtain ⟨rfl, rfl⟩ : c = 1 ∧ g = 5 := ⟨by ext; omega, by ext; omega⟩
    rw [hX, hY]

open Fips204 in
/-- digits_of computes digitsOf, on words that hold z and c modulo q. -/
theorem digits_of_eq (z : Array (Array U32 256#usize) 5#usize) (h : Array (Array Bool 256#usize) 6#usize)
    (c : Array U32 256#usize) (Z : Vector R 5) (H : Vector R2 6) (C : R)
    (hz : ∀ (m : Fin 5) (u : Fin 256), ((cell z m u).val : ℤ) = Z[m][u] % 8380417 ∧ Z[m][u].natAbs < 524092)
    (hh : ∀ (k : Fin 6) (u : Fin 256), cell h k u = H[k][u])
    (hc : ∀ u : Fin 256, (c.val[u.val]!.val : ℤ) = C[u] % 8380417 ∧ C[u].natAbs ≤ 1) :
    digits.digits_of z h c ⦃ x => digits x = digitsOf Z H C ⦄ := by
  refine spec_mono (digits_of_spec z h c fun m hm u hu => ?_) fun x hx => ?_
  · have := hz ⟨m, hm⟩ ⟨u, hu⟩
    dsimp only at this; omega
  have shift : ∀ (m : Fin 5) (u : Fin 256), shiftedWord z m u = shifted Z m u := fun m u => by
    have := hz m u
    exact congrArg code (by omega)
  refine digits_ext (fun i hi => _root_.Digest.Poly.ext fun u => ?_) rfl rfl
  obtain ⟨col, last⟩ := hx u u.isLt
  rw [digit_cell x i hi]
  rcases lt_trichotomy i 10 with l | rfl | l
  · by_cases l' : i < 5
    · rw [(col i l').1, show i = ((⟨i, l'⟩ : Fin 5) : ℕ) from rfl, digit_low, shift]; rfl
    · obtain ⟨m, rfl⟩ : ∃ m : Fin 5, i = 5 + m := ⟨⟨i - 5, by omega⟩, by dsimp only; omega⟩
      rw [(col m m.isLt).2, digit_high, shift]; rfl
  · have := hc u
    have bits : ∑ k ∈ range 6, (cell h k u).toNat * 2 ^ k = hintBits H u :=
      sum_congr rfl fun k hk => by rw [dif_pos (mem_range.1 hk), hh ⟨k, mem_range.1 hk⟩]; rfl
    rw [last, digit_last, bits]
    push_cast
    split_ifs <;> omega
  · omega

end Refine.Digest
