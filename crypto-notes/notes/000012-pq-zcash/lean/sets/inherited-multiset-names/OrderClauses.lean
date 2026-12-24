import Mathlib
/-! The order clause (Lemma 6). -/
open Polynomial Finset
namespace InheritedNames.SortedOrderClause

section poly
variable {R : Type*} [CommRing R]
/-- the order clause of one position, a polynomial in eta = X; m_1..m_16 are the cells. -/
noncomputable def ordPoly (m D : ℕ → R) (g : R) : R[X] :=
  ∑ l ∈ range 16, (C (if l = 0 then 1 - ∑ i ∈ Ioc 0 16, m i else m l)
      + X ^ (l+1) * C (∑ i ∈ Ioc l 16, m i)) * C (D l)
  - ∑ i ∈ Ioc 0 16, C (m i) * (-X ^ 1 + (if i = 1 then 1 else X ^ 2) * C 131072 + C (if i < 16 then 1 else 0))
  - C g
/-- state s: zero selector (s=0) or one-hot at s (what the monomial test leaves). -/
def hot (s : ℕ) : ℕ → R := fun i => if i = s then 1 else 0

def Cond (s : ℕ) (D : ℕ → R) (g : R) : Prop :=
  (s = 0 → D 0 = g) ∧ (1 ≤ s → D 0 = -1) ∧ (s = 1 → D 1 - 131072 - 1 = g) ∧
  (2 ≤ s → D 1 = 131072) ∧ (∀ l, 2 ≤ l → l < s → D l = 0) ∧
  (2 ≤ s → s < 16 → D s - 1 = g) ∧ (s = 16 → g = 0)

lemma c0 (s : ℕ) (hs : s ≤ 16) (D : ℕ → R) (g : R) : (ordPoly (hot s) D g).coeff 0 =
    (if s < 16 then D s else 0) - (if s = 1 then 131072 else 0) - (if 1 ≤ s ∧ s < 16 then 1 else 0) - g := by
  have h : ∀ l, (if l = 0 then 1 - ∑ i ∈ Ioc 0 16, hot (R:=R) s i else hot s l) = hot s l := by
    intro l
    by_cases h0 : l = 0
    · rcases Nat.eq_zero_or_pos s with rfl | hp
      · simp [hot, h0]
      · simp [hot, h0, hp, hs, hp.ne]
    · simp [h0]
  simp only [ordPoly, h, coeff_sub, finsetSum_coeff, coeff_mul_C, coeff_C_mul, coeff_add, coeff_C_zero,
    coeff_neg, coeff_X_pow, apply_ite (fun p : R[X] => p.coeff 0), coeff_one_zero]
  simp [hot, hs]
  split_ifs <;> first | omega | ring
lemma c1 (s : ℕ) (hs : s ≤ 16) (D : ℕ → R) (g : R) (k : ℕ) : (ordPoly (hot s) D g).coeff (k+1) =
    (if k < s then D k else 0) + (if 1 ≤ s ∧ k = 0 then 1 else 0) - (if 2 ≤ s ∧ k = 1 then 131072 else 0) := by
  simp only [ordPoly, coeff_sub, finsetSum_coeff, coeff_mul_C, coeff_C_mul, coeff_add, coeff_C_succ,
    coeff_neg, coeff_X_pow, apply_ite (fun p : R[X] => p.coeff (k+1)), coeff_one]
  have : (∑ x ∈ range 16, if x < s then if k = x then D x else 0 else 0) = if k < s then D k else 0 := by
    rw [sum_eq_single k (fun b _ hb => by simp [hb.symm]) (fun hb => by simp at hb; rw [if_neg (by omega)])]
    simp
  simp [hot, hs]
  rw [this]
  split_ifs <;> first | omega | ring

theorem ord_iff (s : ℕ) (hs : s ≤ 16) (D : ℕ → R) (g : R) :
    ordPoly (hot s) D g = 0 ↔ Cond s D g := by
  constructor
  · intro h
    have h0 := c0 s hs D g
    have h1 := c1 s hs D g
    simp only [h, coeff_zero] at h0 h1
    refine ⟨?_, fun a => ?_, ?_, fun a => ?_, fun l a b => ?_, fun a b => ?_, ?_⟩
    · rintro rfl; simp at h0; linear_combination -h0
    · have := h1 0; rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)] at this
      linear_combination -this
    · rintro rfl; simp at h0; linear_combination -h0
    · have := h1 1; rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)] at this
      linear_combination -this
    · have := h1 l; rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)] at this
      linear_combination -this
    · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)] at h0
      linear_combination -h0
    · rintro rfl; simpa using h0
  · rintro ⟨a, b, c, d, e, f, h⟩
    ext k
    rw [coeff_zero]
    cases k with
    | zero =>
      rw [c0 s hs]
      split_ifs with p q r
      all_goals first | omega | skip
      · subst q; linear_combination c rfl
      · linear_combination f (by omega) p
      · obtain rfl : s = 0 := by omega
        linear_combination a rfl
      · linear_combination - h (by omega)
    | succ k =>
      rw [c1 s hs]
      split_ifs with p q r t
      all_goals first | omega | skip
      · rw [q.2]; linear_combination b q.1
      · rw [t.2]; linear_combination d t.1
      · linear_combination e k (by omega) p
      · ring
end poly

/-- a position that is an element (f=1, 16 windows of 16 bits) or 0. -/
structure Slot where
  f : ℤ
  w : ℕ → ℤ
  ok : (f = 1 ∧ ∀ l, 0 ≤ w l ∧ w l < 65536) ∨ (f = 0 ∧ ∀ l, w l = 0)
def Dz (x y : Slot) (l : ℕ) : ℤ :=
  if l = 0 then y.w 0 - x.w 0 - 65536 * y.f + 65535 * x.f
  else if l = 1 then y.w 1 - x.w 1 + 131072 * x.f else y.w l - x.w l
/-- the value of the top k windows; val 16 is the 256-bit element. -/
def val (w : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => val w k * 65536 + w k
lemma val_eq {w w' : ℕ → ℤ} (k : ℕ) (h : ∀ l < k, w l = w' l) : val w k = val w' k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [val, val, ih fun l hl => h l (by omega), h k (by omega)]
lemma val_lt {w w' : ℕ → ℤ} (hw : ∀ l, 0 ≤ w l ∧ w l < 65536) (hw' : ∀ l, 0 ≤ w' l ∧ w' l < 65536)
    (s : ℕ) (h : ∀ l < s, w l = w' l) (hs : w s < w' s) (k : ℕ) (hk : s < k) : val w k < val w' k := by
  induction k, hk using Nat.le_induction with
  | base => rw [val, val, val_eq s h]; omega
  | succ k _ ih => rw [val, val]; have := hw k; have := hw' k; omega

lemma cast_eq {q : ℕ} (hq : 2^19 < q) {a b : ℤ} (h : (a : ZMod q) = b) (h1 : |a - b| < 2^19) : a = b := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub b a q).mp h.symm
  have h2 := Int.eq_zero_of_abs_lt_dvd this (by have : ((2^19:ℕ):ℤ) < q := by exact_mod_cast hq
                                                push_cast at this ⊢; omega)
  omega

lemma Dz_bd (x y : Slot) (l : ℕ) : -200000 < Dz x y l ∧ Dz x y l < 200000 := by
  unfold Dz
  rcases x.ok with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases y.ok with ⟨c, d⟩ | ⟨c, d⟩ <;>
  · have := b 0; have := b 1; have := b l; have := d 0; have := d 1; have := d l
    split_ifs <;> omega

lemma cond_lift {q : ℕ} (hq : 2^19 < q) (x y : Slot) (s : ℕ) (g : ℤ) (hg : 0 ≤ g ∧ g < 65536)
    (h : Cond s (fun l => (Dz x y l : ZMod q)) (g : ZMod q)) : Cond s (Dz x y) g := by
  obtain ⟨a, b, c, d, e, f, h⟩ := h
  have B := Dz_bd x y
  have := B 0; have := B 1; have := B s
  refine ⟨fun p => cast_eq hq (a p) ?_, fun p => cast_eq hq (by simpa using b p) ?_,
    fun p => cast_eq hq (by simpa using c p) ?_, fun p => cast_eq hq (by simpa using d p) ?_,
    fun l p r => cast_eq hq (by simpa using e l p r) (by have := B l; rw [abs_lt]; omega),
    fun p r => cast_eq hq (by simpa using f p r) ?_, fun p => cast_eq hq (by simpa using h p) ?_⟩ <;>
  · rw [abs_lt]; omega

/-- what the order clause must give for one pair of neighbours; st = strict. -/
def Good (st : Prop) (x y : Slot) : Prop :=
  (x.f = 0 → y.f = 0) ∧ (y.f = 1 → val x.w 16 ≤ val y.w 16 ∧ (st → val x.w 16 < val y.w 16))

/-- Order clause, soundness of one position over F_q, q > 2^19; also: equal real neighbours admit only state 16,
and state 16 only equal real neighbours. -/
theorem order_sound {q : ℕ} (hq : 2^19 < q) (x y : Slot) (s : ℕ) (hs : s ≤ 16) (g : ℤ)
    (hg : 0 ≤ g ∧ g < 65536)
    (h : ordPoly (hot s) (fun l => (Dz x y l : ZMod q)) (g : ZMod q) = 0) :
    Good (s ≠ 16) x y ∧ (s = 16 → x.f = 1 ∧ y.f = 1 ∧ val x.w 16 = val y.w 16) := by
  obtain ⟨a, b, c, d, e, f, -⟩ := cond_lift hq x y s g hg ((ord_iff s hs _ _).mp h)
  simp only [Dz, if_true, one_ne_zero, if_false] at a b c d
  rcases x.ok with ⟨xa, xb⟩ | ⟨xa, xb⟩ <;> rcases y.ok with ⟨ya, yb⟩ | ⟨ya, yb⟩
  · have heq : ∀ l < s, x.w l = y.w l := by
      intro l hl
      rcases l with _ | _ | l
      · omega
      · have := d (by omega); simp; omega
      · have := e (l+1+1) (by omega) hl; simp [Dz] at this; omega
    have hlt : s ≠ 16 → val x.w 16 < val y.w 16 := by
      intro h16
      refine val_lt xb yb s heq ?_ 16 (by omega)
      rcases s with _ | _ | s
      · omega
      · have := c rfl; simp; omega
      · have := f (by omega) (by omega); simp [Dz] at this; omega
    have h16 : s = 16 → val x.w 16 = val y.w 16 := fun h => val_eq 16 (h ▸ heq)
    refine ⟨⟨by omega, fun _ => ⟨by omega, hlt⟩⟩, fun h => ⟨xa, ya, h16 h⟩⟩
  all_goals
    have := xb 0; have := xb 1; have := yb 0; have := yb 1
    exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- Order clause, completeness: every good pair has a witness (over Z, hence mod any q). -/
theorem order_complete (st : Prop) (x y : Slot) (h : Good st x y) :
    ∃ s ≤ 16, ∃ g : ℤ, (0 ≤ g ∧ g < 65536) ∧ (st → s ≠ 16) ∧ (y.f = 0 → s = 0) ∧
      ordPoly (hot s) (Dz x y) g = 0 := by
  obtain ⟨h1, h2⟩ := h
  rcases y.ok with ⟨ya, yb⟩ | ⟨ya, yb⟩
  · rcases x.ok with ⟨xa, xb⟩ | ⟨xa, xb⟩
    swap; · omega
    obtain ⟨h2, h3⟩ := h2 ya
    have hD : ∀ l, Dz x y l = y.w l - x.w l + if l = 0 then -1 else if l = 1 then 131072 else 0 := by
      intro l; unfold Dz; split_ifs <;> subst_vars <;> omega
    by_cases hex : ∃ l, l < 16 ∧ x.w l ≠ y.w l
    · classical
      have hs := Nat.find_spec hex
      have hm : ∀ l < Nat.find hex, x.w l = y.w l := fun l hl => by
        have := Nat.find_min hex hl; omega
      generalize Nat.find hex = s at hs hm
      have hlt : x.w s < y.w s := by
        by_contra hh
        have := val_lt yb xb s (fun l hl => (hm l hl).symm) (by omega) 16 hs.1
        omega
      have := xb s; have := yb s
      refine ⟨s, by omega, y.w s - x.w s - 1, by omega, by omega, by omega, (ord_iff s (by omega) _ _).mpr ?_⟩
      have := hm 0; have := hm 1
      refine ⟨?_, ?_, ?_, ?_, fun l a b => ?_, ?_, by omega⟩
      · rintro rfl; simp [hD]; omega
      · intro; simp [hD]; omega
      · rintro rfl; simp [hD]
      · intro; simp [hD]; omega
      · have := hm l b; rw [hD, if_neg (by omega), if_neg (by omega)]; omega
      · intro _ _; rw [hD, if_neg (by omega), if_neg (by omega)]; omega
    · push Not at hex
      have := val_eq 16 hex
      refine ⟨16, le_rfl, 0, by omega, fun s => by have := h3 s; omega, by omega, (ord_iff 16 le_rfl _ _).mpr ?_⟩
      have := hex 0; have := hex 1
      refine ⟨by omega, ?_, by omega, ?_, fun l a b => ?_, by omega, by omega⟩
      · intro; simp [hD]; omega
      · intro; simp [hD]; omega
      · have := hex l b; rw [hD, if_neg (by omega), if_neg (by omega)]; omega
  · refine ⟨0, by omega, Dz x y 0, ?_, by omega, by omega, (ord_iff 0 (by omega) _ _).mpr
      ⟨fun _ => rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
    have := yb 0
    rcases x.ok with ⟨xa, xb⟩ | ⟨xa, xb⟩ <;> (have := xb 0; simp only [Dz, if_true]; omega)

/-- Order clause, whole list: real* pad*, non-decreasing, increasing if strict. -/
theorem order_list (st : Prop) (O : ℕ → Slot) (n : ℕ) (h : ∀ t < n, Good st (O t) (O (t+1)))
    (i j : ℕ) (hij : i < j) (hj : j ≤ n) : Good st (O i) (O j) := by
  induction j, hij using Nat.le_induction with
  | base => exact h i (by omega)
  | succ j _ ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨c, d⟩ := h j (by omega)
    refine ⟨fun p => c (a p), fun p => ?_⟩
    have : (O j).f = 1 := by rcases (O j).ok with h | h <;> omega
    exact ⟨(b this).1.trans (d p).1, fun s => ((b this).2 s).trans ((d p).2 s)⟩

#print axioms ord_iff
#print axioms order_sound
#print axioms order_complete
#print axioms order_list
/-- Completeness in the ring of the verifier. -/
theorem order_complete_mod (q : ℕ) (st : Prop) (x y : Slot) (h : Good st x y) :
    ∃ s ≤ 16, ∃ g : ℤ, (0 ≤ g ∧ g < 65536) ∧ (st → s ≠ 16) ∧ (y.f = 0 → s = 0) ∧
      ordPoly (hot s) (fun l => (Dz x y l : ZMod q)) (g : ZMod q) = 0 := by
  obtain ⟨s, hs, g, hg, h1, h2, hp⟩ := order_complete st x y h
  obtain ⟨a, b, c, d, e, f, k⟩ := (ord_iff s hs _ _).mp hp
  refine ⟨s, hs, g, hg, h1, h2, (ord_iff s hs _ _).mpr
    ⟨fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun l p r => ?_, fun p r => ?_, fun p => ?_⟩⟩
  · have := congrArg (Int.cast : ℤ → ZMod q) (a p); push_cast at this; exact this
  · have := congrArg (Int.cast : ℤ → ZMod q) (b p); push_cast at this; exact this
  · have := congrArg (Int.cast : ℤ → ZMod q) (c p); push_cast at this; exact this
  · have := congrArg (Int.cast : ℤ → ZMod q) (d p); push_cast at this; exact this
  · have := congrArg (Int.cast : ℤ → ZMod q) (e l p r); push_cast at this; exact this
  · have := congrArg (Int.cast : ℤ → ZMod q) (f p r); push_cast at this; exact this
  · have := congrArg (Int.cast : ℤ → ZMod q) (k p); push_cast at this; exact this

end InheritedNames.SortedOrderClause
#print axioms InheritedNames.SortedOrderClause.order_complete_mod
