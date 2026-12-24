import Moulin.Statement.Intervals
/-! # The nine intervals split the admitted cells

The admitted cells form one run of more than 60 cells on the ring. So each of the five small intervals is taken just when
its bit of the edge is set, each size divides its edge, and taken intervals cover disjoint places below the top. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Moulin.Intervals
open Classical
theorem val_sub_cast {n : ℕ} [NeZero n] (y : ZMod n) {d : ℕ} (hd : d < n) :
    (y - d).val = if d ≤ y.val then y.val - d else y.val + n - d := by
  have hv : (d : ZMod n).val = d := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd]
  split_ifs with h
  · rw [ZMod.val_sub (by rwa [hv]), hv]
  · have e : y - d = ((y.val + n - d : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
def hiC (j : ℕ) : ℕ := if j = 119 then 16476570255360 else 2 ^ 37 * j + 2 ^ 37 - 1
def sub' (x d : ℕ) : ℕ := if d ≤ x then x - d else x + 16476570255361 - d
/-- The window holds 62 cells and the middle of the range, and keeps off both ends. -/
def Wide (ρ : Row) : Prop := 2 ^ 38 ≤ ρ.lo ∧ ρ.lo ≤ 5000000000000 ∧ ρ.lo + 62 * 2 ^ 37 ≤ ρ.hi ∧ ρ.hi ≤ 12000000000000
def AdmN (ρ : Row) (x j : ℕ) : Prop :=
  ρ.lo ≤ sub' x (hiC j) ∧ sub' x (hiC j) ≤ sub' x (2 ^ 37 * j) ∧ sub' x (2 ^ 37 * j) < ρ.hi
variable {ρ : Row} [W : Fact (Wide ρ)]
lemma val_sub_nat (v : Fp) {d : ℕ} (hd : d < P) : (v - (d : Fp)).val = sub' v.val d := by
  rw [val_sub_cast v hd]; rfl
lemma hiC_eq {j : ℕ} (hj : j < 120) : min (2 ^ 37 * j + 2 ^ 37) P - 1 = hiC j := by
  unfold hiC
  split_ifs with h
  · subst h; norm_num
  · rw [min_eq_left (by change 2 ^ 37 * j + 2 ^ 37 ≤ 16476570255361; omega)]
lemma adm_iff (v : Fp) {j : ℕ} (hj : j < 120) : Admitted ρ v j ↔ AdmN ρ v.val j := by
  have hlo : 2 ^ 37 * j < P := by change 2 ^ 37 * j < 16476570255361; omega
  have hhi : hiC j < P := by unfold hiC; split_ifs <;> (change _ < 16476570255361; omega)
  unfold Admitted AdmN
  simp only [hiC_eq hj]
  rw [val_sub_nat v hhi, val_sub_nat v hlo]
set_option maxHeartbeats 1000000 in
theorem cell_ne (v : Fp) : ∃ j, 2 ^ 37 * j < P ∧ Admitted ρ v j := by
  obtain ⟨w1, w2, w3, w4⟩ := W.out
  have hx : v.val < 16476570255361 := ZMod.val_lt v
  have hj : sub' v.val 6000000000000 / 2 ^ 37 < 120 := by unfold sub'; split_ifs <;> omega
  refine ⟨_, by change _ < 16476570255361; unfold sub'; split_ifs <;> omega, (adm_iff v hj).2 ?_⟩
  generalize v.val = x at *
  unfold AdmN hiC
  generalize hy : sub' x 6000000000000 = y at *
  unfold sub' at *
  split_ifs at * <;> omega
theorem stepDown (x j U : ℕ) (hx : x < 16476570255361) (hj : j < 120) (hU : U + 2 ^ 37 ≤ ρ.hi)
    (h1 : ρ.lo ≤ sub' x (hiC j)) (h2 : sub' x (hiC j) ≤ sub' x (2 ^ 37 * j)) (h3 : sub' x (2 ^ 37 * j) < U) :
    ρ.lo ≤ sub' x (hiC (if j = 0 then 119 else j - 1)) ∧
      sub' x (hiC (if j = 0 then 119 else j - 1)) ≤ sub' x (2 ^ 37 * (if j = 0 then 119 else j - 1)) ∧
      sub' x (2 ^ 37 * (if j = 0 then 119 else j - 1)) < U + 2 ^ 37 := by
  obtain ⟨w1, w2, w3, w4⟩ := W.out
  by_cases hj0 : j = 0
  · subst hj0; simp only [if_true, hiC, sub'] at *; split_ifs at * <;> omega
  · have hj1 : j - 1 ≠ 119 := by omega
    simp only [hj0, if_false, hiC, hj1] at *
    by_cases h119 : j = 119
    · simp only [h119, if_true] at *; unfold sub' at *; split_ifs at * <;> omega
    · simp only [h119, if_false] at *; unfold sub' at *; split_ifs at * <;> omega
set_option maxHeartbeats 1000000 in
theorem topBound (x a : ℕ) (hx : x < 16476570255361) (ha : a < 120)
    (h1 : ρ.lo ≤ sub' x (hiC a)) (h2 : sub' x (hiC a) ≤ sub' x (2 ^ 37 * a))
    (h3 : sub' x (2 ^ 37 * a) < ρ.hi)
    (hn : ¬ (ρ.lo ≤ sub' x (hiC (if a = 119 then 0 else a + 1)) ∧
      sub' x (hiC (if a = 119 then 0 else a + 1)) ≤ sub' x (2 ^ 37 * (if a = 119 then 0 else a + 1)) ∧
      sub' x (2 ^ 37 * (if a = 119 then 0 else a + 1)) < ρ.hi)) :
    sub' x (2 ^ 37 * a) < ρ.lo + 2 * 2 ^ 37 := by
  obtain ⟨w1, w2, w3, w4⟩ := W.out
  by_cases h119 : a = 119
  · subst h119; simp only [if_true, hiC, sub'] at *; split_ifs at * <;> omega
  · by_cases h118 : a = 118
    · subst h118; simp only [hiC, sub'] at *; split_ifs at * <;> omega
    · have : a + 1 ≠ 119 := by omega
      simp only [h119, h118, this, if_false, hiC] at *; unfold sub' at *; split_ifs at * <;> omega
theorem run (x a : ℕ) (hx : x < 16476570255361) (ha : a < 120) (h1 : AdmN ρ x a) (h2 : ¬ AdmN ρ x ((a + 1) % 120)) :
    ∀ k ≤ 60, AdmN ρ x ((a + 120 - k) % 120) ∧ sub' x (2 ^ 37 * ((a + 120 - k) % 120)) < ρ.lo + (k + 2) * 2 ^ 37 := by
  obtain ⟨w1, w2, w3, w4⟩ := W.out
  have e1 : (a + 1) % 120 = if a = 119 then 0 else a + 1 := by split_ifs <;> omega
  rw [e1] at h2
  intro k hk
  induction k with
  | zero =>
    have e0 : (a + 120 - 0) % 120 = a := by omega
    rw [e0]
    exact ⟨h1, by have := topBound x a hx ha h1.1 h1.2.1 h1.2.2 h2; omega⟩
  | succ k ih =>
    obtain ⟨⟨i1, i2, _⟩, i3⟩ := ih (by omega)
    have e : (a + 120 - (k + 1)) % 120 = if (a + 120 - k) % 120 = 0 then 119 else (a + 120 - k) % 120 - 1 := by
      split_ifs <;> omega
    rw [e]
    have s := stepDown x ((a + 120 - k) % 120) (ρ.lo + (k + 2) * 2 ^ 37) hx (by omega) (by omega) i1 i2 i3
    exact ⟨⟨s.1, s.2.1, by omega⟩, by have := s.2.2; ring_nf at this ⊢; omega⟩
theorem own_not (x : ℕ) (hx : x < 16476570255361) : ¬ AdmN ρ x (x / 2 ^ 37) := by
  obtain ⟨w1, w2, w3, w4⟩ := W.out
  intro ⟨h1, h2, h3⟩
  unfold sub' hiC at *
  split_ifs at * <;> omega
theorem free_top (v : Fp) : ∃ a < 120, Free ρ v a ∧ ¬ Free ρ v ((a + 1) % 120) := by
  have hx : v.val < 16476570255361 := ZMod.val_lt v
  obtain ⟨j0, hj0, a0⟩ := cell_ne (ρ := ρ) v
  have hj0' : j0 < 120 := by change 2 ^ 37 * j0 < 16476570255361 at hj0; omega
  by_contra H
  push Not at H
  have all : ∀ m, Free ρ v ((j0 + m) % 120) := by
    intro m
    induction m with
    | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt hj0']; exact fun _ => a0
    | succ m ih =>
      have := H ((j0 + m) % 120) (Nat.mod_lt _ (by norm_num)) ih
      rwa [show ((j0 + m) % 120 + 1) % 120 = (j0 + (m + 1)) % 120 by omega] at this
  have c0 : v.val / 2 ^ 37 < 120 := by omega
  have := all ((v.val / 2 ^ 37 + 120 - j0) % 120)
  rw [show (j0 + (v.val / 2 ^ 37 + 120 - j0) % 120) % 120 = v.val / 2 ^ 37 by omega] at this
  exact own_not v.val hx ((adm_iff v c0).1 (this c0))
theorem topCell_spec (v : Fp) : ∃ a, topCell ρ v = some a ∧ a < 120 ∧ Free ρ v a ∧ ¬ Free ρ v ((a + 1) % 120) := by
  cases h : topCell ρ v with
  | none =>
    obtain ⟨a, ha, h1, h2⟩ := free_top (ρ := ρ) v
    have := List.find?_eq_none.1 h a (List.mem_range.2 ha)
    simp [h1, h2] at this
  | some a =>
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [decide_eq_true_eq] at hp
    exact ⟨a, rfl, List.mem_range.1 hm, hp⟩
lemma top_pos (v : Fp) : 1 ≤ top ρ v ∧ top ρ v ≤ 128 := by
  obtain ⟨a, h, ha, -⟩ := topCell_spec (ρ := ρ) v
  unfold top; rw [h]; dsimp only; split_ifs <;> omega
theorem free_ring (v : Fp) : ∀ j < 128, (top ρ v + 127 - j) % 128 ≤ 60 → Free ρ v j := by
  intro j hj hd hj120
  obtain ⟨a, h, ha, h1, h2⟩ := topCell_spec (ρ := ρ) v
  have hx : v.val < 16476570255361 := ZMod.val_lt v
  have h1' : AdmN ρ v.val a := (adm_iff v ha).1 (h1 ha)
  have h2' : ¬ AdmN ρ v.val ((a + 1) % 120) := fun h' => h2 fun hl => (adm_iff v hl).2 h'
  have R := run v.val a hx ha h1' h2'
  have et : top ρ v = if a < 119 then a + 1 else 128 := by unfold top; rw [h]
  rw [adm_iff v hj120]
  by_cases hja : j ≤ a
  · have k := R (a - j) (by rw [et] at hd; split_ifs at hd <;> omega)
    rw [show (a + 120 - (a - j)) % 120 = j by omega] at k
    exact k.1
  · have k := R (a + 120 - j) (by rw [et] at hd; split_ifs at hd <;> omega)
    rw [show (a + 120 - (a + 120 - j)) % 120 = j by omega] at k
    exact k.1
def spent (ρ : Row) (v : Fp) : ℕ → ℕ
  | 0 => 0
  | d + 1 => spent ρ v d + if Fits ρ v d (edge ρ v d) then size d else 0
def cum (d : ℕ) : ℕ := [0, 1, 3, 7, 15, 31, 63, 95, 111, 119].getD d 0
lemma size_0 : size 0 = 1 := rfl
lemma size_1 : size 1 = 2 := rfl
lemma size_2 : size 2 = 4 := rfl
lemma size_3 : size 3 = 8 := rfl
lemma size_4 : size 4 = 16 := rfl
lemma size_5 : size 5 = 32 := rfl
lemma size_6 : size 6 = 32 := rfl
lemma size_7 : size 7 = 16 := rfl
lemma size_8 : size 8 = 8 := rfl
lemma cum_0 : cum 0 = 0 := rfl
lemma cum_1 : cum 1 = 1 := rfl
lemma cum_2 : cum 2 = 3 := rfl
lemma cum_3 : cum 3 = 7 := rfl
lemma cum_4 : cum 4 = 15 := rfl
lemma cum_5 : cum 5 = 31 := rfl
lemma cum_6 : cum 6 = 63 := rfl
lemma cum_7 : cum 7 = 95 := rfl
lemma cum_8 : cum 8 = 111 := rfl
lemma cum_9 : cum 9 = 119 := rfl
structure Inv (ρ : Row) (v : Fp) (d : ℕ) : Prop where
  pos : 1 ≤ edge ρ v d
  le : edge ρ v d ≤ 128
  dv : d ≤ 8 → size d ∣ edge ρ v d
  sp : spent ρ v d ≤ cum d
  rg : (edge ρ v d + spent ρ v d) % 128 = top ρ v % 128
theorem low_ok (v : Fp) (d e s : ℕ) (hd : d < 5) (p2 : e ≤ 128) (p4 : s ≤ cum d)
    (p5 : (e + s) % 128 = top ρ v % 128) (hm : e % (2 * size d) = size d) : Fits ρ v d e := by
  refine ⟨by rw [if_pos hd]; exact hm, fun j hj hj' => free_ring v j (by omega) ?_⟩
  have ht := top_pos (ρ := ρ) v
  interval_cases d <;> simp only [size_0, size_1, size_2, size_3, size_4, cum_0, cum_1, cum_2, cum_3, cum_4] at * <;> omega
lemma wrap (x : ℕ) (hx : x ≤ 128) : (if x = 0 then 128 else x) = (x + 127) % 128 + 1 := by
  split_ifs <;> omega
theorem step_nums (d e s t : ℕ) (hd : d ≤ 8) (p1 : 1 ≤ e) (p2 : e ≤ 128) (p3 : size d ∣ e) (p4 : s ≤ cum d)
    (p5 : (e + s) % 128 = t % 128) (F : Prop) [Decidable F] (hF : F → 4 < d ∨ e % (2 * size d) = size d)
    (hL : d < 5 → e % (2 * size d) = size d → F) :
    1 ≤ (if e - (if F then size d else 0) = 0 then 128 else e - (if F then size d else 0)) ∧
    (if e - (if F then size d else 0) = 0 then 128 else e - (if F then size d else 0)) ≤ 128 ∧
    (d + 1 ≤ 8 → size (d + 1) ∣ (if e - (if F then size d else 0) = 0 then 128 else e - (if F then size d else 0))) ∧
    s + (if F then size d else 0) ≤ cum (d + 1) ∧
    ((if e - (if F then size d else 0) = 0 then 128 else e - (if F then size d else 0)) + (s + (if F then size d else 0))) % 128
      = t % 128 := by
  by_cases hf : F
  · have hm := hF hf
    simp only [hf, if_true]
    rw [wrap _ (by omega)]
    interval_cases d <;> simp only [Nat.reduceAdd, size_0, size_1, size_2, size_3, size_4, size_5, size_6, size_7, size_8, cum_0, cum_1,
      cum_2, cum_3, cum_4, cum_5, cum_6, cum_7, cum_8, cum_9] at * <;> omega
  · have hn : d < 5 → e % (2 * size d) ≠ size d := fun h5 hm => hf (hL h5 hm)
    simp only [hf, if_false, Nat.sub_zero, Nat.add_zero]
    rw [wrap _ p2]
    interval_cases d <;> simp only [Nat.reduceAdd, size_0, size_1, size_2, size_3, size_4, size_5, size_6, size_7, size_8, cum_0, cum_1,
      cum_2, cum_3, cum_4, cum_5, cum_6, cum_7, cum_8, cum_9] at * <;> omega
theorem inv (v : Fp) : ∀ d ≤ 9, Inv ρ v d := by
  intro d hd
  induction d with
  | zero =>
    obtain ⟨h1, h2⟩ := top_pos (ρ := ρ) v
    exact ⟨h1, h2, fun _ => by simp [size_0], by simp [spent, cum_0], by simp [edge, spent]⟩
  | succ d ih =>
    obtain ⟨p1, p2, p3, p4, p5⟩ := ih (by omega)
    have S := step_nums d (edge ρ v d) (spent ρ v d) (top ρ v) (by omega) p1 p2 (p3 (by omega)) p4 p5
      (Fits ρ v d (edge ρ v d)) (fun h => (Nat.lt_or_ge 4 d).imp_right fun h4 => by
        have h1 := h.1; rwa [if_pos (by omega)] at h1) (fun h5 hm => low_ok v d (edge ρ v d) (spent ρ v d) h5 p2 p4 p5 hm)
    exact ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, S.2.2.2.2⟩
theorem opens_iff (v : Fp) (d : Fin 9) (j : ℕ) :
    Opens ρ v d j ↔ Fits ρ v d (edge ρ v d) ∧ edge ρ v d - size d ≤ j ∧ j < edge ρ v d := by
  obtain ⟨d, hd⟩ := d
  obtain ⟨p1, -, p3, -, -⟩ := inv (ρ := ρ) v d (by omega)
  have hdv := p3 (by omega)
  unfold Opens number
  generalize edge ρ v d = e at *
  by_cases hf : Fits ρ v d e
  · simp only [hf, if_true, true_and, Option.some.injEq]
    interval_cases d <;> simp only [size_0, size_1, size_2, size_3, size_4, size_5, size_6, size_7, size_8] at * <;> omega
  · simp [hf]
theorem spent_mono (v : Fp) {d d' : ℕ} (h : d ≤ d') : spent ρ v d ≤ spent ρ v d' := by
  induction d' with
  | zero => rw [Nat.le_zero.1 h]
  | succ d' ih =>
    rcases Nat.lt_or_ge d (d' + 1) with h' | h'
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · rw [show d = d' + 1 by omega]
theorem dist_of (v : Fp) (d : ℕ) (hd : d ≤ 8) (j : ℕ) (h1 : edge ρ v d - size d ≤ j) (h2 : j < edge ρ v d) :
    spent ρ v d ≤ (top ρ v + 127 - j) % 128 ∧ (top ρ v + 127 - j) % 128 < spent ρ v d + size d := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := inv (ρ := ρ) v d (by omega)
  have hdv := p3 hd
  have ht := top_pos (ρ := ρ) v
  interval_cases d <;> simp only [size_0, size_1, size_2, size_3, size_4, size_5, size_6, size_7, size_8, cum_0, cum_1, cum_2, cum_3,
    cum_4, cum_5, cum_6, cum_7, cum_8] at * <;> omega
theorem disjoint (v : Fp) (d d' : Fin 9) (j : ℕ) (h : Opens ρ v d j) (h' : Opens ρ v d' j) : d = d' := by
  rw [opens_iff] at h h'
  by_contra hne
  have key : ∀ a b : Fin 9, a.val < b.val → Fits ρ v a (edge ρ v a) ∧ edge ρ v a - size a ≤ j ∧ j < edge ρ v a →
      Fits ρ v b (edge ρ v b) ∧ edge ρ v b - size b ≤ j ∧ j < edge ρ v b → False := by
    intro a b hab ha hb
    have A := dist_of v a (by omega) j ha.2.1 ha.2.2
    have B := dist_of v b (by omega) j hb.2.1 hb.2.2
    have M := spent_mono (ρ := ρ) v (show a.val + 1 ≤ b.val by omega)
    have S1 : spent ρ v (a.val + 1) = spent ρ v a + size a := by simp [spent, ha.1]
    omega
  rcases Nat.lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hlt
  · exact key d d' hlt h h'
  · exact key d' d hlt h' h
theorem inside (v : Fp) (d : Fin 9) (j : ℕ) (hj : j < 120) (h : Opens ρ v d j) : Admitted ρ v j := by
  rw [opens_iff] at h
  exact h.1.2 j h.2.2 h.2.1 hj
theorem nonempty (v : Fp) : ∃ d, ∃ j < 120, Opens ρ v d j := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := inv (ρ := ρ) v 5 (by omega)
  have hdv := p3 (by omega)
  simp only [size_5, cum_5] at hdv p4
  have ht := top_pos (ρ := ρ) v
  by_cases h4 : Fits ρ v 4 (edge ρ v 4)
  · obtain ⟨q1, q2, -⟩ := inv (ρ := ρ) v 4 (by omega)
    have m := h4.1
    rw [if_pos (by norm_num), size_4] at m
    exact ⟨4, edge ρ v 4 - 16, by omega, (opens_iff v 4 _).2 ⟨h4, le_rfl, show _ < edge ρ v 4 by omega⟩⟩
  · obtain ⟨-, -, -, q4, -⟩ := inv (ρ := ρ) v 4 (by omega)
    have e : spent ρ v 5 = spent ρ v 4 := by rw [spent, if_neg h4, add_zero]
    rw [cum_4] at q4
    have hf : Fits ρ v 5 (edge ρ v 5) := ⟨by rw [if_neg (by norm_num), size_5]; omega,
      fun j hj hj' => free_ring v j (by omega) (by rw [size_5] at hj'; omega)⟩
    exact ⟨5, edge ρ v 5 - 32, by omega, (opens_iff v 5 _).2 ⟨hf, le_rfl, show _ < edge ρ v 5 by omega⟩⟩
theorem split : Claim := fun ρ hρ =>
  have : Fact (Wide ρ) := ⟨by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl <;> norm_num [Wide, Row.small, Row.large]⟩
  ⟨⟨Opens ρ, fun v d j hj h => inside v d j hj h, fun v d d' j => disjoint v d d' j, nonempty⟩, rfl⟩
end Moulin.Intervals
