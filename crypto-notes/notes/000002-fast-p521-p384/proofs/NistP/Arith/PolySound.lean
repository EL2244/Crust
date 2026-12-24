import NistP.Arith.Poly
import Mathlib.Tactic
/-! # Tries, intervals and polynomials: what the operations mean -/
namespace NistP.Arith

@[simp] theorem Trie.get_leaf (k : Nat) : (Trie.leaf : Trie α).get k = none := rfl

theorem Trie.get_closed (x : α) (k j : Nat) : ∀ d lo : Nat,
    (Trie.closedC x k d lo).getC j = if j = k then some x else none
  | 0, _ => by simp only [Trie.closedC, Trie.getC, eq_comm]
  | d + 1, lo => by
    simp only [Trie.closedC]
    split <;> simp only [Trie.getC, Trie.get_closed x k j d] <;> split_ifs <;> first | rfl | omega

theorem Trie.get_open (x : α) (k j : Nat) : ∀ f lo d : Nat,
    (Trie.openC x k f lo d).getC j = if j = k then some x else none
  | 0, _, _ => by simp only [Trie.openC, Trie.getC, eq_comm]
  | f + 1, lo, d => by
    simp only [Trie.openC]
    split <;> simp only [Trie.getC, Trie.get_closed, Trie.get_open x k j f] <;> split_ifs <;> first | rfl | omega

theorem Trie.get_set (t : Trie α) (x : α) (k j : Nat) :
    (t.set x k).get j = if j = k then some x else t.get j := by
  rw [Trie.set_eq, Trie.get_eq]
  induction t with
  | gap lo d g => simp only [Trie.setC]; split <;> simp only [Trie.get_open, Trie.get_closed, Trie.getC]
  | val i v => simp only [Trie.setC]; split_ifs <;> simp only [Trie.getC] <;> split_ifs <;> first | rfl | omega
  | node p l r ihl ihr =>
    simp only [Trie.setC]; split <;> simp only [Trie.getC, ihl, ihr] <;> split_ifs <;> first | rfl | omega

theorem pow2_eq (k : Nat) : pow2 k = 2 ^ k := by simp [pow2]
theorem pow2_pos (k : Nat) : 0 < pow2 k := by rw [pow2_eq]; positivity

namespace Rng
variable {a b : Rng} {x y : Int}
theorem has_pt (c : Int) : (pt c).Has c := ⟨le_refl _, le_refl _⟩
theorem has_add (h : a.Has x) (k : b.Has y) : (a.add b).Has (x + y) := by
  rw [add_eq]; unfold Has addC at *; constructor <;> simp only <;> omega
theorem has_sub (h : a.Has x) (k : b.Has y) : (a.sub b).Has (x - y) := by
  rw [sub_eq]; unfold Has subC at *; constructor <;> simp only <;> omega
theorem has_scale (c : Int) (h : a.Has x) : (a.scale c).Has (c * x) := by
  obtain ⟨h1, h2⟩ := h
  rw [scale_eq]; unfold scaleC Has
  split_ifs with hc <;> constructor <;> simp only <;> nlinarith

private theorem mul_between (c lo hi x : Int) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    min (c * lo) (c * hi) ≤ c * x ∧ c * x ≤ max (c * lo) (c * hi) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨le_trans (min_le_left _ _) (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩

theorem has_mul (h : a.Has x) (k : b.Has y) : (a.mul b).Has (x * y) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨k1, k2⟩ := k
  rw [mul_eq]; unfold mulC Has
  split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨c1, c2⟩ := hc
    constructor <;> simp only
    · exact mul_le_mul h1 k1 c2 (by omega)
    · exact mul_le_mul h2 k2 (by omega) (by omega)
  · have e1 := mul_between y a.lo a.hi x h1 h2
    have e2 := mul_between a.lo b.lo b.hi y k1 k2
    have e3 := mul_between a.hi b.lo b.hi y k1 k2
    rw [mul_comm y a.lo, mul_comm y a.hi, mul_comm y x] at e1
    simp only
    omega
theorem has_sq (h : a.Has x) : a.sq.Has (x * x) := by
  obtain ⟨h1, h2⟩ := h
  unfold sq Has
  split_ifs with c1 c2
  · constructor <;> simp only <;> nlinarith
  · constructor <;> simp only <;> nlinarith
  · refine ⟨mul_self_nonneg x, ?_⟩
    simp only
    rcases le_total 0 x with hx | hx
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
theorem has_meet (h : a.Has x) (k : b.Has x) : (a.meet b).Has x := by
  rw [meet_eq]; unfold Has meetC at *; constructor <;> simp only <;> omega
theorem has_join_left (h : a.Has x) : (a.join b).Has x := by
  unfold Has join at *; split_ifs <;> constructor <;> (try simp only) <;> omega
theorem has_join_right (h : b.Has x) : (a.join b).Has x := by
  unfold Has join at *; split_ifs <;> constructor <;> (try simp only) <;> omega
theorem within_has {lo hi : Int} (w : a.within lo hi = true) (h : a.Has x) : lo ≤ x ∧ x ≤ hi := by
  rw [within_eq] at w; unfold Has withinC at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at w
  omega
theorem has_fdiv {d : Int} (hd : 0 < d) (h : a.Has x) : (a.fdiv d).Has (x / d) := by
  rw [fdiv_eq]; exact ⟨Int.ediv_le_ediv hd h.1, Int.ediv_le_ediv hd h.2⟩
theorem has_exactDiv {d : Int} (hd : 0 < d) (h : a.Has (d * y)) : (a.exactDiv d).Has y := by
  obtain ⟨h1, h2⟩ := h
  have e1 : -y ≤ (-a.lo) / d := (Int.le_ediv_iff_mul_le hd).2 (by linarith)
  have e2 : y ≤ a.hi / d := (Int.le_ediv_iff_mul_le hd).2 (by linarith)
  unfold Has exactDiv
  constructor <;> simp only <;> omega

private theorem emod_le_of_dvd {d u v : Int} (hd : 0 < d) (hu : 0 ≤ u) (h : d ∣ u - v) : v % d ≤ u := by
  have e : v % d = u % d := (Int.modEq_iff_dvd.2 h)
  rw [e]
  have := Int.emod_add_mul_ediv u d
  have q := Int.ediv_nonneg hu hd.le
  nlinarith

theorem has_residue {d r : Int} (hd : 0 < d) (hr : d ∣ x - r) (h : a.Has x) : (a.residue d r).Has x := by
  obtain ⟨h1, h2⟩ := h
  have e1 : (r - a.lo) % d ≤ x - a.lo := emod_le_of_dvd hd (by omega) (by convert hr using 1; ring)
  have e2 : (a.hi - r) % d ≤ a.hi - x := emod_le_of_dvd hd (by omega) (by
    have := (Int.dvd_neg).2 hr
    convert this using 1; ring)
  unfold Has residue
  constructor <;> simp only <;> omega
end Rng

/-- The product of the values of the digits. -/
def Mono.eval (ρ : Nat → Int) (m : Nat) : Int :=
  if _h : m = 0 then 1 else ρ (m % 1048576) * Mono.eval ρ (m / 1048576)
decreasing_by omega

def Poly.eval (ρ : Nat → Int) : Poly → Int
  | .nil => 0
  | .cons c m p => c * Mono.eval ρ m + p.eval ρ

/-- The ranges recorded for atoms hold. -/
def AtomsOk (ρ : Nat → Int) (t : Trie Rng) : Prop := ∀ a r, t.get a = some r → r.Has (ρ a)

def AsgOk (ρ : Nat → Int) (asg : List (Nat × Int)) : Prop := ∀ e ∈ asg, ρ e.1 = e.2

namespace Mono
variable {ρ : Nat → Int}

@[simp] theorem eval_zero : eval ρ 0 = 1 := by rw [eval]; simp

theorem eval_pos {m : Nat} (h : m ≠ 0) : eval ρ m = ρ (m % 1048576) * eval ρ (m / 1048576) := by
  rw [eval]; simp [h]

theorem eval_digit (h0 : ρ 0 = 1) (m : Nat) {d : Nat} (hd : d < 1048576) :
    eval ρ (m * 1048576 + d) = ρ d * eval ρ m := by
  by_cases h : m * 1048576 + d = 0
  · have h1 : m = 0 := by omega
    have h2 : d = 0 := by omega
    subst h1 h2
    simp [h0]
  · rw [eval_pos h]
    have e1 : (m * 1048576 + d) % 1048576 = d := by omega
    have e2 : (m * 1048576 + d) / 1048576 = m := by omega
    rw [e1, e2]

theorem eval_ins (h0 : ρ 0 = 1) {v : Nat} (hv : v < 1048576) (f : Nat) :
    ∀ m, eval ρ (insC v f m) = ρ v * eval ρ m := by
  induction f with
  | zero => intro m; simp only [insC]; exact eval_digit h0 m hv
  | succ f ih =>
    intro m
    simp only [insC]
    split_ifs with c1 c2
    · subst c1
      have := eval_digit h0 0 hv
      simpa using this
    · exact eval_digit h0 m hv
    · rw [eval_digit h0 _ (Nat.mod_lt _ (by norm_num)), ih, eval_pos c1]; ring

theorem eval_mulAux (h0 : ρ 0 = 1) (f : Nat) :
    ∀ a b, b ≤ f → eval ρ (mulAuxC f a b) = eval ρ a * eval ρ b := by
  induction f with
  | zero =>
    intro a b h
    have : b = 0 := by omega
    subst this; simp [mulAuxC]
  | succ f ih =>
    intro a b h
    simp only [mulAuxC]
    split_ifs with c
    · subst c; simp
    · rw [ih _ _ (by omega), eval_ins h0 (Nat.mod_lt _ (by norm_num)), eval_pos c]; ring

theorem eval_mul (h0 : ρ 0 = 1) (a b : Nat) : eval ρ (mulC a b) = eval ρ a * eval ρ b :=
  eval_mulAux h0 b a b (le_refl _)

theorem eval_remove (h0 : ρ 0 = 1) (v f : Nat) :
    ∀ m r, remove v f m = some r → eval ρ m = ρ v * eval ρ r := by
  induction f with
  | zero => intro m r h; simp [remove] at h
  | succ f ih =>
    intro m r h
    simp only [remove] at h
    split_ifs at h with c1 c2
    · cases h; rw [eval_pos c1, c2]
    · split at h
      · cases h
      · rename_i r' hr
        cases h
        rw [eval_digit h0 _ (Nat.mod_lt _ (by norm_num)), eval_pos c1, ih _ _ hr]; ring

theorem eval_congr {ρ' : Nat → Int} {n : Nat} (e : ∀ i, i < n → ρ i = ρ' i) (f : Nat) :
    ∀ m, belowC n f m = true → eval ρ m = eval ρ' m := by
  induction f with
  | zero => intro m h; simp only [belowC, decide_eq_true_eq] at h; subst h; simp
  | succ f ih =>
    intro m h
    by_cases c : m = 0
    · subst c; simp
    · simp only [belowC, c, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [eval_pos c, eval_pos c, e _ h.1, ih _ h.2]

theorem range_has {t : Trie Rng} (ht : AtomsOk ρ t) (f : Nat) :
    ∀ m r, rangeC t f m = some r → r.Has (eval ρ m) := by
  induction f with
  | zero =>
    intro m r h
    simp only [rangeC] at h
    split_ifs at h with c
    cases h; subst c; simpa using Rng.has_pt 1
  | succ f ih =>
    intro m r h
    simp only [rangeC, ← Trie.get_eq, ← Rng.mul_eq] at h
    split_ifs at h with c
    · cases h; subst c; simpa using Rng.has_pt 1
    all_goals
      split at h
      · cases h
    · rename_i c2 _ g hg
      cases h
      rw [eval_pos c, c2]; simpa using ht _ _ hg
    · rename_i c2 c3 _ g hg
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [eval_pos c, eval_pos c2, c3, ← mul_assoc]
      exact Rng.has_mul (Rng.has_sq (ht _ _ hg)) (ih _ _ hs)
    · rename_i c2 c3 _ g hg
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [eval_pos c]
      exact Rng.has_mul (ht _ _ hg) (ih _ _ hs)

end Mono

namespace Poly
variable {ρ : Nat → Int}
@[simp] theorem eval_nil : eval ρ .nil = 0 := rfl
theorem eval_cons (c : Int) (m : Nat) (p : Poly) : eval ρ (.cons c m p) = c * Mono.eval ρ m + eval ρ p := rfl
@[simp] theorem eval_const (c : Int) : eval ρ (const c) = c := by
  unfold const; split_ifs with h
  · simp [h]
  · simp [eval_cons]
theorem eval_var (h0 : ρ 0 = 1) {v : Nat} (h : v < monoBase) : eval ρ (var v) = ρ v := by
  have := Mono.eval_digit h0 0 (d := v) h
  simp only [var, eval_cons]
  simpa using this
theorem eval_scaleAux (k : Int) (p : Poly) : eval ρ (scaleAuxC k p) = k * eval ρ p := by
  induction p with
  | nil => simp [scaleAuxC]
  | cons c m p ih => simp only [scaleAuxC, eval_cons, ih]; ring
@[simp] theorem eval_scale (k : Int) (p : Poly) : eval ρ (scale k p) = k * eval ρ p := by
  rw [scale_eq]; unfold scaleC; split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · exact eval_scaleAux k p
theorem eval_addScaledGo (k c : Int) (m : Nat) (p : Poly) {g : Poly → Poly}
    (hg : ∀ q, eval ρ (g q) = eval ρ p + k * eval ρ q) (q : Poly) :
    eval ρ (addScaledGo k c m p g q) = eval ρ (.cons c m p) + k * eval ρ q := by
  induction q with
  | nil => simp [addScaledGo]
  | cons d n q ih =>
    simp only [addScaledGo]
    split_ifs with h1 h2 h3
    · subst h1
      have : c = -(k * d) := by omega
      subst this
      simp only [hg, eval_cons]; ring
    · subst h1; simp only [hg, eval_cons]; ring
    · simp only [ih, eval_cons]; ring
    · simp only [hg, eval_cons]; ring
theorem eval_addScaled (k : Int) (p : Poly) : ∀ q, eval ρ (addScaledC k p q) = eval ρ p + k * eval ρ q := by
  induction p with
  | nil => intro q; simp [addScaledC, eval_scaleAux]
  | cons c m p ih => exact eval_addScaledGo k c m p ih
theorem eval_addGo (c : Int) (m : Nat) (p : Poly) {g : Poly → Poly}
    (hg : ∀ q, eval ρ (g q) = eval ρ p + eval ρ q) (q : Poly) :
    eval ρ (addGo c m p g q) = eval ρ (.cons c m p) + eval ρ q := by
  induction q with
  | nil => simp [addGo]
  | cons d n q ih =>
    simp only [addGo]
    split_ifs with h1 h2 h3
    · subst h1
      have : c = -d := by omega
      subst this
      simp only [hg, eval_cons]; ring
    · subst h1; simp only [hg, eval_cons]; ring
    · simp only [ih, eval_cons]; ring
    · simp only [hg, eval_cons]; ring
theorem eval_addC (p : Poly) : ∀ q, eval ρ (addC p q) = eval ρ p + eval ρ q := by
  induction p with
  | nil => intro q; simp [addC]
  | cons c m p ih => exact eval_addGo c m p ih
@[simp] theorem eval_add (p q : Poly) : eval ρ (add p q) = eval ρ p + eval ρ q := by rw [add_eq, eval_addC]
@[simp] theorem eval_sub (p q : Poly) : eval ρ (sub p q) = eval ρ p - eval ρ q := by
  rw [sub_eq, subC, eval_addScaled]; ring
@[simp] theorem eval_addMul (p : Poly) (k : Int) (q : Poly) : eval ρ (addMul p k q) = eval ρ p + k * eval ρ q := by
  rw [addMul_eq, addMulC]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2, eval_addC]
  · exact eval_addScaled k p q
theorem eval_mulTerm (h0 : ρ 0 = 1) (k : Int) (n : Nat) (p : Poly) :
    eval ρ (mulTermC k n p) = k * Mono.eval ρ n * eval ρ p := by
  induction p with
  | nil => simp [mulTermC]
  | cons c m p ih => simp only [mulTermC, eval_cons, ih, Mono.eval_mul h0]; ring
theorem eval_mul (h0 : ρ 0 = 1) (p q : Poly) : eval ρ (mul p q) = eval ρ p * eval ρ q := by
  rw [mul_eq]
  induction q with
  | nil => simp [mulC]
  | cons d n q ih => simp only [mulC, eval_addC, eval_mulTerm h0, ih, eval_cons]; ring
theorem dvd_of_allDvd {d : Int} {p : Poly} (h : allDvd d p = true) : d ∣ eval ρ p := by
  rw [allDvd_eq] at h
  induction p with
  | nil => simp
  | cons c m p ih =>
    simp only [allDvdC, Bool.and_eq_true, beq_iff_eq] at h
    rw [eval_cons]
    exact dvd_add (Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero h.1) _) (ih h.2)
theorem eval_divBy {d : Int} {p : Poly} (h : allDvd d p = true) : d * eval ρ (divBy d p) = eval ρ p := by
  rw [allDvd_eq] at h
  induction p with
  | nil => simp [divBy]
  | cons c m p ih =>
    simp only [allDvdC, Bool.and_eq_true, beq_iff_eq] at h
    have e := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h.1)
    simp only [divBy, eval_cons]
    rw [mul_add, ih h.2, ← mul_assoc, e]
theorem eval_reduce (d : Int) (p : Poly) : d ∣ eval ρ (reduce d p) - eval ρ p := by
  rw [reduce_eq]
  induction p with
  | nil => simp [reduceC]
  | cons c m p ih =>
    simp only [reduceC]
    split_ifs with h1 h2
    · simp only [eval_cons]
      convert ih using 1; ring
    · have : d ∣ c * Mono.eval ρ m := Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero h2) _
      simp only [eval_cons]
      convert dvd_sub ih this using 1; ring
    · have e : d ∣ c % d - c := by
        rw [Int.emod_def]; exact ⟨-(c / d), by ring⟩
      simp only [eval_cons]
      convert dvd_add ih (Dvd.dvd.mul_right e (Mono.eval ρ m)) using 1; ring
theorem eval_congr {ρ' : Nat → Int} {n : Nat} {p : Poly} (h : varsLt n p = true) (e : ∀ i, i < n → ρ i = ρ' i) :
    eval ρ p = eval ρ' p := by
  rw [varsLt_eq] at h
  induction p with
  | nil => rfl
  | cons c m p ih =>
    simp only [varsLtC, Bool.and_eq_true] at h
    rw [eval_cons, eval_cons, ih h.2, Mono.eval_congr e _ _ h.1]
theorem range_has {t : Trie Rng} {p : Poly} {r : Rng} (ht : AtomsOk ρ t) (h : range t p = some r) :
    r.Has (eval ρ p) := by
  rw [range_eq] at h
  induction p generalizing r with
  | nil => simp only [rangeC] at h; cases h; exact Rng.has_pt 0
  | cons c m p ih =>
    simp only [rangeC, ← Rng.scale_eq, ← Rng.add_eq] at h
    split at h
    · rename_i a b ha hb
      cases h
      exact Rng.has_add (Rng.has_scale c (Mono.range_has ht _ _ _ ha)) (ih hb)
    · cases h
theorem eval_isConst {p : Poly} {c : Int} (h : isConst p = some c) : eval ρ p = c := by
  unfold isConst at h
  split at h
  · cases h; rfl
  · cases h; simp [eval_cons]
  · cases h
theorem eval_splitVar (h0 : ρ 0 = 1) (v : Nat) (p : Poly) :
    eval ρ p = eval ρ (splitVar v p).1 + ρ v * eval ρ (splitVar v p).2 := by
  induction p with
  | nil => simp [splitVar]
  | cons c m p ih =>
    simp only [splitVar]
    split
    · simp only [eval_cons]; rw [ih]; ring
    · rename_i n hn
      simp only [eval_cons]; rw [ih, Mono.eval_remove h0 _ _ _ _ hn]; ring
theorem eval_substAux (h0 : ρ 0 = 1) {v : Nat} {x : Int} (hv : ρ v = x) (f : Nat) :
    ∀ p, eval ρ (substAux v x f p) = eval ρ p := by
  induction f with
  | zero => intro p; rfl
  | succ f ih =>
    intro p
    have e := eval_splitVar h0 v p
    simp only [substAux]
    split
    · rename_i a ha
      rw [ha] at e; simpa using e.symm
    · rename_i a b _ ha
      rw [ha] at e
      rw [eval_addMul, ih, e, hv]
theorem eval_subst (h0 : ρ 0 = 1) {asg : List (Nat × Int)} (ha : AsgOk ρ asg) (p : Poly) :
    eval ρ (subst asg p) = eval ρ p := by
  induction asg generalizing p with
  | nil => rfl
  | cons e r ih =>
    obtain ⟨v, x⟩ := e
    simp only [subst]
    rw [ih (fun e he => ha e (List.mem_cons_of_mem _ he)), eval_substAux h0 (ha (v, x) List.mem_cons_self)]
end Poly

end NistP.Arith
