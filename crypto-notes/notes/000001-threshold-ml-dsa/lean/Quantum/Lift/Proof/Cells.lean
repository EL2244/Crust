import Quantum.Lift.Statement.Cells
import Quantum.Lift.Proof.Ranking
import Quantum.Lift.Proof.OneOracleTie
/-! # The readings of the cells lie near them -/
noncomputable section
namespace Quantum.Cells
open Classical Common Common.Ladder Finset
open scoped ENNReal
attribute [local irreducible] Common.Ball Ranking.nth Ranking.index Ranking.count Common.sampleInBall BallInverse.sample BallInverse.bytes

/-- A share δ either way. -/
def Near {α : Type} (ν ν' : PMF α) (δ : ℝ) : Prop := ∀ a, |(ν' a).toReal - (ν a).toReal| ≤ δ * (ν a).toReal
theorem count_mod (M P v : ℕ) (hP : 0 < P) (hv : v < P) :
    #{m : Fin M | m.val % P = v} = M / P + if v < M % P then 1 else 0 := by
  have e := Nat.count_modEq_card M hP v
  rw [Nat.mod_eq_of_lt hv] at e
  rw [← e, Nat.count_eq_card_filter_range]
  refine (card_bij (fun m _ => m.val) (fun m hm => ?_) (fun _ _ _ _ h => Fin.ext h) fun x hx => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hm
    simp only [mem_filter, mem_range, m.isLt, true_and, Nat.ModEq, hm, Nat.mod_eq_of_lt hv]
  · simp only [mem_filter, mem_range, Nat.ModEq, Nat.mod_eq_of_lt hv] at hx
    exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩
theorem map_apply_fin {α : Type} (M : ℕ) [NeZero M] (f : ℕ → α) (a : α) :
    ((unif (Fin M)).map fun m : Fin M => f m.val) a = #{m : Fin M | f m.val = a} / M := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [Finset.card_filter, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  exact sum_congr rfl fun m _ => by
    by_cases h : f m.val = a
    · simp [h]
    · have h' : ¬ a = f m.val := fun e => h e.symm
      simp [h, h']
/-- A count of residues lies within one of M / P. -/
theorem near_count (M P c : ℕ) (hP : 0 < P) (hM : P ≤ M) (hle : c * P ≤ M + P)
    (hge : M < c * P + P) : |(c / M : ℝ) - 1 / P| ≤ P / M * (1 / P) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le hP hM
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have h1 : (c : ℝ) * P ≤ M + P := by exact_mod_cast hle
  have h2 : (M : ℝ) < c * P + P := by exact_mod_cast hge
  have key : (c : ℝ) / M - 1 / P = (c * P - M) / (M * P) := by field_simp
  rw [key, abs_div, abs_of_pos (mul_pos hM0 hP0), div_le_iff₀ (mul_pos hM0 hP0),
    show (P : ℝ) / M * (1 / P) * (M * P) = P by field_simp]
  exact abs_le.2 ⟨by linarith, by linarith⟩
/-- A map that reads m mod P and names each element of S once, against the uniform distribution on S. -/
theorem near_enum {α : Type} (M P : ℕ) [NeZero M] (hP : 0 < P) (hM : P ≤ M) (f : ℕ → α) (idx : α → ℕ) (S : α → Prop)
    (hf : ∀ m a, f m = a ↔ S a ∧ m % P = idx a) (hidx : ∀ a, S a → idx a < P) (ν : PMF α)
    (hν : ∀ a, (ν a).toReal = if S a then (1 : ℝ) / P else 0) :
    Near ν ((unif (Fin M)).map fun m : Fin M => f m.val) (P / M) := by
  intro a
  rw [map_apply_fin, hν]
  by_cases hS : S a
  · have e : #{m : Fin M | f m.val = a} = #{m : Fin M | m.val % P = idx a} := by
      congr 1; ext m; simp only [mem_filter, mem_univ, true_and, hf, hS]
    rw [if_pos hS, e, count_mod M P _ hP (hidx a hS), ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    have dm := Nat.div_add_mod M P
    have ml := Nat.mod_lt M hP
    refine near_count M P _ hP hM ?_ ?_ <;> rw [add_mul, mul_comm _ P] <;> split_ifs <;> omega
  · have e : #{m : Fin M | f m.val = a} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro m _ h; exact hS ((hf _ _).1 h).1
    rw [if_neg hS, e]; simp
theorem Near.mono {α : Type} {ν ν' : PMF α} {δ δ' : ℝ} (h : Near ν ν' δ) (l : δ ≤ δ') : Near ν ν' δ' :=
  fun a => (h a).trans (mul_le_mul_of_nonneg_right l ENNReal.toReal_nonneg)
theorem toReal_map {α β : Type} [Fintype α] (p : PMF α) (f : α → β) (b : β) :
    (p.map f b).toReal = ∑ a, if b = f a then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ => by split_ifs <;> simp [p.apply_ne_top]]
  exact sum_congr rfl fun a _ => by split_ifs <;> simp
theorem Near.map {α β : Type} [Fintype α] {ν ν' : PMF α} {δ : ℝ} (h : Near ν ν' δ) (f : α → β) :
    Near (ν.map f) (ν'.map f) δ := fun b => by
  rw [toReal_map, toReal_map, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  split_ifs
  · exact h a
  · simp
theorem digits_eq {n m : ℕ} {y : Fin n → Fin 256} : digits n m = y ↔ m % 256 ^ n = finFunctionFinEquiv y := by
  rw [digits, Equiv.symm_apply_eq, Fin.ext_iff]
theorem near_digits (n M : ℕ) [NeZero M] (hM : 256 ^ n ≤ M) :
    Near (unif (Fin n → Fin 256)) ((unif (Fin M)).map fun m : Fin M => digits n m.val) ((256 ^ n : ℕ) / M) :=
  near_enum M (256 ^ n) (by positivity) hM (digits n) (fun o => finFunctionFinEquiv o) (fun _ => True)
    (fun _ _ => digits_eq.trans (true_and _).symm.to_iff) (fun o _ => (finFunctionFinEquiv o).isLt) _ fun o => by simp

def fibre {O C : Type} [Fintype O] (f : O → C) (c : C) : Finset O := {o | f o = c}
theorem mem_fibre {O C : Type} [Fintype O] {f : O → C} {c : C} {o : O} : o ∈ fibre f c ↔ f o = c := by simp [fibre]

/-! ## Strings with a given label -/
theorem ceil_iff {r B N : ℕ} (h1 : r < B) (h2 : B ≤ N) (t : ℕ) : t < (N - r + B - 1) / B ↔ r + B * t < N := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.succ_mul, mul_comm t]
  omega
section Class
variable {O : Type} {n n' B r s : ℕ} (e : O ≃ (Fin n → Fin 256) × (Fin n' → Fin 256))
/-- The strings whose first part is r modulo B, named by a number. -/
def pick (B r s m : ℕ) : O := e.symm (digits n (r + B * (m % s)), digits n' (m / s))
def index (B s : ℕ) (o : O) : ℕ := finFunctionFinEquiv (e o).1 / B + s * finFunctionFinEquiv (e o).2
variable (hr : r < B) (hs : ∀ t, t < s ↔ r + B * t < 256 ^ n) (hB : B ≤ 256 ^ n)
include hr hs hB
theorem s_pos : 0 < s := (hs 0).2 (by omega)
omit hB in
theorem s_le : s ≤ 256 ^ n := by
  by_contra h
  have := (hs _).1 (not_le.1 h)
  have := Nat.le_mul_of_pos_left (256 ^ n) (show 0 < B by omega)
  omega
omit hr hB in
theorem quot_lt {o : O} (h : (finFunctionFinEquiv (e o).1 : ℕ) % B = r) : (finFunctionFinEquiv (e o).1 : ℕ) / B < s := by
  rw [hs, ← h, Nat.mod_add_div]
  exact (finFunctionFinEquiv (e o).1).isLt
omit hr hB in
theorem index_lt {o : O} (h : (finFunctionFinEquiv (e o).1 : ℕ) % B = r) : index e B s o < s * 256 ^ n' := by
  have h1 := quot_lt e hs h
  have := Nat.mul_le_mul_left s (show (finFunctionFinEquiv (e o).2 : ℕ) + 1 ≤ 256 ^ n' from (finFunctionFinEquiv (e o).2).isLt)
  rw [mul_add, mul_one] at this
  rw [index]
  omega
theorem pick_iff (m : ℕ) (o : O) :
    pick e B r s m = o ↔ (finFunctionFinEquiv (e o).1 : ℕ) % B = r ∧ m % (s * 256 ^ n') = index e B s o := by
  have p := s_pos hr hs hB
  rw [pick, Equiv.symm_apply_eq, Prod.ext_iff, digits_eq, digits_eq, Nat.mod_eq_of_lt ((hs _).1 (Nat.mod_lt m p)), Nat.mod_mul, index]
  constructor
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [← e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · rw [← e1, ← e2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  · rintro ⟨l, u⟩
    have q := quot_lt e hs l
    have e1 := congrArg (· % s) u
    have e2 := congrArg (· / s) u
    simp only [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mod_eq_of_lt q] at e1
    simp only [Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt q, Nat.div_eq_of_lt (Nat.mod_lt m p), zero_add] at e2
    exact ⟨by rw [e1, ← l, Nat.mod_add_div], e2⟩
theorem card_class [Fintype O] {C : Type} {f : O → C} {c : C} (hf : ∀ o, f o = c ↔ (finFunctionFinEquiv (e o).1 : ℕ) % B = r) :
    #(fibre f c) = s * 256 ^ n' := by
  have lt {o} (h : o ∈ fibre f c) := index_lt e hs ((hf o).1 (mem_fibre.1 h))
  rw [← card_range (s * 256 ^ n')]
  refine card_bij (fun o _ => index e B s o) (fun o h => mem_range.2 (lt h)) (fun o h o' h' u => ?_) fun m hm => ?_
  · have a := (pick_iff e hr hs hB (index e B s o) o).2 ⟨(hf o).1 (mem_fibre.1 h), Nat.mod_eq_of_lt (lt h)⟩
    have b := (pick_iff e hr hs hB (index e B s o) o').2 ⟨(hf o').1 (mem_fibre.1 h'), (Nat.mod_eq_of_lt (lt h)).trans u⟩
    exact a.symm.trans b
  · have a := (pick_iff e hr hs hB m _).1 rfl
    exact ⟨pick e B r s m, mem_fibre.2 ((hf _).2 a.1), a.2.symm.trans (Nat.mod_eq_of_lt (mem_range.1 hm))⟩
end Class
theorem given_unif {O C : Type} [Fintype O] [Nonempty O] (f : O → C) (c : C) (h : 0 < #(fibre f c)) (o : O) :
    (given (unif O) (f · = c) o).toReal = if f o = c then (1 : ℝ) / #(fibre f c) else 0 := by
  have m : ((unif O).map f c).toReal = #(fibre f c) / Fintype.card O := by
    rw [toReal_map, fibre, card_filter, Nat.cast_sum, sum_div]
    exact sum_congr rfl fun a _ => by by_cases e : f a = c <;> simp [e, eq_comm (a := c)]
  have p : (0 : ℝ) < #(fibre f c) := by exact_mod_cast h
  have k : (0 : ℝ) < Fintype.card O := by exact_mod_cast Fintype.card_pos
  rw [TwoStep.given_apply fun z => by rw [z] at m; exact (div_pos p k).ne m, ENNReal.toReal_mul, ENNReal.toReal_inv, m]
  split_ifs
  · simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]; field_simp
  · simp
theorem given_none {O : Type} (p : PMF O) {test : O → Prop} (h : ∀ o, ¬ test o) : given p test = p :=
  dif_neg fun ⟨o, ho, _⟩ => h o ho
theorem near_class {O C : Type} [Fintype O] [Nonempty O] {n n' B r s : ℕ} (e : O ≃ (Fin n → Fin 256) × (Fin n' → Fin 256))
    (hr : r < B) (hs : ∀ t, t < s ↔ r + B * t < 256 ^ n) (hB : B ≤ 256 ^ n) {f : O → C} {c : C}
    (hf : ∀ o, f o = c ↔ (finFunctionFinEquiv (e o).1 : ℕ) % B = r) (M : ℕ) [NeZero M] (hM : 256 ^ (n + n') ≤ M) :
    Near (given (unif O) (f · = c)) ((unif (Fin M)).map fun m : Fin M => pick e B r s m.val) ((256 ^ (n + n') : ℕ) / M) := by
  have le : s * 256 ^ n' ≤ 256 ^ (n + n') := (Nat.mul_le_mul_right _ (s_le hr hs)).trans (pow_add 256 n n').ge
  have pos : 0 < s * 256 ^ n' := Nat.mul_pos (s_pos hr hs hB) (by positivity)
  refine (near_enum M _ pos (le.trans hM) (pick e B r s) (index e B s) (f · = c) (fun m o => by rw [hf, pick_iff e hr hs hB])
    (fun o h => index_lt e hs ((hf o).1 h)) _ fun o => ?_).mono ?_
  · rw [← card_class e hr hs hB hf]; exact given_unif f c (by rw [card_class e hr hs hB hf]; exact pos) o
  · exact div_le_div_of_nonneg_right (by exact_mod_cast le) M.cast_nonneg
theorem ball_pos : 0 < #Ball := Ball_nonempty.card_pos
theorem ball_small : #Ball ≤ 256 ^ 48 := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) Lifting.card_Ball_le
theorem rank_lt {c : Fin 256 → ℤ} (hc : c ∈ Ball) : Ranking.index 256 49 c < #Ball :=
  (Ranking.unrank_rank 256 49 c ((Ranking.in_iff c).2 hc)).1.trans_eq Ranking.card_eq.symm
theorem label_eq (y : Seed) : two.label y = Ranking.nth (finFunctionFinEquiv y % #Ball) := by simp only [fips]
theorem label_iff {c : Fin 256 → ℤ} (hc : c ∈ Ball) (y : Seed) :
    two.label y = c ↔ (finFunctionFinEquiv y : ℕ) % #Ball = Ranking.index 256 49 c := by
  rw [label_eq]
  refine ⟨fun e => ?_, fun e => by rw [e]; exact Ranking.ranks.2.1 c hc⟩
  rw [← e, Ranking.ranks.2.2.1 _ (Nat.mod_lt _ ball_pos)]
theorem label_mem (y : Seed) : two.label y ∈ Ball := by
  rw [label_eq]; exact mem_coe.1 (Ranking.ranks.1.1 (Set.mem_Iio.2 (Nat.mod_lt _ ball_pos)))
theorem mem_range_label {c : Fin 256 → ℤ} (hc : c ∈ Ball) : c ∈ Set.range two.label :=
  ⟨digits 48 (Ranking.index 256 49 c), (label_iff hc _).2 (by
    rw [← digits_eq.1 rfl, Nat.mod_eq_of_lt ((rank_lt hc).trans_le ball_small), Nat.mod_eq_of_lt (rank_lt hc)])⟩
theorem short_iff (x : Bytes) : x ∈ Set.range two.short ↔ x.length = 48 :=
  ⟨fun ⟨_, e⟩ => e ▸ List.length_ofFn, fun e => ⟨fun i => x.get (i.cast e.symm), by
    show List.ofFn _ = x
    refine List.ext_get (List.length_ofFn.trans e.symm) fun i _ _ => by simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]⟩⟩
theorem Near.close {α : Type} {ν ν' : PMF α} {δ ε : ℝ} (h : Near ν ν' δ) (e : 0 ≤ ε) : Close ν ν' δ ε :=
  ⟨ν, fun a => by nlinarith [ENNReal.toReal_nonneg (a := ν a)], h⟩
theorem cell_some (x : Bytes) (c : Fin 256 → ℤ) : two.cell (x, some c) = given (unif Out) fun o =>
    if x ∈ Set.range two.short then sampleInBall o = c ∧ c ∈ Set.range two.label else two.label (two.head o) = c := by
  simp only [TwoStep.cell, fips]
set_option linter.constructorNameAsVariable false in
theorem reads (undo : BallInverse.Near) (run : BallInverse.AsTables) : Reads := by
  intro M _ hM z
  have all : Near (unif Out) ((unif (Fin M)).map fun m : Fin M => digits 256 m.val) (256 ^ 256 / M) :=
    (near_digits 256 M hM).mono (by rw [Nat.cast_pow, Nat.cast_ofNat])
  have e0 : (0 : ℝ) ≤ 1 / 2 ^ 400 := by positivity
  obtain ⟨x, _ | c⟩ := z
  · exact all.close e0
  rw [cell_some]
  by_cases hc : c ∈ Ball
  · by_cases hx : x.length = 48
    · rw [show (fun m : Fin M => read (x, some c) m.val) = BallInverse.sample c ∘ fun m : Fin M => digits 256 m.val from
        funext fun _ => (if_pos hc).trans ((if_pos hx).trans (funext (run c _))), ← PMF.map_comp,
        funext fun o => (if_pos ((short_iff x).2 hx)).trans (propext (and_iff_left (mem_range_label hc)))]
      exact ⟨_, undo c hc, all.map _⟩
    · rw [show (fun m : Fin M => read (x, some c) m.val) = fun m : Fin M => labelled c m.val from
        funext fun _ => (if_pos hc).trans (if_neg hx)]
      simp only [if_neg ((short_iff x).not.2 hx)]
      have := near_class two.split (s := slots c) (rank_lt hc) (fun t => by rw [slots]; exact ceil_iff (rank_lt hc) ball_small t)
        ball_small (f := fun o => two.label (two.head o)) (fun o => label_iff hc _) M (le_of_eq_of_le (by norm_num) hM)
      rw [show (fun m : Fin M => labelled c m.val) = fun m : Fin M => pick two.split #Ball (Ranking.index 256 49 c) (slots c) m.val from
        funext fun m => by rw [labelled, pick]]
      have k : ((256 ^ (48 + 208) : ℕ) : ℝ) / M ≤ 256 ^ 256 / M := by
        rw [show 48 + 208 = 256 from rfl, Nat.cast_pow, Nat.cast_ofNat]
      exact (this.mono k).close e0
  · rw [show (fun m : Fin M => read (x, some c) m.val) = fun m : Fin M => digits 256 m.val from funext fun _ => if_neg hc,
      given_none]
    · exact all.close e0
    · intro o h
      split_ifs at h
      · obtain ⟨y, e⟩ := h.2; exact hc (e ▸ label_mem y)
      · exact hc (h ▸ label_mem _)
end Quantum.Cells
