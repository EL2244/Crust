import MoulinMajority.Counted.Proof.Programs.BackStream
import MoulinMajority.Proof.RunTable
open Common
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Back
open Classical Finset Shared.Games Shared.GamesMoulin MoulinMajority
open MoulinMajority.Run (gaTab)
open scoped ENNReal

def edge (k : ℕ) : ℕ := if k = 0 then 2 ^ 127 else gaTab k
theorem edge_step : ∀ k < 156, edge (k + 1) ≤ edge k := by decide +kernel
theorem edge_end : edge 156 = 0 := by decide +kernel
theorem edge_anti {a : ℕ} : ∀ {b : ℕ}, a ≤ b → b ≤ 156 → edge b ≤ edge a
  | 0, h, _ => by rw [Nat.le_zero.1 h]
  | b + 1, h, h' => (Nat.of_le_succ h).elim (fun e => (edge_step b h').trans (edge_anti e (by omega))) fun e => by rw [e]
theorem edge_le {k : ℕ} (h : k ≤ 156) : edge k ≤ 2 ^ 127 := edge_anti (Nat.zero_le k) h
def sz (x : ℕ) : ℕ := #{k ∈ range 155 | x / 2 < edge (k + 1)}
def cls (x : ℕ) : ℕ := x % 2 + 2 * sz x
def lev (t : ℕ) : ℕ := if t % 2 = 1 then 155 - t / 2 else 155 + t / 2
def cnt (t : ℕ) : ℕ := edge (t / 2) - edge (t / 2 + 1)
theorem sz_le (x : ℕ) : sz x ≤ 155 := (card_filter_le ..).trans (card_range _).le
theorem sz_eq {x s : ℕ} (h : s ≤ 155) (h1 : edge (s + 1) ≤ x / 2) (h2 : x / 2 < edge s) : sz x = s := by
  rw [sz, ← card_range s]; congr 1; ext k
  simp only [mem_filter, mem_range]
  refine ⟨fun ⟨a, b⟩ => by_contra fun e => ?_, fun a => ⟨by omega, h2.trans_le (edge_anti (by omega) (by omega))⟩⟩
  have := edge_anti (show s + 1 ≤ k + 1 by omega) (by omega); omega
theorem sz_spec {x : ℕ} (h : x < 2 ^ 128) : edge (sz x + 1) ≤ x / 2 ∧ x / 2 < edge (sz x) := by
  have e : ∃ s, edge (s + 1) ≤ x / 2 := ⟨155, by rw [edge_end]; omega⟩
  have l : Nat.find e ≤ 155 := Nat.find_min' e (by rw [edge_end]; omega)
  have g : x / 2 < edge (Nat.find e) := by
    rcases Nat.eq_zero_or_pos (Nat.find e) with z | z
    · rw [z, edge, if_pos rfl]; omega
    · have := Nat.find_min e (show Nat.find e - 1 < Nat.find e by omega)
      rw [Nat.sub_add_cancel z] at this; omega
  rw [sz_eq l (Nat.find_spec e) g]; exact ⟨Nat.find_spec e, g⟩
theorem cls_lt (x : ℕ) : cls x < 312 := by have := sz_le x; unfold cls; omega
theorem cls_half (x : ℕ) : cls x / 2 = sz x ∧ cls x % 2 = x % 2 := by unfold cls; omega
theorem cnt_cls {x : ℕ} (h : x < 2 ^ 128) : cnt (cls x) ≠ 0 := by have := sz_spec h; rw [cnt, (cls_half x).1]; omega
theorem lev_le {t : ℕ} (h : t < 312) : lev t ≤ 310 := by unfold lev; split_ifs <;> omega
theorem gauss_lev (s : Stream) (n : ℕ) : gaussAt s n = lev (cls (word 16 s n)) - 155 := by
  have e (n x : ℕ) : #{k ∈ Icc 1 n | x / 2 < gaTab k} = #{k ∈ range n | x / 2 < edge (k + 1)} := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← insert_Icc_right_eq_Icc_add_one (by omega), range_add_one, filter_insert, filter_insert, edge, if_neg n.succ_ne_zero]
      split_ifs
      · rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), ih]
      · exact ih
  rw [Run.gaussAt_eq, gaussWith, e, ← sz, lev, (cls_half _).1, (cls_half _).2, ← word]
  have := sz_le (word 16 s n)
  split_ifs <;> omega
def wordLaw (t : ℕ) : PMF ℕ := (below (cnt t)).map fun u => t % 2 + 2 * (edge (t / 2 + 1) + u)
theorem flat_word {t : ℕ} (h : t < 312) (e : cnt t ≠ 0) : Flat (wordLaw t) (fun x => x < 2 ^ 128 ∧ cls x = t) (cnt t : ℝ≥0∞)⁻¹ :=
  flat_below e _ (fun x => x / 2 - edge (t / 2 + 1)) fun x u => by
    have b := edge_le (show t / 2 ≤ 156 by omega)
    unfold cnt at *
    constructor
    · rintro ⟨a, g⟩
      have := sz_eq (x := x) (s := t / 2) (by omega) (by omega) (by omega)
      unfold cls; omega
    · rintro ⟨⟨a, g⟩, g'⟩
      have := sz_spec a; have k := cls_half x
      rw [g] at k; rw [← k.1] at this; omega

variable (u : ℕ → ℕ)
def ways : ℕ → ℕ → ℕ → ℕ
  | 0, Y, _ => if Y = 0 then 1 else 0
  | k + 1, Y, t => ∑ s ∈ range t, cnt s * if u k * lev s ≤ Y then ways k (Y - u k * lev s) 312 else 0
def nextWord (z : ℕ × ℕ) : PMF ℕ := (choice (ways u z.1 z.2) 0 312 9).bind wordLaw
def nextSum (z : ℕ × ℕ) (x : ℕ) : ℕ × ℕ := (z.1 - 1, z.2 - u (z.1 - 1) * lev (cls x))
def Reach (k Y : ℕ) (X : Fin k → ℕ) : Prop := (∀ i, X i < 2 ^ 128) ∧ ∑ i : Fin k, u (k - 1 - i) * lev (cls (X i)) = Y
variable {u} {k Y : ℕ}
theorem ways_zero (Y t : ℕ) : ways u 0 Y t = if Y = 0 then 1 else 0 := by rw [ways]
theorem ways_add (k Y t : ℕ) : ways u (k + 1) Y t =
    ∑ s ∈ range t, cnt s * if u k * lev s ≤ Y then ways u k (Y - u k * lev s) 312 else 0 := by rw [ways]
attribute [irreducible] ways
theorem ways_succ (t : ℕ) : ways u (k + 1) Y (t + 1) =
    ways u (k + 1) Y t + cnt t * if u k * lev t ≤ Y then ways u k (Y - u k * lev t) 312 else 0 := by rw [ways_add, ways_add, sum_range_succ]
theorem reach_succ {X : Fin (k + 1) → ℕ} : Reach u (k + 1) Y X ↔
    X 0 < 2 ^ 128 ∧ u k * lev (cls (X 0)) ≤ Y ∧ Reach u k (Y - u k * lev (cls (X 0))) (Fin.tail X) := by
  have e : ∑ i : Fin k, u (k + 1 - 1 - (i.succ : ℕ)) * lev (cls (X i.succ)) = ∑ i : Fin k, u (k - 1 - i) * lev (cls (Fin.tail X i)) :=
    sum_congr rfl fun i _ => by rw [show k + 1 - 1 - (i.succ : ℕ) = k - 1 - i by simp only [Fin.val_succ]; omega]; rfl
  rw [Reach, Reach, Fin.forall_fin_succ, Fin.sum_univ_succ, e]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.tail]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, by omega, b, by omega⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, c⟩, by omega⟩⟩
theorem ways_ne : ∀ {k Y : ℕ} {X : Fin k → ℕ}, Reach u k Y X → ways u k Y 312 ≠ 0
  | 0, Y, X, h => by have := h.2; simp only [univ_eq_empty, sum_empty] at this; simp [ways_zero, ← this]
  | k + 1, Y, X, h => by
    obtain ⟨a, b, c⟩ := reach_succ.1 h
    rw [ways_add]
    exact fun e => mul_ne_zero (cnt_cls a) (by rw [if_pos b]; exact ways_ne c) (sum_eq_zero_iff.1 e _ (mem_range.2 (cls_lt _)))
theorem nextWord_apply (h : ways u (k + 1) Y 312 ≠ 0) (x : ℕ) : nextWord u (k + 1, Y) x = if x < 2 ^ 128 then
    ((if u k * lev (cls x) ≤ Y then ways u k (Y - u k * lev (cls x)) 312 else 0 : ℕ) : ℝ≥0∞) * (ways u (k + 1) Y 312 : ℝ≥0∞)⁻¹ else 0 := by
  have z : ways u (k + 1) Y 0 = 0 := by rw [ways_add, sum_range_zero]
  have term (t : ℕ) : choice (ways u (k + 1) Y) 0 312 9 t * wordLaw t x = if x < 2 ^ 128 ∧ cls x = t then
      ((if u k * lev t ≤ Y then ways u k (Y - u k * lev t) 312 else 0 : ℕ) : ℝ≥0∞) * (ways u (k + 1) Y 312 : ℝ≥0∞)⁻¹ else 0 := by
    rw [choice_apply (monotone_nat_of_le_succ fun t => by rw [ways_succ]; omega) (by omega) (by norm_num), z, Nat.sub_zero,
      ways_succ, Nat.add_sub_cancel_left]
    by_cases a : t < 312
    · rw [if_pos ⟨Nat.zero_le t, a⟩]
      by_cases b : cnt t = 0
      · rw [b, if_neg fun (e : x < 2 ^ 128 ∧ cls x = t) => cnt_cls e.1 (e.2 ▸ b), zero_mul, Nat.cast_zero, zero_mul, zero_mul]
      · rw [flat_word a b x]
        by_cases e : x < 2 ^ 128 ∧ cls x = t
        · rw [if_pos e, if_pos e, Nat.cast_mul, mul_right_comm, mul_right_comm (cnt t : ℝ≥0∞),
            ENNReal.mul_inv_cancel (by simpa using b) (by simp), one_mul]
        · rw [if_neg e, if_neg e, mul_zero]
    · rw [if_neg fun e => a e.2, zero_mul, if_neg fun (e : x < 2 ^ 128 ∧ cls x = t) => a (e.2 ▸ cls_lt x)]
  rw [nextWord, PMF.bind_apply, tsum_eq_single (cls x) fun t ht => by rw [term, if_neg fun e => ht e.2.symm], term]
  simp only [and_true]
theorem flat_walk (h : ways u k Y 312 ≠ 0) :
    Flat (walk (nextWord u) (nextSum u) k (k, Y)) (Reach u k Y) (ways u k Y 312 : ℝ≥0∞)⁻¹ := by
  induction k generalizing Y with
  | zero =>
    intro X
    have e : Y = 0 := by_contra fun e => h (by rw [ways_zero, if_neg e])
    rw [walk_zero, if_pos ⟨fun i => i.elim0, by simp [e]⟩]; simp [ways_zero, e]
  | succ k ih =>
    intro X
    rw [walk_succ, nextWord_apply h, reach_succ]
    change _ * walk (nextWord u) (nextSum u) k (k, Y - u k * lev (cls (X 0))) (Fin.tail X) = _
    by_cases a : X 0 < 2 ^ 128; swap; · simp only [a, if_false, zero_mul, false_and]
    by_cases b : u k * lev (cls (X 0)) ≤ Y; swap; · simp [b]
    simp only [a, b, if_true, true_and]
    by_cases c : ways u k (Y - u k * lev (cls (X 0))) 312 = 0
    · rw [c, if_neg fun e => ways_ne e c]; simp
    · rw [ih c]; split_ifs
      · rw [mul_right_comm, ENNReal.mul_inv_cancel (by simpa using c) (by simp), one_mul]
      · rw [mul_zero]
theorem ways_le : ∀ (k Y t : ℕ), t ≤ 312 → ways u k Y t ≤ 2 ^ (136 * k)
  | 0, Y, t, _ => by rw [ways_zero]; split_ifs <;> simp
  | k + 1, Y, t, h => by
    rw [ways_add]
    refine (sum_le_card_nsmul _ _ (2 ^ 127 * 2 ^ (136 * k)) fun s hs => Nat.mul_le_mul
      ((Nat.sub_le ..).trans (edge_le (by have := mem_range.1 hs; omega))) (by
        split_ifs; exacts [ways_le k _ _ le_rfl, Nat.zero_le _])).trans ?_
    rw [card_range, smul_eq_mul, ← mul_assoc, Nat.mul_succ, pow_add, mul_comm (2 ^ (136 * k))]
    exact Nat.mul_le_mul_right _ (by omega)

theorem ways_congr {u' : ℕ → ℕ} : ∀ {k : ℕ}, (∀ i < k, u i = u' i) → ways u k = ways u' k
  | 0, _ => by funext Y t; rw [ways_zero, ways_zero]
  | k + 1, h => by funext Y t; rw [ways_add, ways_add, ways_congr fun i e => h i (by omega), h k (by omega)]
theorem walk_congr {H : ℕ → ℕ → ℕ → ℕ} : ∀ (k Y : ℕ), (∀ i ≤ k, ways u i = H i) → walk (nextWord u) (nextSum u) k (k, Y) =
    walk (fun z => (choice (H z.1 z.2) 0 312 9).bind wordLaw) (nextSum u) k (k, Y)
  | 0, _, _ => rfl
  | k + 1, Y, h => by
    rw [walk, walk, nextWord, h _ le_rfl]
    exact congrArg _ (funext fun b => congrArg (· >>= _) (walk_congr k _ fun i e => h i (by omega)))

def rowsOf {M L : ℕ} (a : Fin M → Fin L → ℕ) (n : ℕ) : ℕ := if h : n / L < M ∧ L - 1 - n % L < L then a ⟨_, h.1⟩ ⟨_, h.2⟩ else 0
variable (u) in
def strLaw (L M : ℕ) (Y : ℕ → ℕ) : PMF Stream := (each M fun i => walk (nextWord u) (nextSum u) L (L, Y i)).bind fun a =>
  (unif Stream).map (lay 16 (M * L) (rowsOf a))
theorem row_at {M L n : ℕ} (h : n < M * L) : n / L < M ∧ L - 1 - n % L < L :=
  have : L ≠ 0 := fun z => by simp [z] at h
  ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), by omega⟩
theorem flat_str {L M : ℕ} {Y : ℕ → ℕ} (hw : 16 * (M * L) ≤ 2 ^ 25) (h : ∀ i < M, ways u L (Y i) 312 ≠ 0) :
    ∃ c, Flat (strLaw u L M Y) (fun s => ∀ i < M, ∑ j ∈ range L, u j * lev (cls (word 16 s (i * L + j))) = Y i) c := by
  have lt (i : Fin M) (j : Fin L) : i.val * L + (L - 1 - j) < M * L := by
    have := place (w := L) i.isLt (show L - 1 - j < L by omega); rwa [mul_comm L, mul_comm L] at this
  obtain ⟨c, e⟩ := flat_lay (flat_each M _ _ _ fun i => flat_walk (h i i.isLt)) hw rowsOf (fun f i j => f (i * L + (L - 1 - j)))
    (fun f g e => funext₂ fun i j => e _ (lt i j)) (fun f n hn => by
      have := Nat.mod_lt n (show 0 < L by have := (row_at hn).2; omega)
      rw [rowsOf, dif_pos (row_at hn)]
      exact congrArg f (by have := Nat.div_add_mod' n L; simp only; omega))
    (fun a => funext₂ fun i j => by
      have := j.isLt
      have l : L - 1 - j < L := by omega
      rw [rowsOf, dif_pos (row_at (lt i j))]
      exact congrArg₂ a (Fin.ext (by simp [mul_comm i.val, Nat.mul_add_div (show L > 0 by omega), Nat.div_eq_of_lt l]))
        (Fin.ext (by simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l]; omega)))
    fun a t n hn => by rw [rowsOf, dif_pos (row_at hn)]; exact ((t _).1 _).trans_le (by norm_num)
  have r (s : Stream) (i : ℕ) := sum_range_reflect (fun j => u j * lev (cls (word 16 s (i * L + j)))) L
  refine ⟨c, e.congr fun s => ⟨fun g i hi => ?_, fun g i => ⟨fun j => (word_lt s _).trans_le (by norm_num), ?_⟩⟩⟩
  · rw [← r, sum_range]; exact (g ⟨i, hi⟩).2
  · have := g i i.isLt; rwa [← r, sum_range] at this
end MoulinMajority.Counted.Programs.Back
