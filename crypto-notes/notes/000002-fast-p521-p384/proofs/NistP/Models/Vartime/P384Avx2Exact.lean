import NistP.Models.Vartime.P384Avx2Tables
import NistP.Models.Vartime.TeethSums

/-!
# P-384 on four lanes of doubles, variable time: when `[a] G + [b] P` gives `Z = 0`

The model gives `Z = 0` only if one of its additions meets equal or opposite points. Sums within the multiples of one point
never do. Each of the others is a relation `u G + v P = 0` whose integers are sums of powers of two with the signs that `a` and `b` give.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime.P384Avx2
open NistP.Formulas NistP.Sched NistP.Models.P384Avx2 Finset
open NistP.Models.P384Avx512f (nth pick jac_one_aff small_ne)

theorem levelFrame_ne {m : ℕ} {f : P384.F} {a b : ℕ → ℕ → P384.F × P384.F} (hf : f ≠ 0)
    (h : ∀ i < m, ∀ l < 4, ∃ (A B : P384.Point) (g : P384.F),
      Rep.jac A (a i l).1 (a i l).2 g ∧ Rep.jac B (b i l).1 (b i l).2 g ∧ Unlike A B) : levelFrame m f a b ≠ 0 := by
  have lane : ∀ l < 4, laneProd m a b l ≠ 0 := fun l hl => prod_ne_zero_iff.2 fun i hi => by
    obtain ⟨A, B, g, hA, hB, n⟩ := h i (mem_range.1 hi) l hl
    exact (Over.sub_ne_zero_iff hA.over.2 hB.over.1 hA.over.1).2
      ⟨sub_ne_zero.2 n.1.symm, fun e => n.2 (eq_neg_of_add_eq_zero_right e)⟩
  exact mul_ne_zero hf (mul_ne_zero two_ne384 (mul_ne_zero (mul_ne_zero (mul_ne_zero (lane 0 (by omega)) (lane 1 (by omega)))
    (lane 2 (by omega))) (lane 3 (by omega))))

theorem secondFrame_ne {E G : ℕ → ℕ → P384.Point} {e g : ℕ → ℕ → P384.F × P384.F} {f : P384.F}
    (hE : ∀ j < 4, ∀ c, Rep.jac (E j c) (e j c).1 (e j c).2 f) (hG : ∀ h < 2, ∀ c, Rep.jac (G h c) (g h c).1 (g h c).2 1)
    (n : ∀ c < 24, Unlike (E 0 c) (E 1 c) ∧ Unlike (E 2 c) (E 3 c) ∧ Unlike (E 0 c + E 1 c) (E 2 c + E 3 c) ∧
      Unlike (G 0 c) (G 1 c)) : secondFrame e g f ≠ 0 := by
  have first : levelFrame 12 f (firstA e) (firstB e) ≠ 0 := levelFrame_ne (hE 0 (by omega) 0).over.2 fun r hr l hl =>
    ⟨_, _, f, hE (l / 2 * 2) (by omega) _, hE (l / 2 * 2 + 1) (by omega) _, by
      have := n (2 * r + l % 2) (by omega)
      obtain e | e : l / 2 * 2 = 0 ∨ l / 2 * 2 = 2 := by omega
      · rw [e]; exact this.1
      · rw [e]; exact this.2.1⟩
  have one := fun r l hr hl => level_exact (m := 12) (plain := 0) (a := firstA e) (b := firstB e) (i := r) (l := l)
    first hr hl (hE _ (by omega) _) (hE _ (by omega) _)
  refine levelFrame_ne first fun i hi l hl => ?_
  by_cases h6 : i < 6
  · simp only [secondA, secondB, h6, ite_true]
    exact ⟨_, _, 1, hG 0 (by omega) _, hG 1 (by omega) _, (n _ (by omega)).2.2.2⟩
  · simp only [secondA, secondB, h6, ite_false]
    have p₁ := one (2 * (i - 6) + l / 2) (l % 2) (by omega) (by omega)
    have p₂ := one (2 * (i - 6) + l / 2) (2 + l % 2) (by omega) (by omega)
    rw [show l % 2 / 2 * 2 = 0 by omega, show 2 * (2 * (i - 6) + l / 2) + l % 2 % 2 = 4 * (i - 6) + l by omega] at p₁
    rw [show (2 + l % 2) / 2 * 2 = 2 by omega,
      show 2 * (2 * (i - 6) + l / 2) + (2 + l % 2) % 2 = 4 * (i - 6) + l by omega] at p₂
    exact ⟨_, _, _, p₁, p₂, (n _ (by omega)).2.2.1⟩

theorem column_ne {E G : ℕ → ℕ → P384.Point} {e g : ℕ → ℕ → P384.F × P384.F} {f : P384.F}
    (hE : ∀ j < 4, ∀ c, Rep.jac (E j c) (e j c).1 (e j c).2 f) (hG : ∀ h < 2, ∀ c, Rep.jac (G h c) (g h c).1 (g h c).2 1)
    (hf : secondFrame e g f ≠ 0) {c : ℕ} (hc : c < 24) (k : Unlike (E 0 c + E 1 c + (E 2 c + E 3 c)) (G 0 c + G 1 c)) :
    ∃ x n h, columnOf (second e g f) c = [x, n, h, 1] ∧
      Rep.jacN (E 0 c + E 1 c + (E 2 c + E 3 c) + (G 0 c + G 1 c)) x n (h * secondFrame e g f) := by
  obtain ⟨x, n, h, ε⟩ := sum_over_difference.shape (𝔽 := P384.F) _ _ _ _
  exact ⟨x, n, h, congrArg (· ++ [1]) ε, sum_over_difference.correct two_ne384 three_ne384
    (second_exact hE hG hf hc).1 (second_exact hE hG hf hc).2 ε k.1 k.2⟩

theorem horner_ne {col : ℕ → List P384.F} {f : P384.F} {C S : ℕ → P384.Point}
    (hc : ∀ c < 24, ∃ x n h, col c = [x, n, h, 1] ∧ Rep.jacN (C c) x n (h * f)) (h0 : S 0 = C 23)
    (hS : ∀ i, S (i + 1) = (4 : ℤ) • S i + C (22 - i))
    (hn : ∀ i < 23, Unlike ((2 : ℤ) • S i) (C (22 - i)) ∧ (4 : ℤ) • S i + C (22 - i) ≠ 0) :
    nth (finish false (horner col f 23) f) 2 ≠ 0 := by
  have all : ∀ i ≤ 23, ∃ a1 a2 p K X Z d, horner col f i = [a1, a2, p, K, X, Z, d, d ^ 2] ∧
      d = (col (22 - i)).getD 2 0 ∧ Rep.jacL (S i) X (a1 - a2) (Z * f) ((a1 - a2) * K + p) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨x, n, h, e, r⟩ := hc 23 (by omega)
      obtain ⟨x', n', h', e', -⟩ := hc 22 (by omega)
      obtain ⟨a1, a2, p, K, X, Z, d, dd, ε⟩ := lanes_horner_start.shape x n h 1 x' n' h' 1 f
      obtain ⟨k, rfl, rfl⟩ := lanes_horner_start.correct two_ne384 three_ne384 (by rw [one_mul]; exact r) ε
      exact fun _ => ⟨_, _, _, _, _, _, _, by rw [horner, e, e']; exact ε, by rw [e', one_mul]; rfl, h0 ▸ k⟩
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2, p, K, X, Z, d, e, hd, r⟩ := ih (by omega)
      obtain ⟨x, n, h, ec, rc⟩ := hc (22 - i) (by omega)
      obtain ⟨x', n', h', ec', -⟩ := hc (21 - i) (by omega)
      obtain rfl : d = h := by rw [hd, ec]; rfl
      obtain ⟨a1', a2', p', K', X', Z', d', dd', ε⟩ := lanes_horner_step.shape a1 a2 p K X Z d (d ^ 2) x n d 1 x' n' h' 1
      obtain ⟨k, rfl, rfl⟩ := lanes_horner_step.correct two_ne384 three_ne384 r rc rfl ε (small_ne r.over.1.ne_zero 2)
        (hn i hi).1.1 (hn i hi).1.2 (hn i hi).2
      exact ⟨_, _, _, _, _, _, _, by rw [horner, e, ec, ec']; exact ε,
        by rw [show 22 - (i + 1) = 21 - i by omega, ec', one_mul]; rfl, hS i ▸ k⟩
  obtain ⟨a1, a2, p, K, X, Z, d, e, -, r⟩ := all 23 le_rfl
  obtain ⟨X', N', Z', ε⟩ := lanes_horner_end.shape a1 a2 p K X Z d (d ^ 2) f
  rw [Models.P384Avx2.finish, e, show lanes_horner_end.prog.eval ([a1, a2, p, K, X, Z, d, d ^ 2] ++ [f]) = _ from ε]
  exact mul_ne_zero two_ne384 (lanes_horner_end.correct two_ne384 three_ne384 r ε).over.2

namespace Exact

def digitP (j c : ℕ) : List Tooth := lowP j c ++ [topP j c]

def digitG (h c : ℕ) : List Tooth := lowG h c ++ [topG h c]

def teethP (c : ℕ) : List Tooth := digitP 0 c ++ digitP 1 c ++ (digitP 2 c ++ digitP 3 c)

def teethG (c : ℕ) : List Tooth := digitG 0 c ++ digitG 1 c

/-- The multiples of `G` and of `P` in column `c`. -/
def column (a b c : ℕ) : ℤ × ℤ := (val (oddSigns a) (teethG c), val (oddSigns b) (teethP c))

/-- The same for the sum after `i` steps of Horner's rule. -/
def sofar (a b i : ℕ) : ℤ × ℤ := (val (oddSigns a) (gathered 2 24 teethG i), val (oddSigns b) (gathered 2 24 teethP i))

/-- The two parts of a column are opposite or equal; in a step `4 R + B`, `2 R = ±B` or the sum is infinity. -/
def rels (a b : ℕ) : List (ℤ × ℤ) :=
  (List.range 24).flatMap (fun c => [column a b c, (-(column a b c).1, (column a b c).2)]) ++
  (List.range 23).flatMap fun i => [(2 : ℤ) • sofar a b i - column a b (22 - i), (2 : ℤ) • sofar a b i + column a b (22 - i),
    (4 : ℤ) • sofar a b i + column a b (22 - i)]

theorem rels_length (a b : ℕ) : (rels a b).length = 117 := by simp [rels, List.length_flatMap]

private theorem within : ∀ c < 24, (safe (digitP 0 c) (digitP 1 c) && safe (digitP 2 c) (digitP 3 c) &&
    safe (digitP 0 c ++ digitP 1 c) (digitP 2 c ++ digitP 3 c) && safe (digitG 0 c) (digitG 1 c)) = true := by
  decide +kernel

variable {P : P384.Point} {gt : ℕ → ℕ → P384.F × P384.F} {a b : ℕ}

/-- STATUS: P-384 on four lanes of doubles, variable time: from right tables, the model gives `Z = 0` only if one of the 117 relations
of `rels a b` holds between `G` and `P`. -/
theorem mul2FromTables_undecided (hP : P ≠ 0) {T : List P384.F} (hT : TablesOk P T) (hG : SumsOk gt)
    (hz : nth (mul2FromTables T gt a b) 2 = 0) : ∃ r ∈ rels a b, r.1 • P384.G + r.2 • P = 0 := by
  by_contra hn
  replace hn : ∀ r ∈ rels a b, r.1 • P384.G + r.2 • P ≠ 0 := fun r m e => hn ⟨r, m, e⟩
  have same : ∀ j < 4, tableOf (lowP j 0) (topP j 0) = p384_avx2_mul.tables.getD j default := by decide +kernel
  have hE : ∀ j < 4, ∀ c, Rep.jac (val (oddSigns b) (digitP j c) • P) _ _ (T.getD 64 0) := fun j hj c =>
    pick_val (tab := fun i => (T.getD (16 * j + 2 * i) 0, T.getD (16 * j + 2 * i + 1) 0)) _ fun i hi => by
      rw [show tableOf (lowP j c) (topP j c) = tableOf (lowP j 0) (topP j 0) from rfl, same j hj]
      exact hT j hj i hi
  have hH : ∀ h < 2, ∀ c, Rep.jac (val (oddSigns a) (digitG h c) • P384.G) _ _ 1 := fun h hh c =>
    pick_val (tab := gt h) _ fun i hi => jac_one_aff.2 ⟨_, _, hG h hh i hi, rfl, rfl⟩
  have one : ∀ Q : P384.Point, Q = sgn false • Q := fun Q => (one_smul _ Q).symm
  have fr := secondFrame_ne hE hH fun c hc => by
    have w := within c hc
    simp only [Bool.and_eq_true] at w
    exact ⟨unlike_same hP w.1.1.1 _ false (one _) (one _), unlike_same hP w.1.1.2 _ false (one _) (one _),
      unlike_same hP w.1.2 (oddSigns b) false (by rw [val_append, add_zsmul]; exact one _) (by rw [val_append, add_zsmul]; exact one _),
      unlike_same P384.G_ne_zero w.2 _ false (one _) (one _)⟩
  refine horner_ne (C := fun c => (column a b c).1 • P384.G + (column a b c).2 • P)
    (S := fun i => (sofar a b i).1 • P384.G + (sofar a b i).2 • P) (fun c hc => ?_) rfl (fun i => ?_) (fun i hi => ?_) hz
  · have m := fun r k => hn r (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, k⟩))
    obtain ⟨x, n, h, e, r⟩ := column_ne hE hH fr hc (.of
      (fun e => m _ (.tail _ (.head _)) (by rw [← e]; simp only [column, teethP, teethG, val_append]; module))
      fun e => m _ (.head _) (by rw [← e]; simp only [column, teethP, teethG, val_append]; module))
    refine ⟨x, n, h, e, ?_⟩
    convert r using 1
    simp only [column, teethP, teethG, val_append]; module
  · simp only [sofar, column, val_gathered, Nat.reduceSub]; module
  · have m := fun r k => hn r (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, k⟩))
    refine ⟨.of (fun e => m _ (.head _) ?_) fun e => m _ (.tail _ (.head _)) ?_, fun e => m _ (.tail _ (.tail _ (.head _))) ?_⟩ <;>
      (rw [← e]; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; module)

/-- STATUS: P-384 on four lanes of doubles, variable time: for a point of the curve and the stored tables, the model of
`[a] G + [b] P` gives `Z = 0` only if one of the relations of `rels a b` holds. -/
theorem coreMul2_undecided {x y : P384.F} (hP : IsAff P x y)
    (hz : nth (coreMul2 (entryAt (doubleTables mul2Words 2)) a b x y) 2 = 0) :
    ∃ r ∈ rels a b, r.1 • P384.G + r.2 • P = 0 := by
  refine mul2FromTables_undecided hP.ne_zero (tables_spec hP.ne_zero
    (plane_spec hP rfl (m := 336) fun i _ => Function.iterate_succ_apply' _ i _)) (fun h hh i hi => ?_) hz
  have := holds_of_areCombs P384.G_isAff mul2_check h hh i
  interval_cases h <;> exact this hi

private theorem mixed : (∀ c < 24, safe (teethP c) [] = true) ∧
    (∀ i < 23, safe (shift 1 (gathered 2 24 teethP i)) (teethP (22 - i)) = true) ∧
    (∀ i < 22, safe (shift 2 (gathered 2 24 teethP i)) (teethP (22 - i)) = true) ∧
    (gathered 2 24 teethP 23).Perm (places 384) := by decide +kernel

/-- STATUS: P-384 on four lanes of doubles: for `0 < b < n`, in no relation of `rels a b` is the multiple of `P` zero modulo `n`. -/
theorem rels_ne (h0 : b ≠ 0) (hb : b < P384.n) : ∀ r ∈ rels a b, ¬ (P384.n : ℤ) ∣ r.2 := by
  simp only [rels, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, sofar, column]
  refine ⟨fun c hc => ?_, fun i hi => ⟨?_, ?_, ?_⟩⟩
  · simpa [val] using safe_not_dvd (mixed.1 c hc) (oddSigns b) 0 (.inl rfl)
  · simpa [val_shift, sub_eq_add_neg] using safe_not_dvd (mixed.2.1 i hi) (oddSigns b) (oddSigns b) (.inr rfl)
  · simpa [val_shift] using safe_not_dvd (mixed.2.1 i hi) (oddSigns b) (oddSigns b) (.inl rfl)
  · by_cases h22 : i = 22
    · subst h22
      rw [show (4 : ℤ) = 2 ^ 2 from rfl, ← val_gathered _ 2 24, val_perm _ mixed.2.2.2, ← P384.zsmul_eq_zero_iff P384.G_ne_zero,
        oddSigns_val P384.G_ne_zero (hb.trans (by decide +kernel)), ← natCast_zsmul, P384.zsmul_eq_zero_iff P384.G_ne_zero,
        Int.natCast_dvd_natCast]
      exact fun d => h0 (Nat.eq_zero_of_dvd_of_lt d hb)
    · simpa [val_shift] using safe_not_dvd (mixed.2.2.1 i (by omega)) (oddSigns b) (oddSigns b) (.inl rfl)

end Exact
end NistP.Models.Vartime.P384Avx2
