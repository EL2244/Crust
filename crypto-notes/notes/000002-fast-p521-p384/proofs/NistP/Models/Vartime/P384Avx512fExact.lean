import NistP.Models.Vartime.P384Avx512fTables
import NistP.Models.Vartime.TeethSums

/-!
# P-384 in eight lanes of doubles, variable time: when `[a] G + [b] P` gives `Z = 0`

The model gives `Z = 0` only if one of its additions meets equal or opposite points. Sums within the multiples of one point
never do. Each of the others is a relation `u G + v P = 0` whose integers are sums of powers of two with the signs that `a` and `b` give.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.P384Avx512f
open NistP.Formulas NistP.Sched NistP.Models.Vartime

theorem twelve_ne {E G : ℕ → P384.Point} {e g : ℕ → P384.F × P384.F} {f : P384.F}
    (hE : ∀ j < 8, Rep.jac (E j) (e j).1 (e j).2 f) (hG : ∀ q < 4, Rep.aff (G q) (g q).1 (g q).2) (c : ℕ)
    (n : Unlike (E 0) (E 1) ∧ Unlike (E 2) (E 3) ∧ Unlike (E 4) (E 5) ∧ Unlike (E 6) (E 7) ∧ Unlike (G 0) (G 1) ∧ Unlike (G 2) (G 3) ∧
      Unlike (E 0 + E 1) (E 2 + E 3) ∧ Unlike (E 4 + E 5) (E 6 + E 7))
    (one : c < 8 → Unlike (G 0 + G 1) (G 2 + G 3) ∧ Unlike (E 0 + E 1 + E 2 + E 3) (E 4 + E 5 + E 6 + E 7) ∧
      Unlike (E 0 + E 1 + E 2 + E 3 + E 4 + E 5 + E 6 + E 7) (G 0 + G 1 + G 2 + G 3))
    (two : ¬ c < 8 → Unlike (E 0 + E 1 + E 2 + E 3) (G 0 + G 1) ∧ Unlike (E 4 + E 5 + E 6 + E 7) (G 2 + G 3) ∧
      Unlike (E 0 + E 1 + E 2 + E 3 + G 0 + G 1) (E 4 + E 5 + E 6 + E 7 + G 2 + G 3)) :
    ∃ x y z, (if c < 8 then column_12_one_lane.prog else column_12_two_lanes.prog).eval
        (f :: eightArgs e ++ pairArgs (g 0) (g 1) ++ pairArgs (g 2) (g 3)) = [x, y, z] ∧
      Rep.jac (E 0 + E 1 + E 2 + E 3 + E 4 + E 5 + E 6 + E 7 + (G 0 + G 1 + G 2 + G 3)) x y (z * 8) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := n
  split
  · obtain ⟨n8, n9, n10⟩ := one ‹_›
    obtain ⟨x, y, z, ε⟩ := column_12_one_lane.shape f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨x, y, z, ε, ?_⟩
    have := column_12_one_lane.correct two_ne384 three_ne384
      (hE 0 (by omega)) (hE 1 (by omega)) (hE 2 (by omega)) (hE 3 (by omega)) (hE 4 (by omega)) (hE 5 (by omega)) (hE 6 (by omega))
      (hE 7 (by omega)) (hG 0 (by omega)) (hG 1 (by omega)) (hG 2 (by omega)) (hG 3 (by omega))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε
      n0.1 n0.2 n1.1 n1.2 n2.1 n2.2 n3.1 n3.2 n4.1 n4.2 n5.1 n5.2 n6.1 (fun e => n6.2 (e.trans (by abel))) n7.1
      (fun e => n7.2 (e.trans (by abel))) n8.1 (fun e => n8.2 (e.trans (by abel))) n9.1 (fun e => n9.2 (e.trans (by abel))) n10.1
      fun e => n10.2 (e.trans (by abel))
    rw [mul_comm z]; convert this using 1; abel
  · obtain ⟨n8, n9, n10⟩ := two ‹_›
    obtain ⟨x, y, z, ε⟩ := column_12_two_lanes.shape f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨x, y, z, ε, ?_⟩
    have := column_12_two_lanes.correct two_ne384 three_ne384
      (hE 0 (by omega)) (hE 1 (by omega)) (hE 2 (by omega)) (hE 3 (by omega)) (hE 4 (by omega)) (hE 5 (by omega)) (hE 6 (by omega))
      (hE 7 (by omega)) (hG 0 (by omega)) (hG 1 (by omega)) (hG 2 (by omega)) (hG 3 (by omega))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε
      n0.1 n0.2 n1.1 n1.2 n2.1 n2.2 n3.1 n3.2 n4.1 n4.2 n5.1 n5.2 n6.1 (fun e => n6.2 (e.trans (by abel))) n7.1
      (fun e => n7.2 (e.trans (by abel))) n8.1 (fun e => n8.2 (e.trans (by abel))) n9.1 (fun e => n9.2 (e.trans (by abel))) n10.1
      fun e => n10.2 (e.trans (by abel))
    rw [mul_comm z]; convert this using 1; abel

/-- A window: four doublings and the addition of a column, with `Z ≠ 0` where nothing is exceptional. -/
theorem window_ne {a b X N L H C x y z w : P384.F} {A B : Pt a b} (hA : Rep.jacL A X N (H * C) L) (hB : Rep.jac B x y z)
    (h4 : (4 : ℤ) • A ≠ 0) (h16 : (16 : ℤ) • A ≠ 0) (n : Unlike ((16 : ℤ) • A) B) :
    ∃ X' N' L' H' C', window [X, N, L, H, C] (2 * z * w) [x, y, z] = [X', N', L', H', C' * w] ∧
      Rep.jacL ((16 : ℤ) • A + B) X' N' (H' * C') L' := by
  obtain ⟨X₁, N₁, L₁, Z₁, ε₁⟩ := double_twice_open.shape X N L H C
  obtain ⟨X₂, N₂, Z₂, ε₂⟩ := double_twice_last.shape X₁ N₁ L₁ Z₁
  obtain ⟨X', N', L', H', C', ε₃⟩ := add_tangent_open.shape X₂ N₂ Z₂ (2 * z * w) (2 * y) z x
  have e : (4 : ℤ) • (4 : ℤ) • A = (16 : ℤ) • A := by module
  have h₁ := double_twice_open.correct two_ne384 three_ne384 hA ε₁ h4
  have h₂ := double_twice_last.correct two_ne384 three_ne384 h₁ ε₂ (by rw [e]; exact h16)
  rw [e] at h₂
  obtain ⟨h₃, hc⟩ := add_tangent_open.correct two_ne384 three_ne384 h₂ (hB.over.1.jacN hB.over.2) rfl ε₃ n.1 n.2
  refine ⟨X', N', L', H', 2 * z * Z₂, ?_, h₃⟩
  rw [window, ε₁, ε₂, twice_eq, ← hc]
  exact ε₃

/-- Horner's rule over twelve columns, with `Z ≠ 0` where no window is exceptional. -/
theorem horner_ne {col : ℕ → List P384.F} {g : P384.F} (hg : g ≠ 0) {C A : ℕ → P384.Point}
    (hc : ∀ c < 12, ∃ x y z, col c = [x, y, z] ∧ Rep.jac (C c) x y (z * g)) (h0 : A 0 = C 11)
    (hA : ∀ i, A (i + 1) = (16 : ℤ) • A i + C (10 - i))
    (hn : ∀ i < 11, Unlike ((16 : ℤ) • A i) (C (10 - i))) :
    ∃ X N L H Z, horner col g 11 = [X, N, L, H, Z * g] ∧ H * Z ≠ 0 := by
  have all : ∀ i ≤ 11, ∃ X N L H Z, horner col g i = [X, N, L, H, Z * if i = 11 then g else 1] ∧
      Rep.jacL (frameHom hg (A i)) X N (H * Z) L := by
    intro i
    induction i with
    | zero =>
      obtain ⟨x, y, z, e, h⟩ := hc 11 (by omega)
      refine fun _ => ⟨x, 2 * y, tangent g [x, y, z], 1, z, ?_, ?_⟩
      · simp only [horner, e, twice_eq, Int.cast_one]; simp [nth]
      · rw [one_mul]; exact (jacL_frameHom_iff hg).2 (h0 ▸ tangent_jacL h)
    | succ i ih =>
      intro hi
      obtain ⟨X, N, L, H, Z, e, h⟩ := ih (by omega)
      obtain ⟨x, y, z, ec, hcol⟩ := hc (10 - i) (by omega)
      have hA0 : A i ≠ 0 := fun e0 => h.over.1.ne_zero (by rw [e0, map_zero])
      have sm : ∀ m : ℤ, 0 < m ∧ m < 100 → m • frameHom hg (A i) ≠ 0 := fun m hm => by
        rw [← map_zsmul, Ne, frameHom_eq_zero]; exact small_ne hA0 m hm
      obtain ⟨X', N', L', H', Z', ew, hw⟩ := window_ne (w := if i + 1 = 11 then g else 1) h
        ((jac_frameHom_iff hg).2 hcol) (sm 4 (by norm_num)) (sm 16 (by norm_num))
        (map_zsmul (frameHom hg) _ _ ▸ (hn i hi).map (frameHom_eq_zero hg))
      refine ⟨X', N', L', H', Z', ?_, ?_⟩
      · rw [horner, e, ec, ite_eq_right (by omega), mul_one, ← ew, twice_eq]
        by_cases h10 : i = 10 <;> simp [h10, nth]
      · rw [hA, map_add, map_zsmul]; exact hw
  obtain ⟨X, N, L, H, Z, e, h⟩ := all 11 le_rfl
  obtain ⟨_, _, _, hz, -⟩ := h
  exact ⟨X, N, L, H, Z, by rw [e, if_pos rfl], hz⟩

namespace Exact

def digitP (j c : ℕ) : List Tooth := lowP j c ++ [topP j c]

def digitG (q c : ℕ) : List Tooth := lowG q c ++ [topG q c]

/-- Four digits of `b`, and two entries for `a`: the lower (`h = 0`) or the upper half of column `c`. -/
def halfP (h c : ℕ) : List Tooth := digitP (4 * h) c ++ digitP (4 * h + 1) c ++ digitP (4 * h + 2) c ++ digitP (4 * h + 3) c

def halfG (h c : ℕ) : List Tooth := digitG (2 * h) c ++ digitG (2 * h + 1) c

/-- The multiples of `G / 2` and of `P` that the teeth `g` and `p` give. -/
def pair (a b : ℕ) (g p : List Tooth) : ℤ × ℤ := (val (halfSigns a) g, sgn (oddScalar b).2 * val (mulSigns b) p)

def column (a b c : ℕ) : ℤ × ℤ := pair a b (teethG c) (teethP c)

def half (a b h c : ℕ) : ℤ × ℤ := pair a b (halfG h c) (halfP h c)

/-- The sum after `i` windows. -/
def sofar (a b i : ℕ) : ℤ × ℤ := pair a b (gathered 4 12 teethG i) (gathered 4 12 teethP i)

def flip (r : ℤ × ℤ) : ℤ × ℤ := (-r.1, r.2)

/-- Relations between `G / 2` and `P`: two parts of a column are opposite or equal, or `16 A` and the next column are. -/
def relsHalf (a b : ℕ) : List (ℤ × ℤ) :=
  (List.range 12).flatMap (fun c => if c < 8 then [column a b c, flip (column a b c)] else
    [half a b 0 c, flip (half a b 0 c), half a b 1 c, flip (half a b 1 c), half a b 0 c - half a b 1 c, column a b c]) ++
  (List.range 11).flatMap fun i => [(16 : ℤ) • sofar a b i - column a b (10 - i), (16 : ℤ) • sofar a b i + column a b (10 - i)]

/-- The same, doubled, between `G` and `P`. -/
def rels (a b : ℕ) : List (ℤ × ℤ) := (relsHalf a b).map fun r => (r.1, 2 * r.2)

theorem rels_length (a b : ℕ) : (rels a b).length = 62 := by
  simp [rels, relsHalf, List.length_flatMap, List.range_succ]

private theorem within : ∀ c < 12, (safe (digitP 0 c) (digitP 1 c) && safe (digitP 2 c) (digitP 3 c) &&
    safe (digitP 4 c) (digitP 5 c) && safe (digitP 6 c) (digitP 7 c) && safe (digitG 0 c) (digitG 1 c) &&
    safe (digitG 2 c) (digitG 3 c) && safe (digitP 0 c ++ digitP 1 c) (digitP 2 c ++ digitP 3 c) &&
    safe (digitP 4 c ++ digitP 5 c) (digitP 6 c ++ digitP 7 c) && safe (halfG 0 c) (halfG 1 c) &&
    safe (halfP 0 c) (halfP 1 c)) = true := by decide +kernel

theorem teeth_eq (c : ℕ) : teethP c = halfP 0 c ++ halfP 1 c ∧ teethG c = halfG 0 c ++ halfG 1 c := ⟨rfl, rfl⟩

variable {P H : P384.Point} {tbl : ℕ → List P384.F} {f hf : P384.F} {tab : ℕ → ℕ → P384.F × P384.F} {a b : ℕ}

private theorem column_ne (hP : P ≠ 0) (hH : H ≠ 0) (hT : TablesOk P tbl f) (hG : SumsOk H tab) {c : ℕ} (hc : c < 12)
    (hn : ∀ r ∈ relsHalf a b, r.1 • H + r.2 • P ≠ 0) :
    ∃ x y z, columnG tbl f tab a b c = [x, y, z] ∧ Rep.jac ((column a b c).1 • H + (column a b c).2 • P) x y (z * 8) := by
  have m := fun r k => hn r (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, k⟩))
  have w := within c hc
  simp only [Bool.and_eq_true, and_assoc] at w
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := w
  have one : ∀ Q : P384.Point, Q = sgn false • Q := fun Q => (one_smul _ Q).symm
  obtain ⟨x, y, z, e, h⟩ := twelve_ne (f := f) (E := fun j => sgn (oddScalar b).2 • val (mulSigns b) (digitP j c) • P)
    (G := fun q => val (halfSigns a) (digitG q c) • H)
    (fun j hj => negIf_jac (pick_val
      (tab := fun i => (nth (tbl (pointLane j)) (2 * i), nth (tbl (pointLane j)) (2 * i + 1))) _ fun i hi => by
        rw [show tableOf (lowP j c) (topP j c) = tableOf (lowP j 0) (topP j 0) from rfl, entryP_eq j hj i hi, mul_smul]
        exact hT _ (by unfold pointLane; omega) i hi) _)
    (fun q hq => jac_one_aff.1 (pick_val _ fun i hi => jac_one_aff.2 ⟨_, _, hG q hq i hi, rfl, rfl⟩)) c
    ⟨unlike_same hP w0 _ _ rfl rfl, unlike_same hP w1 _ _ rfl rfl, unlike_same hP w2 _ _ rfl rfl, unlike_same hP w3 _ _ rfl rfl,
      unlike_same hH w4 _ false (one _) (one _), unlike_same hH w5 _ false (one _) (one _),
      unlike_same hP w6 (mulSigns b) (oddScalar b).2 (by simp only [val_append]; module) (by simp only [val_append]; module),
      unlike_same hP w7 (mulSigns b) (oddScalar b).2 (by simp only [val_append]; module) (by simp only [val_append]; module)⟩
    (fun h8 => by
      rw [if_pos h8] at m
      refine ⟨unlike_same hH w8 (halfSigns a) false ?_ ?_, unlike_same hP w9 (mulSigns b) (oddScalar b).2 ?_ ?_,
        .of (fun e => m _ (.tail _ (.head _)) ?_) fun e => m _ (.head _) ?_⟩
      iterate 2 rw [← one, halfG, val_append, add_zsmul]
      iterate 2 simp only [halfP, val_append]; module
      all_goals rw [← e]; simp only [flip, column, pair, teeth_eq, halfP, halfG, val_append]; module)
    (fun h8 => by
      rw [if_neg h8] at m
      refine ⟨.of (fun e => m _ (.tail _ (.head _)) ?_) fun e => m _ (.head _) ?_,
        .of (fun e => m _ (.tail _ (.tail _ (.tail _ (.head _)))) ?_) fun e => m _ (.tail _ (.tail _ (.head _))) ?_,
        .of (fun e => m _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ?_)
          fun e => m _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ?_⟩
      all_goals
        rw [← e]
        simp only [flip, column, half, pair, teeth_eq, halfP, halfG, val_append, Prod.fst_sub, Prod.snd_sub]
        module)
  refine ⟨x, y, z, e, ?_⟩
  convert h using 1
  simp only [column, pair, teeth_eq, halfP, halfG, val_append]
  module

/-- STATUS: P-384 on eight lanes of doubles, variable time: from right tables, the model gives `Z = 0` only if one of the 62
relations of `relsHalf a b` holds between `P` and the point `H` whose multiples the constant tables hold. -/
theorem mul2FromTables_undecided (hP : P ≠ 0) (hH : H ≠ 0) (hT : TablesOk P tbl f) (hG : SumsOk H tab)
    (hz : nth (mul2FromTables hf tbl f tab a b) 2 = 0) : ∃ r ∈ relsHalf a b, r.1 • H + r.2 • P = 0 := by
  by_contra hn
  replace hn : ∀ r ∈ relsHalf a b, r.1 • H + r.2 • P ≠ 0 := fun r m e => hn ⟨r, m, e⟩
  have h8 : (8 : P384.F) ≠ 0 := by exact_mod_cast P384.natCast_ne_zero (m := 8) (by omega) (by norm_num)
  obtain ⟨X, N, L, Hh, Z, e, h⟩ := horner_ne h8 (fun c hc => column_ne hP hH hT hG hc hn)
    (A := fun i => (sofar a b i).1 • H + (sofar a b i).2 • P) rfl
    (fun i => by simp only [sofar, column, pair, val_gathered, Nat.reduceSub]; module) fun i hi => by
      have m := fun r k => hn r (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, k⟩))
      refine .of (fun e => m _ (.head _) ?_) fun e => m _ (.tail _ (.head _)) ?_ <;>
        (rw [← e]; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; module)
  rw [mul2FromTables, Int.cast_ofNat, e] at hz
  exact mul_ne_zero h h8 ((mul_assoc ..).trans hz)

/-- STATUS: P-384 on eight lanes of doubles, variable time: for a point of the curve and the stored tables, the model of
`[a] G + [b] P` gives `Z = 0` only if one of the relations of `rels a b` holds between `G` and `P`. -/
theorem coreMul2_undecided {x y : P384.F} (hP : IsAff P x y)
    (hz : nth (coreMul2 hf (entryAt (doubleTables sumsWords 4)) a b x y) 2 = 0) :
    ∃ r ∈ rels a b, r.1 • P384.G + r.2 • P = 0 := by
  obtain ⟨H, hH, h2⟩ := exists_halfG
  obtain ⟨r, m, e⟩ := mul2FromTables_undecided hP.ne_zero hH.ne_zero (tables_spec hP (follows_run x y)) (fun q hq i hi => by
    have := holds_of_areCombs hH sums_check q hq i
    interval_cases q <;> exact this hi) hz
  exact ⟨_, List.mem_map_of_mem m, by rw [← h2]; linear_combination (norm := module) (2 : ℤ) • e⟩

private theorem mixed : (∀ c < 12, (safe (teethP c) [] && safe (halfP 0 c) [] && safe (halfP 1 c) [] &&
      safe (halfP 0 c) (halfP 1 c)) = true) ∧
    (∀ i < 10, safe (shift 4 (gathered 4 12 teethP i)) (teethP (10 - i)) = true) ∧
    (gathered 4 12 teethP 11).Perm (places 384) := by decide +kernel

/-- The places of the lowest column. -/
private def mask : ℕ := ((List.range 8).map fun j => 15 * 2 ^ (48 * j)).sum

/-- Sixteen times the sum of the upper columns is the lowest column modulo `n` for at most one odd number up to `n`. -/
theorem last_window {k : ℕ} (ho : k % 2 = 1) (hk : k ≤ params384.n)
    (h : (P384.n : ℤ) ∣ (16 : ℤ) * val ((k + 2 ^ 384) >>> 1) (gathered 4 12 teethP 10) - val ((k + 2 ^ 384) >>> 1) (teethP 0)) :
    k = special := by
  have hn : params384.n < 2 ^ 384 := by decide +kernel
  have lt : (k + 2 ^ 384) >>> 1 < 2 ^ 384 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have e : (k + 2 ^ 384) >>> 1 * 2 + 1 = k + 2 ^ 384 := by rw [Nat.shiftRight_eq_div_pow]; omega
  generalize (k + 2 ^ 384) >>> 1 = x at *
  rw [← val_xor_off x mask (l := gathered 4 12 teethP 10) (by decide +kernel), sub_eq_add_neg,
    ← val_xor_on x mask (l := teethP 0) (by decide +kernel), show (16 : ℤ) = 2 ^ 4 from rfl, ← val_gathered _ 4 12,
    val_perm _ mixed.2.2, val_places (Nat.xor_lt_two_pow lt (by decide +kernel))] at h
  have back : x = (x ^^^ mask) ^^^ mask := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have ly : x ^^^ mask < 2 ^ 384 := Nat.xor_lt_two_pow lt (by decide +kernel)
  generalize x ^^^ mask = y at *
  obtain ⟨t, ht⟩ := h
  have v : ((2 ^ 384 - 1 + params384.n) / 2 ^^^ mask) * 2 + 1 = special + 2 ^ 384 ∧
    ((2 ^ 384 - 1 - params384.n) / 2 ^^^ mask) * 2 + 1 < 2 ^ 384 ∧ 2 ^ 384 < 2 * params384.n ∧ 2 ^ 384 % 2 = 0 := by decide +kernel
  rw [show ((2 : ℤ) ^ 384) = ((2 ^ 384 : ℕ) : ℤ) by push_cast, show P384.n = params384.n from rfl] at ht
  generalize 2 ^ 384 = M at *
  generalize params384.n = n at *
  have t1 : t < 2 := by by_contra; nlinarith [show (y : ℤ) < M by omega, show (M : ℤ) < 2 * n by omega]
  have t2 : -2 < t := by by_contra; nlinarith [show (0 : ℤ) ≤ y by omega, show (M : ℤ) < 2 * n by omega]
  have hy : y = (M - 1 + n) / 2 ∨ y = (M - 1 - n) / 2 := by interval_cases t <;> omega
  rcases hy with h | h <;> rw [← h, ← back] at v <;> omega

/-- STATUS: P-384 on eight lanes of doubles: for `b < n` other than `0`, `special` and `n - special`, in no relation of `rels a b` is the multiple of
`P` zero modulo `n`. -/
theorem rels_ne (h0 : b ∉ ({0, special, params384.n - special} : Finset ℕ)) (hb : b < P384.n) :
    ∀ r ∈ rels a b, ¬ (P384.n : ℤ) ∣ r.2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h0
  suffices h : ∀ r ∈ relsHalf a b, ∃ v, r.2 = sgn (oddScalar b).2 * v ∧ ¬ (P384.n : ℤ) ∣ v by
    intro r m d
    obtain ⟨q, mq, rfl⟩ := List.mem_map.1 m
    obtain ⟨v, e, k⟩ := h q mq
    exact ((Nat.prime_iff_prime_int.1 P384.n_prime).dvd_or_dvd d).elim (by decide +kernel) (e ▸ not_dvd_sgn _ k)
  have nil : ∀ {l}, safe l [] = true → ¬ (P384.n : ℤ) ∣ val (mulSigns b) l := fun h => by
    simpa [val] using safe_not_dvd h (mulSigns b) 0 (.inl rfl)
  simp only [relsHalf, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range]
  refine ⟨fun c hc => ?_, fun i hi => ?_⟩
  · have w := mixed.1 c hc
    simp only [Bool.and_eq_true, and_assoc] at w
    split <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    · exact ⟨⟨_, rfl, nil w.1⟩, _, rfl, nil w.1⟩
    · exact ⟨⟨_, rfl, nil w.2.1⟩, ⟨_, rfl, nil w.2.1⟩, ⟨_, rfl, nil w.2.2.1⟩, ⟨_, rfl, nil w.2.2.1⟩,
        ⟨_, by simp only [half, pair, Prod.snd_sub]; ring, safe_not_dvd w.2.2.2 (mulSigns b) (mulSigns b) (.inr rfl)⟩, _, rfl, nil w.1⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, sofar, column, pair, Prod.snd_sub,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_left_comm (16 : ℤ), ← mul_sub, ← mul_add]
    refine ⟨⟨_, rfl, ?_⟩, _, rfl, ?_⟩ <;> by_cases h10 : i = 10
    · subst h10
      obtain ⟨o, l, -⟩ := makeOdd_spec (n := params384.n) (by decide +kernel) hb
      intro d
      have := last_window o l d
      have hb' : b < params384.n := hb
      unfold makeOdd at this
      split at this <;> simp only at this <;> omega
    · simpa [val_shift, sub_eq_add_neg] using safe_not_dvd (mixed.2.1 i (by omega)) (mulSigns b) (mulSigns b) (.inr rfl)
    · subst h10
      intro d
      have : (sgn (oddScalar b).2 * val (mulSigns b) (places 384)) • P384.G = b • P384.G := odd_signs ((P384.zsmul_eq_zero_iff P384.G_ne_zero _).2 dvd_rfl) hb.le
      rw [show (16 : ℤ) = 2 ^ 4 from rfl, ← val_gathered _ 4 12, val_perm _ mixed.2.2] at d
      rw [(P384.zsmul_eq_zero_iff P384.G_ne_zero _).2 (Dvd.dvd.mul_left d _), eq_comm, ← natCast_zsmul,
        P384.zsmul_eq_zero_iff P384.G_ne_zero, Int.natCast_dvd_natCast] at this
      exact h0.1 (Nat.eq_zero_of_dvd_of_lt this hb)
    · simpa [val_shift] using safe_not_dvd (mixed.2.1 i (by omega)) (mulSigns b) (mulSigns b) (.inl rfl)

end Exact
end NistP.Models.P384Avx512f
