import NistP.Models.Vartime.TeethSums

/-!
# P-384 in doubles, scalars of half the length: the additions that can be exceptional

Both designs add, in each of 24 columns of eight places, two digits for each of two points and two entries for `G`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime.ByteColumns
open NistP.Sched

def nibble (h c : ℕ) : List Tooth :=
  ((List.range 3).map fun v => (8 * c + 4 * h + v, 4 * h + v)) ++ [(8 * c + 4 * h + 3, 4 * h + 3)]

def byte (h c : ℕ) : List Tooth :=
  ((List.range 7).map fun v => (192 * h + 8 * c + v, 192 * h + v)) ++ [(192 * h + 8 * c + 7, 192 * h + 7)]

def teethP (c : ℕ) : List Tooth := nibble 0 c ++ nibble 1 c

def teethG (c : ℕ) : List Tooth := byte 0 c ++ byte 1 c

variable (ws : List (ℕ × Bool)) (k : ℕ → ℕ) (minus : ℕ → Bool) (y : ℕ)

/-- The multiples of the two points and of the unit of the tables of `G` that the teeth `p` and `g` give; `y` holds the signs for `G`. -/
def triple (p g : List Tooth) : ℤ × ℤ × ℤ :=
  (sgn (minus 0) * val ((k 0 + 2 ^ 192) >>> 1) p, sgn (minus 1) * val ((k 1 + 2 ^ 192) >>> 1) p, val y g)

def column (c : ℕ) : ℤ × ℤ × ℤ := triple k minus y (teethP c) (teethG c)

/-- The sum after `i` windows. -/
def sofar (i : ℕ) : ℤ × ℤ × ℤ := triple k minus y (gathered 8 24 teethP i) (gathered 8 24 teethG i)

/-- Two parts of a column are opposite or equal, or `2 ^ w` times the sum so far is minus or plus the next column, for `w` and
the sign in `ws`. -/
def rels : List (ℤ × ℤ × ℤ) :=
  (List.range 24).flatMap (fun c => let r := column k minus y c
    [(r.1, r.2.1, 0), (r.1, -r.2.1, 0), r, (r.1, r.2.1, -r.2.2)]) ++
  (List.range 23).flatMap fun i => ws.map fun w => (2 ^ w.1 : ℤ) • sofar k minus y i + sgn w.2 • column k minus y (22 - i)

theorem rels_length : (rels ws k minus y).length = 96 + 23 * ws.length := by
  simp [rels, List.length_flatMap, List.range_succ]; omega

theorem checks : (∀ c < 24, (safe (nibble 0 c) (nibble 1 c) && safe (byte 0 c) (byte 1 c) && safe (teethP c) []) = true) ∧
    (∀ i < 23, (safe (shift 7 (gathered 8 24 teethP i)) (teethP (22 - i)) &&
      safe (shift 8 (gathered 8 24 teethP i)) (teethP (22 - i))) = true) ∧
    (gathered 8 24 teethP 23).Perm (places 192) ∧ (gathered 8 24 teethG 23).Perm (places 384) := by decide +kernel

variable {ws k minus y}

theorem column_ne (x : ℕ) {c : ℕ} (hc : c < 24) : ¬ (P384.n : ℤ) ∣ val x (teethP c) := by
  have := checks.1 c hc
  simp only [Bool.and_eq_true] at this
  simpa [val] using safe_not_dvd this.2 x 0 (.inl rfl)

/-- STATUS: P-384, columns of eight places, windows with `2 ^ 7` or `2 ^ 8`: in no relation of `rels` is the multiple of the first point zero
modulo `n`. -/
theorem rels_ne (hw : ∀ w ∈ ws, w.1 = 7 ∨ w.1 = 8) : ∀ r ∈ rels ws k minus y, ¬ (P384.n : ℤ) ∣ r.1 := by
  simp only [rels, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, List.forall_mem_map, and_self, column, sofar, triple, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul, mul_left_comm _ (sgn (minus 0)), ← mul_add]
  refine ⟨fun c hc => not_dvd_sgn _ (column_ne _ hc), fun i hi w m => not_dvd_sgn _ ?_⟩
  have := checks.2.1 i hi
  rw [Bool.and_eq_true] at this
  rw [← val_shift]
  exact safe_not_dvd (by rcases hw w m with e | e <;> rw [e]; exacts [this.1, this.2]) _ _ (sgn_cases _)

def point (P : ℕ → P384.Point) (H : P384.Point) (r : ℤ × ℤ × ℤ) : P384.Point := r.1 • P 0 + r.2.1 • P 1 + r.2.2 • H

/-- The digits and entries of a column, as the models look them up. -/
def digit (k : ℕ → ℕ) (minus : ℕ → Bool) (P : ℕ → P384.Point) (j c : ℕ) : P384.Point :=
  sgn (minus (j / 2)) • val ((k (j / 2) + 2 ^ 192) >>> 1) (nibble (j % 2) c) • P (j / 2)

def entry (y : ℕ) (H : P384.Point) (h c : ℕ) : P384.Point := val y (byte h c) • H

variable {P : ℕ → P384.Point} {H : P384.Point}

theorem point_column (c : ℕ) : point P H (column k minus y c) = digit k minus P 0 c + digit k minus P 1 c +
    (digit k minus P 2 c + digit k minus P 3 c) + (entry y H 0 c + entry y H 1 c) := by
  simp only [point, column, triple, digit, entry, teethP, teethG, val_append, Nat.reduceDiv, Nat.reduceMod]; module

theorem point_sofar (i : ℕ) : point P H (sofar k minus y (i + 1)) =
    (256 : ℤ) • point P H (sofar k minus y i) + point P H (column k minus y (22 - i)) := by
  simp only [point, column, sofar, triple, val_gathered, Nat.reduceSub]; module

/-- Where no relation holds, no addition is exceptional. -/
theorem clear (hP : ∀ t < 2, P t ≠ 0) (hH : H ≠ 0) (hn : ∀ r ∈ rels ws k minus y, point P H r ≠ 0) :
    (∀ c < 24, (Unlike (digit k minus P 0 c) (digit k minus P 1 c) ∧ Unlike (digit k minus P 2 c) (digit k minus P 3 c) ∧
        Unlike (digit k minus P 0 c + digit k minus P 1 c) (digit k minus P 2 c + digit k minus P 3 c) ∧
        Unlike (entry y H 0 c) (entry y H 1 c)) ∧
      Unlike (digit k minus P 0 c + digit k minus P 1 c + (digit k minus P 2 c + digit k minus P 3 c))
        (entry y H 0 c + entry y H 1 c)) ∧
    ∀ i < 23, ∀ w ∈ ws, (2 ^ w.1 : ℤ) • point P H (sofar k minus y i) + sgn w.2 • point P H (column k minus y (22 - i)) ≠ 0 := by
  refine ⟨fun c hc => ?_, fun i hi w m e => hn _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem m⟩)) ?_⟩
  · have m := fun r k => hn r (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, k⟩))
    have w := checks.1 c hc
    simp only [Bool.and_eq_true] at w
    refine ⟨⟨unlike_same (hP 0 (by omega)) w.1.1 _ _ rfl rfl, unlike_same (hP 1 (by omega)) w.1.1 _ _ rfl rfl,
      .of (fun e => m _ (.tail _ (.head _)) ?_) fun e => m _ (.head _) ?_,
      unlike_same hH w.1.2 y false (one_smul _ _).symm (one_smul _ _).symm⟩,
      .of (fun e => m _ (.tail _ (.tail _ (.tail _ (.head _)))) ?_) fun e => m _ (.tail _ (.tail _ (.head _))) ?_⟩
    all_goals
      rw [← e]
      simp only [point, column, triple, digit, entry, teethP, teethG, val_append, Nat.reduceDiv, Nat.reduceMod]
      module
  · rw [← e]
    simp only [point, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    module

end NistP.Models.Vartime.ByteColumns
