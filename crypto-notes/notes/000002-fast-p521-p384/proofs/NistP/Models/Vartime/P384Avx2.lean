import NistP.Models.Vartime.Signs
import NistP.Models.P384Avx2.Mul
import NistP.Formulas.Shipped.SumByRunningCofactor
import NistP.Formulas.Shipped.SumOverDifference

/-!
# P-384 on four lanes of doubles, variable time: `[a] G + [b] P`

The tables of `[k] P`; 24 columns of four of their entries and two affine points, added in two levels, each over one
denominator, and a last sum; Horner's rule with `4 R + B`. Nothing tests for exceptional additions: they make `Z = 0`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime.P384Avx2
open NistP.Formulas NistP.Sched NistP.Models.P384Avx2 Finset
open NistP.Models.P384Avx512f (nth pick jac_one_aff)

/-- The signs of the odd one of `k` and `k - n`. -/
def oddSigns (k : Nat) : Nat := (k + 2 ^ 384 - 1 - if k % 2 = 1 then 0 else params384.n) / 2

def lowP (j c : Nat) : List Tooth := [0, 1, 48].map fun v => (96 * j + 2 * c + v, 96 * j + v)

def topP (j c : Nat) : Tooth := (96 * j + 2 * c + 49, 96 * j + 49)

def lowG (h c : Nat) : List Tooth := [0, 1, 48, 49, 96, 97, 144].map fun v => (192 * h + 2 * c + v, 192 * h + v)

def topG (h c : Nat) : Tooth := (192 * h + 2 * c + 145, 192 * h + 145)

section Model
variable {F : Type} [CommRing F]

/-! One level: the sums of the pairs `a i l`, `b i l` for `i < m` in four lanes `l`. The points are over `f`, but
those of the first `plain` pairs of a lane are affine. -/
section Level
variable (m plain : ℕ) (f : F) (a b : ℕ → ℕ → F × F)

def diff (i l : ℕ) : F := (b i l).1 - (a i l).1

def laneProd (l : ℕ) : F := ∏ i ∈ range m, diff a b i l

def allProd : F := laneProd m a b 0 * laneProd m a b 1 * laneProd m a b 2 * laneProd m a b 3

def levelSum (i l : ℕ) : F × F :=
  let g := if i < plain then f else 1
  let w := laneProd m a b (l ^^^ 1) * laneProd m a b (l ^^^ 2) * laneProd m a b (l ^^^ 3) *
    (∏ j ∈ Ico (i + 1) m, diff a b j l) * g
  let r := sum_by_running_cofactor.prog.eval [(a i l).1, (a i l).2, (b i l).1, (b i l).2, ∏ j ∈ range i, diff a b j l,
    2 * w, 2 * (allProd m a b * g) ^ 2, 4 * (allProd m a b * g) ^ 3]
  (nth r 0, nth r 1)

def levelFrame : F := f * (2 * allProd m a b)

end Level

/-! `e j c` is point `j < 4` of column `c`, over `f`; `g h c` is its affine point `h < 2`. -/
variable (e g : ℕ → ℕ → F × F) (f : F)

def firstA (r l : ℕ) : F × F := e (l / 2 * 2) (2 * r + l % 2)

def firstB (r l : ℕ) : F × F := e (l / 2 * 2 + 1) (2 * r + l % 2)

/-- The pairs of the second level, from the sums `o` of the first. -/
def secondA (o : ℕ → ℕ → F × F) (i l : ℕ) : F × F := if i < 6 then g 0 (4 * i + l) else o (2 * (i - 6) + l / 2) (l % 2)

def secondB (o : ℕ → ℕ → F × F) (i l : ℕ) : F × F :=
  if i < 6 then g 1 (4 * i + l) else o (2 * (i - 6) + l / 2) (2 + l % 2)

/-- Column `c` as `[x, 2 y, h, 1]`, from the sums `s` of the second level. -/
def columnOf (s : ℕ → ℕ → F × F) (c : ℕ) : List F :=
  sum_over_difference.prog.eval [(s (6 + c / 4) (c % 4)).1, (s (6 + c / 4) (c % 4)).2, (s (c / 4) (c % 4)).1,
    (s (c / 4) (c % 4)).2] ++ [1]

/-- The sums of the second level, and their frame. -/
def second : ℕ → ℕ → F × F :=
  let o := levelSum 12 0 f (firstA e) (firstB e)
  levelSum 12 6 (levelFrame 12 f (firstA e) (firstB e)) (secondA g o) (secondB g o)

def secondFrame : F :=
  let o := levelSum 12 0 f (firstA e) (firstB e)
  levelFrame 12 (levelFrame 12 f (firstA e) (firstB e)) (secondA g o) (secondB g o)

def sumColumns : List F := finish false (horner (columnOf (second e g f)) (secondFrame e g f) 23) (secondFrame e g f)

def mul2FromTables (T : List F) (gt : ℕ → ℕ → F × F) (a b : ℕ) : List F :=
  sumColumns (fun j c => pick (fun i => (T.getD (16 * j + 2 * i) 0, T.getD (16 * j + 2 * i + 1) 0)) (oddSigns b)
      (.bit (topP j c).1) (sels (lowP j c)))
    (fun h c => pick (gt h) (oddSigns a) (.bit (topG h c).1) (sels (lowG h c))) (T.getD 64 0)

/-- `[a] G + [b] (x, y)`, Jacobian; `Z = 0` if inconclusive. -/
def coreMul2 (gt : ℕ → ℕ → F × F) (a b : ℕ) (x y : F) : List F := mul2FromTables (tables (plane x y)) gt a b

end Model

private theorem apart {A B : P384.Point} {a b : P384.F × P384.F} {f : P384.F} (hA : Rep.jac A a.1 a.2 f)
    (hB : Rep.jac B b.1 b.2 f) (h : b.1 - a.1 ≠ 0) : A ≠ B ∧ A ≠ -B := by
  have := (Over.sub_ne_zero_iff hA.over.2 hB.over.1 hA.over.1).1 h
  exact ⟨(sub_ne_zero.1 this.1).symm, fun e => this.2 (by rw [e, add_neg_cancel])⟩

theorem level_exact {m plain i l : ℕ} {f : P384.F} {a b : ℕ → ℕ → P384.F × P384.F} {A B : P384.Point}
    (hz : levelFrame m f a b ≠ 0) (hi : i < m) (hl : l < 4)
    (hA : Rep.jac A (a i l).1 (a i l).2 (if i < plain then 1 else f))
    (hB : Rep.jac B (b i l).1 (b i l).2 (if i < plain then 1 else f)) :
    Rep.jac (A + B) (levelSum m plain f a b i l).1 (levelSum m plain f a b i l).2 (levelFrame m f a b) := by
  have split : laneProd m a b l = (∏ j ∈ range i, diff a b j l) * diff a b i l * ∏ j ∈ Ico (i + 1) m, diff a b j l := by
    rw [← prod_range_succ, prod_range_mul_prod_Ico _ hi, laneProd]
  have key : laneProd m a b (l ^^^ 1) * laneProd m a b (l ^^^ 2) * laneProd m a b (l ^^^ 3) *
      (∏ j ∈ Ico (i + 1) m, diff a b j l) * (if i < plain then f else 1) * (∏ j ∈ range i, diff a b j l) *
      ((b i l).1 - (a i l).1) = allProd m a b * if i < plain then f else 1 := by
    have : allProd m a b = laneProd m a b (l ^^^ 1) * laneProd m a b (l ^^^ 2) * laneProd m a b (l ^^^ 3) *
        laneProd m a b l := by
      unfold allProd; interval_cases l <;> simp only [Nat.reduceXor] <;> ring
    rw [this, split, diff]; ring
  have nz : allProd m a b * (if i < plain then f else 1) ≠ 0 :=
    mul_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul hz)) (by
      split
      · exact left_ne_zero_of_mul hz
      · exact one_ne_zero)
  rw [← key] at nz
  obtain ⟨x, y, r, ε⟩ := sum_by_running_cofactor.shape (𝔽 := P384.F) _ _ _ _ _ _ _ _
  have o := apart hA hB (right_ne_zero_of_mul nz)
  have := (sum_by_running_cofactor.correct two_ne384 three_ne384 hA hB (left_ne_zero_of_mul (left_ne_zero_of_mul nz))
    (right_ne_zero_of_mul (left_ne_zero_of_mul nz)) rfl (by rw [key]) (by rw [key]) ε o.1 o.2).1
  rw [show levelSum m plain f a b i l = (x, y) from congrArg (fun r => (nth r 0, nth r 1)) ε]
  convert this using 1
  rw [mul_assoc 2, mul_assoc 2, key, levelFrame]
  split <;> ring

theorem horner_exact {col : ℕ → List P384.F} {f : P384.F} {C S : ℕ → P384.Point}
    (hc : ∀ c < 24, ∃ x n h, col c = [x, n, h, 1] ∧ (f ≠ 0 → h ≠ 0 → Rep.jacN (C c) x n (h * f))) (h0 : S 0 = C 23)
    (hS : ∀ i, S (i + 1) = (4 : ℤ) • S i + C (22 - i)) :
    ∃ X Y Z, finish false (horner col f 23) f = [X, Y, Z] ∧ (Z ≠ 0 → Rep.jac (S 23) X Y Z) := by
  have all : ∀ i ≤ 23, ∃ a1 a2 p K X Z d, horner col f i = [a1, a2, p, K, X, Z, d, d ^ 2] ∧
      d = (col (22 - i)).getD 2 0 ∧ (f ≠ 0 → Z ≠ 0 → Rep.jacL (S i) X (a1 - a2) (Z * f) ((a1 - a2) * K + p)) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨x, n, h, e, r⟩ := hc 23 (by omega)
      obtain ⟨x', n', h', e', -⟩ := hc 22 (by omega)
      obtain ⟨a1, a2, p, K, X, Z, d, dd, ε⟩ := lanes_horner_start.shape x n h 1 x' n' h' 1 f
      obtain ⟨z, rfl, rfl⟩ : Z = h ∧ d = h' ∧ dd = d ^ 2 := lanes_horner_start.lines ε (by intros; simp [*])
      refine fun _ => ⟨_, _, _, _, _, _, _, by rw [horner, e, e']; exact ε, by rw [e']; rfl, fun hf hz => ?_⟩
      exact (lanes_horner_start.correct two_ne384 three_ne384 (by rw [one_mul, h0]; exact r hf (z ▸ hz)) ε).1
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2, p, K, X, Z, d, e, hd, r⟩ := ih (by omega)
      obtain ⟨x, n, h, ec, rc⟩ := hc (22 - i) (by omega)
      obtain ⟨x', n', h', ec', -⟩ := hc (21 - i) (by omega)
      obtain rfl : d = h := by rw [hd, ec]; rfl
      clear hd
      obtain ⟨a1', a2', p', K', X', Z', d', dd', ε⟩ := lanes_horner_step.shape a1 a2 p K X Z d (d ^ 2) x n d 1 x' n' h' 1
      obtain ⟨z, rfl, rfl⟩ : (Z = 0 ∨ d = 0 → Z' = 0) ∧ d' = h' ∧ dd' = d' ^ 2 := lanes_horner_step.lines ε (by
        intros
        exact ⟨fun h => by rcases h with h | h <;> simp only [*, mul_zero, zero_mul], by simp only [*, one_mul], by assumption⟩)
      refine ⟨_, _, _, _, _, _, _, by rw [horner, e, ec, ec']; exact ε,
        by rw [show 22 - (i + 1) = 21 - i by omega, ec']; rfl, fun hf hz => ?_⟩
      rw [hS]
      exact (lanes_horner_step.core two_ne384 three_ne384 (r hf fun h => hz (z (.inl h)))
        (rc hf fun h => hz (z (.inr h))) rfl ε (.inl hz)).2.2.1
  obtain ⟨a1, a2, p, K, X, Z, d, e, -, r⟩ := all 23 le_rfl
  obtain ⟨X', N', Z', ε⟩ := lanes_horner_end.shape a1 a2 p K X Z d (d ^ 2) f
  have z : Z' = Z * f := lanes_horner_end.lines ε (by intros; assumption)
  rw [Models.P384Avx2.finish, e, show lanes_horner_end.prog.eval ([a1, a2, p, K, X, Z, d, d ^ 2] ++ [f]) = _ from ε]
  refine ⟨_, _, _, rfl, fun hz => ?_⟩
  have hz' : Z * f ≠ 0 := z ▸ right_ne_zero_of_mul hz
  obtain ⟨x, y, q, -, e1, e2⟩ := lanes_horner_end.correct two_ne384 three_ne384
    (r (right_ne_zero_of_mul hz') (left_ne_zero_of_mul hz')) ε
  refine ⟨x, y, q, hz, ?_, ?_⟩
  · show 4 * X' = x * (2 * Z') ^ 2
    rw [e1]; ring
  · show 4 * N' = y * (2 * Z') ^ 3
    rw [e2]; ring

section Columns
variable {E G : ℕ → ℕ → P384.Point} {e g : ℕ → ℕ → P384.F × P384.F} {f : P384.F}
  (hE : ∀ j < 4, ∀ c, Rep.jac (E j c) (e j c).1 (e j c).2 f) (hG : ∀ h < 2, ∀ c, Rep.jac (G h c) (g h c).1 (g h c).2 1)
include hE hG

theorem second_exact (hf : secondFrame e g f ≠ 0) {c : ℕ} (hc : c < 24) :
    Rep.jac (E 0 c + E 1 c + (E 2 c + E 3 c)) (second e g f (6 + c / 4) (c % 4)).1 (second e g f (6 + c / 4) (c % 4)).2
      (secondFrame e g f) ∧
    Rep.jac (G 0 c + G 1 c) (second e g f (c / 4) (c % 4)).1 (second e g f (c / 4) (c % 4)).2 (secondFrame e g f) := by
  have one := fun r l hr hl => level_exact (m := 12) (plain := 0) (a := firstA e) (b := firstB e) (i := r) (l := l)
    (left_ne_zero_of_mul hf) hr hl (hE _ (by omega) _) (hE _ (by omega) _)
  have p₁ := one (2 * (c / 4) + c % 4 / 2) (c % 4 % 2) (by omega) (by omega)
  have p₂ := one (2 * (c / 4) + c % 4 / 2) (2 + c % 4 % 2) (by omega) (by omega)
  rw [show c % 4 % 2 / 2 * 2 = 0 by omega, show 2 * (2 * (c / 4) + c % 4 / 2) + c % 4 % 2 % 2 = c by omega] at p₁
  rw [show (2 + c % 4 % 2) / 2 * 2 = 2 by omega,
    show 2 * (2 * (c / 4) + c % 4 / 2) + (2 + c % 4 % 2) % 2 = c by omega] at p₂
  exact ⟨level_exact (plain := 6) (i := 6 + c / 4) (l := c % 4) hf (by omega) (by omega)
    (by simpa only [secondA, show ¬ 6 + c / 4 < 6 by omega, ite_false, Nat.add_sub_cancel_left] using p₁)
    (by simpa only [secondB, show ¬ 6 + c / 4 < 6 by omega, ite_false, Nat.add_sub_cancel_left] using p₂),
    level_exact (plain := 6) (i := c / 4) (l := c % 4) hf (by omega) (by omega)
    (by simpa only [secondA, show c / 4 < 6 by omega, ite_true, Nat.div_add_mod] using hG 0 (by omega) c)
    (by simpa only [secondB, show c / 4 < 6 by omega, ite_true, Nat.div_add_mod] using hG 1 (by omega) c)⟩

theorem column_exact {c : ℕ} (hc : c < 24) :
    ∃ x n h, columnOf (second e g f) c = [x, n, h, 1] ∧ (secondFrame e g f ≠ 0 → h ≠ 0 →
      Rep.jacN (E 0 c + E 1 c + (E 2 c + E 3 c) + (G 0 c + G 1 c)) x n (h * secondFrame e g f)) := by
  obtain ⟨x, n, h, ε⟩ := sum_over_difference.shape (𝔽 := P384.F) _ _ _ _
  exact ⟨x, n, h, congrArg (· ++ [1]) ε, fun hf hh => (sum_over_difference.core two_ne384 three_ne384
    (second_exact hE hG hf hc).1 (second_exact hE hG hf hc).2 ε (.inl hh)).2.2⟩

theorem sumColumns_exact {S : ℕ → P384.Point} (h0 : S 0 = E 0 23 + E 1 23 + (E 2 23 + E 3 23) + (G 0 23 + G 1 23))
    (hS : ∀ i, S (i + 1) = (4 : ℤ) • S i + (E 0 (22 - i) + E 1 (22 - i) + (E 2 (22 - i) + E 3 (22 - i)) +
      (G 0 (22 - i) + G 1 (22 - i)))) :
    ∃ X Y Z, sumColumns e g f = [X, Y, Z] ∧ (Z ≠ 0 → Rep.jac (S 23) X Y Z) :=
  horner_exact (fun _ hc => column_exact hE hG hc) h0 hS

end Columns

theorem oddSigns_val {P : P384.Point} (hP : P ≠ 0) {k : ℕ} (hk : k < 2 ^ 384) :
    val (oddSigns k) (places 384) • P = k • P := by
  have hn : params384.n < 2 ^ 384 := by decide +kernel
  have ho : params384.n % 2 = 1 := by decide +kernel
  have e : ((2 : ℤ) ^ 384) = ((2 ^ 384 : ℕ) : ℤ) := by push_cast
  have ev : 2 ^ 384 % 2 = 0 := by decide +kernel
  have z : (params384.n : ℤ) • P = 0 := (P384.zsmul_eq_zero_iff hP _).2 dvd_rfl
  rw [val_places (by unfold oddSigns; omega), e, oddSigns]
  split
  · rw [show 2 * (((k + 2 ^ 384 - 1 - 0) / 2 : ℕ) : ℤ) + 1 - (2 ^ 384 : ℕ) = k by omega, natCast_zsmul]
  · rw [show 2 * (((k + 2 ^ 384 - 1 - params384.n) / 2 : ℕ) : ℤ) + 1 - (2 ^ 384 : ℕ) = k - params384.n by omega,
      sub_zsmul, z, natCast_zsmul, neg_zero, add_zero]

/-- The two tables hold the combinations of their teeth, times `G`. -/
def SumsOk (gt : ℕ → ℕ → P384.F × P384.F) : Prop :=
  ∀ h < 2, ∀ i < 128, IsAff ((tableOf (lowG h 0) (topG h 0)).entry i • P384.G) (gt h i).1 (gt h i).2

variable {P : P384.Point} {gt : ℕ → ℕ → P384.F × P384.F} {a b : ℕ}

private def teethP (c : ℕ) : List Tooth :=
  (lowP 0 c ++ [topP 0 c]) ++ (lowP 1 c ++ [topP 1 c]) ++ (lowP 2 c ++ [topP 2 c]) ++
    (lowP 3 c ++ [topP 3 c])

private def teethG (c : ℕ) : List Tooth := (lowG 0 c ++ [topG 0 c]) ++ (lowG 1 c ++ [topG 1 c])

private theorem permP : (gathered 2 24 teethP 23).Perm (places 384) := by decide +kernel

private theorem permG : (gathered 2 24 teethG 23).Perm (places 384) := by decide +kernel

/-- STATUS: P-384 on four lanes of doubles, variable time: from right tables, the model gives `Z = 0` or Jacobian coordinates of
`[a] G + [b] P`, for all `a, b < n`. -/
theorem mul2FromTables_correct (hP : P ≠ 0) {T : List P384.F} (hT : TablesOk P T) (hG : SumsOk gt) (ha : a < P384.n)
    (hb : b < P384.n) :
    ∃ X Y Z, mul2FromTables T gt a b = [X, Y, Z] ∧ (Z ≠ 0 → Rep.jac (a • P384.G + b • P) X Y Z) := by
  have same : ∀ j < 4, tableOf (lowP j 0) (topP j 0) = p384_avx2_mul.tables.getD j default := by decide +kernel
  obtain ⟨X, Y, Z, e, h⟩ := sumColumns_exact (E := fun j c => val (oddSigns b) (lowP j c ++ [topP j c]) • P)
    (G := fun h c => val (oddSigns a) (lowG h c ++ [topG h c]) • P384.G)
    (e := fun j c => pick (fun i => (T.getD (16 * j + 2 * i) 0, T.getD (16 * j + 2 * i + 1) 0)) (oddSigns b)
      (.bit (topP j c).1) (sels (lowP j c)))
    (g := fun h c => pick (gt h) (oddSigns a) (.bit (topG h c).1) (sels (lowG h c)))
    (S := fun i => val (oddSigns a) (gathered 2 24 teethG i) • P384.G + val (oddSigns b) (gathered 2 24 teethP i) • P)
    (fun j hj c => pick_val (tab := fun i => (T.getD (16 * j + 2 * i) 0, T.getD (16 * j + 2 * i + 1) 0)) _
      fun i hi => by
        rw [show tableOf (lowP j c) (topP j c) = tableOf (lowP j 0) (topP j 0) from rfl, same j hj]
        exact hT j hj i hi)
    (fun h hh c => pick_val (tab := gt h) _ fun i hi => jac_one_aff.2 ⟨_, _, hG h hh i hi, rfl, rfl⟩)
    (by simp only [gathered, teethP, teethG, val_append, Nat.reduceSub]; module)
    fun i => by simp only [val_gathered, teethP, teethG, val_append, Nat.reduceSub]; module
  refine ⟨X, Y, Z, e, fun hz => ?_⟩
  have := h hz
  simp only [val_perm _ permP,
    val_perm _ permG] at this
  rwa [oddSigns_val hP (hb.trans (by decide +kernel)), oddSigns_val P384.G_ne_zero (ha.trans (by decide +kernel))] at this

/-- STATUS: The same from the point: for every `P = (x, y)` of the curve and all `a, b < n`. -/
theorem coreMul2_correct {x y : P384.F} (hP : IsAff P x y) (hG : SumsOk gt) (ha : a < P384.n) (hb : b < P384.n) :
    ∃ X Y Z, coreMul2 gt a b x y = [X, Y, Z] ∧ (Z ≠ 0 → Rep.jac (a • P384.G + b • P) X Y Z) :=
  mul2FromTables_correct hP.ne_zero (tables_spec hP.ne_zero
    (plane_spec hP rfl (m := 336) fun i _ => Function.iterate_succ_apply' _ i _)) hG ha hb

end NistP.Models.Vartime.P384Avx2
