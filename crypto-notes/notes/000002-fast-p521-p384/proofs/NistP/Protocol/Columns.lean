import NistP.Protocol.ColumnsExec
import NistP.Protocol.Sticky
import NistP.Protocol.HalfSize
import NistP.Scalar.RecodeThm

/-!
# Sums of public multiples by columns

All scalars are cut into odd digits at the same positions. The points of one position, a column,
are added first; Horner's rule over the columns gives the sum. The gaps between the positions are
arbitrary, since the digits telescope.
-/
namespace NistP.Vartime
open Finset

/-- STATUS: For any gaps, the odd digits of `K` from bit `q` on telescope: the digits of the columns
below `m` and what is left above them add up to `(K >> q) | 1`. -/
theorem oddDigit_telescope (K q : ℕ) (g : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range m, 2 ^ position g i * oddDigit K (q + position g i) (g i)
      + 2 ^ position g m * (oddPrefix K (q + position g m) : ℤ) = oddPrefix K q := by
  induction m with
  | zero => simp [position]
  | succ m ih =>
    rw [sum_range_succ, ← ih, oddPrefix_step K (q + position g m) (g m), position, pow_add,
      add_assoc q]
    ring

theorem sum_columnDigitFrom (K q : ℕ) (g : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (m + 1), 2 ^ position g i * columnDigitFrom K q g m i = oddPrefix K q := by
  rw [sum_range_succ, ← oddDigit_telescope K q g m]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [columnDigitFrom, ite_eq_left (mem_range.1 hi)]
  · rw [columnDigitFrom, ite_eq_right (lt_irrefl m)]

/-- STATUS: For odd `K` and any gaps, `K = Σ_{i ≤ m} d_i 2^(p_i)` for the column digits `d_i`. -/
theorem sum_columnDigit {K : ℕ} (hK : K % 2 = 1) (g : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (m + 1), 2 ^ position g i * columnDigit K g m i = K := by
  simp only [columnDigit]
  rw [sum_columnDigitFrom, oddPrefix_zero hK]

/-- STATUS: If all gaps are positive, every column digit is odd; below the top column it is less
than `2^gap` in size, and in the top column it is in `(0, 2^w)` if `K < 2^(q + p_m + w)`. -/
theorem columnDigitFrom_spec (K q : ℕ) {g : ℕ → ℕ} {m : ℕ} (hg : ∀ i < m, 1 ≤ g i) (i : ℕ) :
    columnDigitFrom K q g m i % 2 = 1 ∧ (i < m → |columnDigitFrom K q g m i| < 2 ^ g i) ∧
    ∀ w, 1 ≤ w → K < 2 ^ (q + position g m + w) →
      0 < columnDigitFrom K q g m m ∧ columnDigitFrom K q g m m < 2 ^ w := by
  refine ⟨?_, fun hi => ?_, fun w hw hK => ?_⟩
  · unfold columnDigitFrom
    split
    · exact oddDigit_odd _ _ (hg i ‹_›)
    · exact_mod_cast oddPrefix_odd _ _
  · rw [columnDigitFrom, ite_eq_left hi]; exact oddDigit_abs_lt _ _ _
  · rw [columnDigitFrom, ite_eq_right (lt_irrefl m)]
    exact ⟨by exact_mod_cast oddPrefix_pos _ _, by exact_mod_cast oddPrefix_lt hw hK⟩

/-- STATUS: A gap longer than the table's width `W` costs nothing where the bits allow it: if the
bits from `p + W` on are `e` equal bits and then a different bit, the digit of gap `W + e` is
below `2^W` in size. -/
theorem oddDigit_long_gap {K p W e : ℕ} (hW : 1 ≤ W)
    (h : bitsAt K (p + W) (e + 1) = 2 ^ e ∨ bitsAt K (p + W) (e + 1) = 2 ^ e - 1) :
    |oddDigit K p (W + e)| < 2 ^ W := by
  obtain ⟨V, rfl⟩ := Nat.exists_eq_add_of_le' hW
  have h1 := oddDigit_merge K p V (e + 1)
  have h2 := oddDigit_eq K (p + V) (e + 1)
  have h3 := oddDigit_abs_lt K p V
  have h4 : 0 < 2 ^ e := by positivity
  have h5 : (0 : ℤ) < 2 ^ V := by positivity
  rw [show V + 1 + e = V + (e + 1) by omega, h1, pow_succ]
  rw [add_assoc p] at h2
  rw [abs_lt] at h3 ⊢
  rcases h with h | h <;> rw [h] at h2 <;> push_cast [h4] at h2
  · rw [show oddDigit K (p + V) (e + 1) = 1 by rw [h2]; ring]; omega
  · rw [show oddDigit K (p + V) (e + 1) = -1 by rw [h2]; ring]; omega

section Group
variable {A : Type*} [AddCommGroup A]

/-- The loop "for `i = m - 1` down to `0`: double `g i` times, add column `i`". -/
def hornerDown (g : ℕ → ℕ) (col : ℕ → A) : (m : ℕ) → (acc : A) → A
  | 0, acc => acc
  | i + 1, acc => hornerDown g col i ((2 : ℤ) ^ g i • acc + col i)

theorem hornerDown_eq (g : ℕ → ℕ) (col : ℕ → A) (m : ℕ) (acc : A) :
    hornerDown g col m acc =
      ∑ i ∈ range m, (2 : ℤ) ^ position g i • col i + (2 : ℤ) ^ position g m • acc := by
  induction m generalizing acc with
  | zero => simp [hornerDown, position]
  | succ m ih => rw [hornerDown, ih, sum_range_succ, position, pow_add]; module

/-- STATUS: Horner's rule from the top column down gives `Σ_{i ≤ m} 2^(p_i) C_i`. -/
theorem hornerDown_top (g : ℕ → ℕ) (col : ℕ → A) (m : ℕ) :
    hornerDown g col m (col m) = ∑ i ∈ range (m + 1), (2 : ℤ) ^ position g i • col i := by
  rw [hornerDown_eq, sum_range_succ]

/-- STATUS: If column `i` is `Σ_j d_{j,i} P_j` for any integers `d_{j,i}`, Horner's rule gives
`Σ_j k_j P_j` with `k_j = Σ_i d_{j,i} 2^(p_i)`. -/
theorem hornerDown_columns {ι : Type*} (s : Finset ι) (P : ι → A) (d : ι → ℕ → ℤ) (g : ℕ → ℕ)
    (m : ℕ) {col : ℕ → A} (hcol : ∀ i ≤ m, col i = ∑ j ∈ s, d j i • P j) :
    hornerDown g col m (col m)
      = ∑ j ∈ s, (∑ i ∈ range (m + 1), 2 ^ position g i * d j i) • P j := by
  rw [hornerDown_top]
  simp only [sum_smul, mul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by rw [hcol i (by simpa [Nat.lt_succ_iff] using hi), smul_sum]

/-- STATUS: For odd scalars `K_j` and any gaps, Horner's rule over the columns of odd digits gives
`Σ K_j P_j`. -/
theorem hornerDown_odd {ι : Type*} (s : Finset ι) (P : ι → A) {K : ι → ℕ}
    (hK : ∀ j ∈ s, K j % 2 = 1) (g : ℕ → ℕ) (m : ℕ) {col : ℕ → A}
    (hcol : ∀ i ≤ m, col i = ∑ j ∈ s, columnDigit (K j) g m i • P j) :
    hornerDown g col m (col m) = ∑ j ∈ s, (K j : ℤ) • P j := by
  rw [hornerDown_columns s P _ g m hcol]
  exact sum_congr rfl fun j hj => by rw [sum_columnDigit (hK j hj)]

/-- An even scalar is replaced by `n - k` and the signs of its digits are turned. -/
theorem makeOdd_smul {n : ℕ} (h : PrimeExponent n A) (hn : n % 2 = 1) {k : ℕ} (hk : k < n)
    (P : A) : ((makeOdd n k).1 : ℤ) • sgn (makeOdd n k).2 • P = (k : ℤ) • P := by
  rw [← mul_smul, mul_comm]
  exact h.zsmul_congr (Int.modEq_iff_dvd.2 (makeOdd_spec hn hk).2.2.2).symm P

/-- STATUS: (Double-scalar multiplication) For all `a, b < n`, zero included, and any gaps, Horner's rule over the
columns `±d_i(a') G ± d_i(b') P`, where `a'` is the odd one of `a` and `n - a` with its sign and
`b'` the same for `b`, gives `a G + b P`. -/
theorem hornerDown_doubleBase {n : ℕ} (h : PrimeExponent n A) (hn : n % 2 = 1) {a b : ℕ}
    (ha : a < n) (hb : b < n) (G P : A) (g : ℕ → ℕ) (m : ℕ) {col : ℕ → A}
    (hcol : ∀ i ≤ m, col i =
      (sgn (makeOdd n a).2 * columnDigit (makeOdd n a).1 g m i) • G +
      (sgn (makeOdd n b).2 * columnDigit (makeOdd n b).1 g m i) • P) :
    hornerDown g col m (col m) = (a : ℤ) • G + (b : ℤ) • P := by
  rw [← makeOdd_smul h hn ha, ← makeOdd_smul h hn hb]
  have := hornerDown_odd (univ : Finset (Fin 2))
    ![sgn (makeOdd n a).2 • G, sgn (makeOdd n b).2 • P] (K := ![(makeOdd n a).1, (makeOdd n b).1])
    (by simp [Fin.forall_fin_two, (makeOdd_spec hn ha).1, (makeOdd_spec hn hb).1]) g m (col := col)
    (fun i hi => by rw [hcol i hi]; simp [mul_smul, smul_comm (sgn _)])
  simpa using this

/-- STATUS: (One scalar in two halves) Let `h = p_m + g_m`. With the digits of an odd `t` at the
positions `p_i` for `G` and at `h + p_i` for `H = 2^h G`, the columns `0 … m` add up to `t G`. -/
theorem sum_halves {t : ℕ} (ht : t % 2 = 1) (g : ℕ → ℕ) (m : ℕ) (G : A) :
    (∑ i ∈ range (m + 1), 2 ^ position g i * oddDigit t (position g i) (g i)) • G +
    (∑ i ∈ range (m + 1), 2 ^ position g i * columnDigitFrom t (position g (m + 1)) g m i) •
      ((2 : ℤ) ^ position g (m + 1) • G) = (t : ℤ) • G := by
  have := oddDigit_telescope t 0 g (m + 1)
  simp only [zero_add, oddPrefix_zero ht] at this
  rw [sum_columnDigitFrom, ← this]
  module

/-- The lowest column taken apart. -/
theorem hornerDown_succ (g : ℕ → ℕ) (col : ℕ → A) (m : ℕ) (acc : A) :
    hornerDown g col (m + 1) acc =
      (2 : ℤ) ^ g 0 • hornerDown (fun i => g (i + 1)) (fun i => col (i + 1)) m acc + col 0 := by
  induction m generalizing acc with
  | zero => rfl
  | succ m ih => rw [hornerDown, ih]; rfl

/-- STATUS: (Half-size verification by columns) Let `v c = u (mod n)`, `v ≠ 0 (mod n)`, with `|u|`
and `|v|` odd, and let `t` be odd with `σ t = v s (mod n)`. If column `i` is
`σ (d_i G + d'_i H) - sign(u) d_i(|u|) A - sign(v) d_i(|v|) R`, with the digits `d`, `d'` of the
halves of `t`, then `s G - c A = R` holds exactly if the accumulator before the last addition is
minus column `0`. -/
theorem halfSize_columns {n : ℕ} (h : PrimeExponent n A) {c s u v σ : ℤ} {t : ℕ}
    (hu : v * c ≡ u [ZMOD n]) (hv : ¬ (n : ℤ) ∣ v) (ht : v * s ≡ σ * t [ZMOD n])
    (hu1 : u.natAbs % 2 = 1) (hv1 : v.natAbs % 2 = 1) (ht1 : t % 2 = 1) (G K R : A)
    (g : ℕ → ℕ) (m : ℕ) {col : ℕ → A}
    (hcol : ∀ i ≤ m + 1, col i =
      σ • (oddDigit t (position g i) (g i) • G +
        columnDigitFrom t (position g (m + 2)) g (m + 1) i • ((2 : ℤ) ^ position g (m + 2) • G))
      - (u.sign * columnDigit u.natAbs g (m + 1) i) • K
      - (v.sign * columnDigit v.natAbs g (m + 1) i) • R) :
    s • G - c • K = R ↔
      (2 : ℤ) ^ g 0 • hornerDown (fun i => g (i + 1)) (fun i => col (i + 1)) m (col (m + 1))
        = -col 0 := by
  rw [← add_eq_zero_iff_eq_neg, ← hornerDown_succ, halfSize_iff h hu ht hv]
  have := hornerDown_columns (univ : Finset (Fin 4))
    ![σ • G, σ • (2 : ℤ) ^ position g (m + 2) • G, -u.sign • K, -v.sign • R]
    ![fun i => oddDigit t (position g i) (g i),
      fun i => columnDigitFrom t (position g (m + 2)) g (m + 1) i,
      fun i => columnDigit u.natAbs g (m + 1) i, fun i => columnDigit v.natAbs g (m + 1) i]
    g (m + 1) (col := col) (fun i hi => by
      rw [hcol i hi, Fin.sum_univ_four]; simp only [Matrix.cons_val]; module)
  rw [this, Fin.sum_univ_four]
  simp only [Matrix.cons_val, sum_columnDigit hu1, sum_columnDigit hv1]
  have e := sum_halves ht1 g (m + 1) G
  have eu : u • K = (u.natAbs : ℤ) • u.sign • K := by
    rw [← mul_smul, mul_comm, Int.sign_mul_natAbs]
  have ev : v • R = (v.natAbs : ℤ) • v.sign • R := by
    rw [← mul_smul, mul_comm, Int.sign_mul_natAbs]
  rw [mul_smul, ← e, eu, ev]
  apply iff_of_eq; congr 1; module

/-- STATUS: (Column accumulators) If points are added to the columns in rounds, one point to every
column in each round, Horner's rule over the accumulated columns gives the sum over the rounds of
what each round's points would give alone. -/
theorem hornerDown_rounds {ρ : Type*} (rounds : Finset ρ) (pt : ρ → ℕ → A) (g : ℕ → ℕ) (m : ℕ) :
    hornerDown g (fun i => ∑ r ∈ rounds, pt r i) m (∑ r ∈ rounds, pt r m)
      = ∑ r ∈ rounds, hornerDown g (pt r) m (pt r m) := by
  rw [hornerDown_top g (fun i => ∑ r ∈ rounds, pt r i)]
  simp only [hornerDown_top, smul_sum]
  exact sum_comm

end Group

namespace StickyOps
variable {S Q A : Type*} [AddCommGroup A] (o : StickyOps S Q A)

/-- The loop over columns on an accumulator. -/
def runDown (g : ℕ → ℕ) (q : ℕ → Q) : (m : ℕ) → S → S
  | 0, s => s
  | i + 1, s => runDown g q i (o.step s (g i) (q i))

/-- STATUS: If `Z ≠ 0` at the end of the loop over the columns, the accumulator stands for the
value of Horner's rule in the group. -/
theorem runDown_exact (g : ℕ → ℕ) {q : ℕ → Q} {col : ℕ → A} (m : ℕ)
    (h : ∀ i < m, o.relQ (q i) (col i)) {s : S} (hz : ¬ o.zero (o.runDown g q m s)) :
    ¬ o.zero s ∧ ∀ P, o.rel s P → o.rel (o.runDown g q m s) (hornerDown g col m P) := by
  induction m generalizing s with
  | zero => exact ⟨hz, fun _ h => h⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (by omega)) (s := o.step s (g m) (q m)) hz
    obtain ⟨h3, h4⟩ := o.step_exact h1
    exact ⟨h3, fun P hP => h2 _ (h4 P _ hP (h m (by omega)))⟩

/-- STATUS: The loop of a verification stops before the last addition: if `Z ≠ 0` after the columns
above the lowest and the doublings of the lowest gap, the accumulator stands for the point that is
to be compared with minus column `0`. -/
theorem runDown_ending (g : ℕ → ℕ) {q : ℕ → Q} {col : ℕ → A} (m : ℕ)
    (h : ∀ i < m, o.relQ (q (i + 1)) (col (i + 1))) {s : S} {P : A} (hs : o.rel s P)
    (hz : ¬ o.zero (o.dbl^[g 0] (o.runDown (fun i => g (i + 1)) (fun i => q (i + 1)) m s))) :
    o.rel (o.dbl^[g 0] (o.runDown (fun i => g (i + 1)) (fun i => q (i + 1)) m s))
      ((2 : ℤ) ^ g 0 • hornerDown (fun i => g (i + 1)) (fun i => col (i + 1)) m P) := by
  obtain ⟨h1, h2⟩ := o.iterate_dbl _ hz
  exact h2 _ ((o.runDown_exact _ m h h1).2 P hs)

end StickyOps

/-- STATUS: (Double-scalar multiplication on the curve) Start from the affine top column with `Z = 1` and run Jacobian
doublings and mixed additions over the affine columns of `a, b < n`. If `Z ≠ 0` at the end,
`(X / Z^2, Y / Z^3)` is the point `a G + b P`. -/
theorem doubleBase_jacobian (C : Curve) {a b : ℕ} (ha : a < C.n) (hb : b < C.n) (P : C.Point)
    (g : ℕ → ℕ) (m : ℕ) (q : ℕ → C.F × C.F)
    (hq : ∀ i ≤ m, IsAff ((sgn (makeOdd C.n a).2 * columnDigit (makeOdd C.n a).1 g m i) • C.G +
      (sgn (makeOdd C.n b).2 * columnDigit (makeOdd C.n b).1 g m i) • P) (q i).1 (q i).2)
    {X Y Z : C.F} (hr : (jacobianOps (-3) (C.b : C.F)).runDown g q m ((q m).1, (q m).2, 1) = (X, Y, Z))
    (hZ : Z ≠ 0) : IsAff ((a : ℤ) • C.G + (b : ℤ) • P) (X / Z ^ 2) (Y / Z ^ 3) := by
  have hn : C.n % 2 = 1 := C.n_prime.eq_two_or_odd.resolve_left C.two_lt_n.ne'
  have h := ((jacobianOps (-3) (C.b : C.F)).runDown_exact g m (fun i hi => hq i hi.le)
    (s := ((q m).1, (q m).2, 1)) (by rw [hr]; exact hZ)).2 _
    (by simpa [jacobianOps] using hq m le_rfl)
  rw [hr, hornerDown_doubleBase C.primeExponent hn ha hb C.G P g m fun _ _ => rfl] at h
  exact h

/-- In the group `ℤ`: `89 · 1 + 35 · 1000` by three columns with the gaps 3 and 2. -/
example : let g := fun i => [3, 2].getD i 0
    let col := fun i => columnDigit 89 g 2 i + columnDigit 35 g 2 i * 1000
    hornerDown g col 2 (col 2) = 35089 := by decide

end NistP.Vartime
