import NistP.Models.Common.Regs
import NistP.Models.Common.Chars
import NistP.Models.P384Avx2.Common
import NistP.Formulas.Shipped.SixteenEntriesFirst
import NistP.Formulas.Shipped.SixteenEntriesPair
import NistP.Formulas.Shipped.PairEndDoubledFrame
import NistP.Scalar.CombData.P384Ifma128BaseX8

/-!
# P-384 with IFMA on 128-bit registers: eight `[k] G` at once

One scalar a lane; the model is that of one lane. Three columns of sixteen entries; the sum so far is kept as a pair
of points that are still to be added. The lanes share one inversion, which is right if no lane's denominator is zero.
For combs and their sources see `NistP.Scalar.Comb`, for the shared inversion `NistP.Field.Batch`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.P384Ifma128.X8
open NistP.Formulas NistP.Sched P384Avx2

/-- The number whose bits are the signs of the comb, over `G / 2`. -/
def signs (k : Nat) : Nat := k + (2 ^ 384 - 1 - params384.n) / 2

/-- The tooth that gives the sign of the entry of table `m` in column `c`; `low` has those that give its number. -/
def top (c m : Nat) : Sel := .bit (3 * (8 * m + 7) + c)

def low (c m : Nat) : List Sel := (List.range 7).map fun t => .bit (3 * (8 * m + t) + c)

section Model
variable {F : Type} [CommRing F] (tx ty : ℕ → ℕ → F) (k : ℕ)

/-- What the sum of two affine points starts from: differences and negated sums of the coordinates. -/
def quad (a b : F × F) : List F := [b.1 - a.1, -(a.1 + b.1), a.2 - b.2, -(a.2 + b.2)]

/-- The entries of column `c` in neighbouring tables, as eight quads. -/
def quads (c : ℕ) : List F :=
  let e := fun m => look tx ty (signs k) m (top c m) (low c m)
  (List.range 8).flatMap fun i => quad (e (2 * i)) (e (2 * i + 1))

/-- Two points `[X, N]` and their common `Z`; their sum is that of the columns `2` down to `2 - i` by Horner's rule. -/
def pair : ℕ → List F
  | 0 => sixteen_entries_first.prog.eval (quads tx ty k 2)
  | i + 1 => sixteen_entries_pair.prog.eval (pair i ++ quads tx ty k (1 - i))

/-- `[X, N, 2 Z]` with `x = X / Z ^ 2` and `2 y = N / Z ^ 3`. -/
def laneSum : List F := pair_end_doubled_frame.prog.eval (pair tx ty k 2)

/-- `[x, y]` from `i = 1 / (2 Z)`. -/
def affine (X N i : F) : List F := [(2 * i) ^ 2 * X, (2 * i) ^ 2 * i * N]

/-- `[k] G` in one lane. -/
def laneBase (inv : F → F) : List F :=
  let s := laneSum tx ty k
  affine (s.getD 0 0) (s.getD 1 0) (inv (s.getD 2 0))

end Model

variable {tx ty : ℕ → ℕ → P384.F} {T : ℕ → ℕ → P384.Point} {k : ℕ}

private theorem steps_column : ∀ i < 3, let b := 31 * i
    (∀ m < 16, p384_ifma128_base_x8.steps[b + m]? = some (.look m (top (2 - i) m) (low (2 - i) m))) ∧
    (∀ j < 8, p384_ifma128_base_x8.steps[b + (16 + j)]? = some (.add (b + 2 * j) (b + (2 * j + 1)))) ∧
    (∀ j < 4, p384_ifma128_base_x8.steps[b + (24 + j)]? = some (.add (b + (16 + 2 * j)) (b + (17 + 2 * j)))) ∧
    (∀ j < 2, p384_ifma128_base_x8.steps[b + (28 + j)]? = some (.add (b + (24 + 2 * j)) (b + (25 + 2 * j)))) ∧
    p384_ifma128_base_x8.steps[b + 30]? = some (if i = 0 then .add 28 29 else .col (b - 1) (b + 28) (b + 29)) := by
  decide +kernel

/-- One column: either program is right for its two sums `U` and `V` of eight entries. -/
private theorem column_spec (hs : p384_ifma128_base_x8.Safe T (signs k)) (ht : ∀ m < 16, ∀ i < 128, IsAff (T m i) (tx m i) (ty m i))
    {i : ℕ} (hi : i < 3) :
    let U := p384_ifma128_base_x8.reg T (signs k) (31 * i + 28)
    let V := p384_ifma128_base_x8.reg T (signs k) (31 * i + 29)
    (∃ xC NC xD ND E, sixteen_entries_first.prog.eval (quads tx ty k (2 - i)) = [xC, NC, xD, ND, E] ∧
      Rep.jacN U xC NC E ∧ Rep.jacN V xD ND E) ∧
    ∀ {A B : P384.Point} {xA NA xB NB F}, Rep.jacN A xA NA F → Rep.jacN B xB NB F → AddOk A B → AddOk (A + B) U →
      AddOk (A + B) V → ∃ xC NC xD ND E, sixteen_entries_pair.prog.eval ([xA, NA, xB, NB, F] ++ quads tx ty k (2 - i)) =
        [xC, NC, xD, ND, E] ∧ Rep.jacN (A + B + U) xC NC E ∧ Rep.jacN (A + B + V) xD ND E := by
  obtain ⟨s₁, s₂, s₃, s₄, -⟩ := steps_column i hi
  have en : ∀ m < 16, Rep.aff (p384_ifma128_base_x8.reg T (signs k) (31 * i + m))
      (look tx ty (signs k) m (top (2 - i) m) (low (2 - i) m)).1 (look tx ty (signs k) m (top (2 - i) m) (low (2 - i) m)).2 :=
    fun m h => by
      rw [Schedule.reg_look (s₁ m h)]
      exact ⟨_, _, look_aff (ht m h), rfl, rfl⟩
  have o := fun j hj => Schedule.reg_add hs (s₂ j hj) (by omega) (by omega)
  have o' := fun j hj => Schedule.reg_add hs (s₃ j hj) (by omega) (by omega)
  have o'' := fun j hj => Schedule.reg_add hs (s₄ j hj) (by omega) (by omega)
  generalize p384_ifma128_base_x8.reg T (signs k) = r at *
  generalize 31 * i = b at *
  have en0 := en 0 (by omega); have en1 := en 1 (by omega); have en2 := en 2 (by omega); have en3 := en 3 (by omega)
  have en4 := en 4 (by omega); have en5 := en 5 (by omega); have en6 := en 6 (by omega); have en7 := en 7 (by omega)
  have en8 := en 8 (by omega); have en9 := en 9 (by omega); have en10 := en 10 (by omega); have en11 := en 11 (by omega)
  have en12 := en 12 (by omega); have en13 := en 13 (by omega); have en14 := en 14 (by omega); have en15 := en 15 (by omega)
  obtain ⟨v0, q0⟩ := o 0 (by omega)
  obtain ⟨v1, q1⟩ := o 1 (by omega)
  obtain ⟨v2, q2⟩ := o 2 (by omega)
  obtain ⟨v3, q3⟩ := o 3 (by omega)
  obtain ⟨v4, q4⟩ := o 4 (by omega)
  obtain ⟨v5, q5⟩ := o 5 (by omega)
  obtain ⟨v6, q6⟩ := o 6 (by omega)
  obtain ⟨v7, q7⟩ := o 7 (by omega)
  obtain ⟨w0, p0⟩ := o' 0 (by omega)
  obtain ⟨w1, p1⟩ := o' 1 (by omega)
  obtain ⟨w2, p2⟩ := o' 2 (by omega)
  obtain ⟨w3, p3⟩ := o' 3 (by omega)
  obtain ⟨u0, t0⟩ := o'' 0 (by omega)
  obtain ⟨u1, t1⟩ := o'' 1 (by omega)
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.add_zero] at v0 v1 v2 v3 v4 v5 v6 v7 q0 q1 q2 q3 q4 q5 q6 q7 w0 w1 w2 w3 p0 p1 p2 p3 u0 u1 t0 t1 en0
  simp only [w0, w1, w2, w3, v0, v1, v2, v3, v4, v5, v6, v7] at p0 p1 p2 p3 t0 t1 u0 u1
  have eU : r (b + 28) = r b + r (b + 1) + r (b + 2) + r (b + 3) + r (b + 4) + r (b + 5) + r (b + 6) + r (b + 7) := by
    rw [u0]; abel
  have eV : r (b + 29) = r (b + 8) + r (b + 9) + r (b + 10) + r (b + 11) + r (b + 12) + r (b + 13) + r (b + 14) + r (b + 15) := by
    rw [u1]; abel
  dsimp only
  rw [eU, eV]
  refine ⟨?_, fun hA hB o₁ o₂ o₃ => ?_⟩
  · obtain ⟨_, _, _, _, _, ε⟩ := sixteen_entries_first.shape (𝔽 := P384.F) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨_, _, _, _, _, ε, sixteen_entries_first.correct two_ne384 three_ne384
      en0 en1 en2 en3 en4 en5 en6 en7 en8 en9 en10 en11 en12 en13 en14 en15
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε
      q0.ne q0.ne_neg q1.ne q1.ne_neg q2.ne q2.ne_neg q3.ne q3.ne_neg q4.ne q4.ne_neg q5.ne q5.ne_neg q6.ne q6.ne_neg q7.ne q7.ne_neg
      p0.ne (ne_by p0.ne_neg) p1.ne (ne_by p1.ne_neg) p2.ne (ne_by p2.ne_neg) p3.ne (ne_by p3.ne_neg)
      (ne_by t0.ne) (ne_by t0.ne_neg) (ne_by t1.ne) (ne_by t1.ne_neg)⟩
  · obtain ⟨_, _, _, _, _, ε⟩ := sixteen_entries_pair.shape (𝔽 := P384.F) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨hC, hD⟩ := sixteen_entries_pair.correct two_ne384 three_ne384 hA hB
      en0 en1 en2 en3 en4 en5 en6 en7 en8 en9 en10 en11 en12 en13 en14 en15
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε
      q0.ne q0.ne_neg q1.ne q1.ne_neg q2.ne q2.ne_neg q3.ne q3.ne_neg q4.ne q4.ne_neg q5.ne q5.ne_neg q6.ne q6.ne_neg q7.ne q7.ne_neg
      p0.ne (ne_by p0.ne_neg) p1.ne (ne_by p1.ne_neg) p2.ne (ne_by p2.ne_neg) p3.ne (ne_by p3.ne_neg)
      (ne_by t0.ne) (ne_by t0.ne_neg) (ne_by t1.ne) (ne_by t1.ne_neg)
      o₁.ne o₁.ne_neg o₂.ne (ne_by o₂.ne_neg) o₃.ne (ne_by o₃.ne_neg)
    refine ⟨_, _, _, _, _, ε, ?_, ?_⟩
    · convert hC using 1; abel
    · convert hD using 1; abel

private theorem pair_spec (hs : p384_ifma128_base_x8.Safe T (signs k)) (ht : ∀ m < 16, ∀ i < 128, IsAff (T m i) (tx m i) (ty m i)) :
    ∀ i < 3, ∃ A B xA NA xB NB F, pair tx ty k i = [xA, NA, xB, NB, F] ∧ Rep.jacN A xA NA F ∧ Rep.jacN B xB NB F ∧
      AddOk A B ∧ p384_ifma128_base_x8.reg T (signs k) (31 * i + 30) = A + B
  | 0, h => by
    obtain ⟨_, _, _, _, _, ε, hA, hB⟩ := (column_spec hs ht h).1
    obtain ⟨e, o⟩ := Schedule.reg_add hs (steps_column 0 h).2.2.2.2 (by omega) (by omega)
    exact ⟨_, _, _, _, _, _, _, ε, hA, hB, o, e⟩
  | i + 1, h => by
    obtain ⟨A, B, _, _, _, _, _, es, hA, hB, o, e⟩ := pair_spec hs ht i (by omega)
    obtain ⟨e', o₁, o₂, o₃⟩ := Schedule.reg_col hs (steps_column (i + 1) h).2.2.2.2 (by omega) (by omega) (by omega)
    rw [show 31 * (i + 1) - 1 = 31 * i + 30 by omega, e] at e' o₁ o₂ o₃
    obtain ⟨_, _, _, _, _, ε, hC, hD⟩ := (column_spec hs ht h).2 hA hB o o₁ o₂
    exact ⟨_, _, _, _, _, _, _, by rw [pair, es, show 1 - i = 2 - (i + 1) by omega]; exact ε, hC, hD, o₃, e'⟩

/-- STATUS: P-384, IFMA on 128-bit registers, eight at once: if sixteen tables hold the multiples of `H = G / 2` that the schedule
names, then for every `1 ≤ k < n` a lane of the model gives `[X, N, 2 Z]` with `Z ≠ 0`, and `[k] G = (x, y)` has
`x = X / Z ^ 2` and `2 y = N / Z ^ 3`. -/
theorem laneSum_correct {H : P384.Point} (hH : (2 : ℤ) • H = P384.G) (hT : p384_ifma128_base_x8.TablesOk H T)
    (ht : ∀ m < 16, ∀ i < 128, IsAff (T m i) (tx m i) (ty m i)) (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X N Z, laneSum tx ty k = [X, N, 2 * Z] ∧ Rep.jacN (k • P384.G) X N Z := by
  obtain ⟨out, hs⟩ := p384_ifma128_base_x8.certified.fixedBase P384 H T hH hT k h0 hk
  obtain ⟨A, B, xA, NA, xB, NB, F, es, hA, hB, o, e⟩ := pair_spec (hs List.not_mem_nil) ht 2 (by omega)
  have hh : 2 * (2⁻¹ : P384.F) = 1 := mul_inv_cancel₀ two_ne384
  obtain ⟨X, N, D, ε⟩ := pair_end_doubled_frame.shape xA NA xB NB F
  have := pair_end_doubled_frame.correct two_ne384 three_ne384 hh hA hB ε o.ne o.ne_neg
  refine ⟨X, N, D * 2⁻¹, by rw [laneSum, es, ε, mul_left_comm, hh, mul_one], ?_⟩
  rwa [← e, show p384_ifma128_base_x8.reg T (signs k) (31 * 2 + 30) = k • P384.G from (one_smul ℤ _).symm.trans out] at this

/-- STATUS: P-384, IFMA on 128-bit registers, eight at once: if `inv` inverts every non-zero element and sixteen tables hold the
multiples of `H = G / 2` that the schedule names, a lane of the model gives the affine coordinates of `[k] G` for every
`1 ≤ k < n`. -/
theorem laneBase_correct {inv : P384.F → P384.F} (hi : ∀ a ≠ 0, inv a * a = 1) {H : P384.Point}
    (hH : (2 : ℤ) • H = P384.G) (hT : p384_ifma128_base_x8.TablesOk H T)
    (ht : ∀ m < 16, ∀ i < 128, IsAff (T m i) (tx m i) (ty m i)) (h0 : 0 < k) (hk : k < P384.n) :
    ∃ x y, laneBase tx ty k inv = [x, y] ∧ IsAff (k • P384.G) x y := by
  obtain ⟨X, N, F, e, x, y, a, hF, rfl, rfl⟩ := laneSum_correct hH hT ht h0 hk
  have := hi _ (mul_ne_zero two_ne384 hF)
  refine ⟨x, y, ?_, a⟩
  simp only [laneBase, e, List.getD_cons_zero, List.getD_cons_succ, affine, List.cons.injEq, and_true]
  generalize inv (2 * F) = j at this ⊢
  exact ⟨by linear_combination x * (2 * j * F + 1) * this,
    by linear_combination y * ((2 * j * F) ^ 2 + 2 * j * F + 1) * this⟩

end NistP.Models.P384Ifma128.X8
