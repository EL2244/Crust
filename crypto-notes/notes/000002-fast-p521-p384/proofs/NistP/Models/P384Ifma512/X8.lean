import NistP.Models.Common.Regs
import NistP.Models.Common.Chars
import NistP.Formulas.Addition.ChainStartOpen2m2s
import NistP.Formulas.Addition.ChainAddOpen5m2s1d
import NistP.Formulas.Addition.DblAddXyzz19m4s
import NistP.Formulas.Addition.XyzzToAffine3m1s
import NistP.Scalar.CombData.P384Ifma512BaseX8

/-!
# P-384 with IFMA on 512-bit registers: eight at once of `[k] G`

One scalar a lane; the model is that of one lane. Two columns of 22 table entries are summed by mixed additions that
leave the y-coordinate as two factors; the result is twice the one column plus the other, affine. The model's tables
hold `(x, y)`; the stored tables hold `y` plus a constant, so that a complement negates it. The lanes share one
inversion, which is right if no lane's denominator is zero. For combs and their sources see `NistP.Scalar.Comb`, for the
shared inversion `NistP.Field.Batch`.
-/
namespace NistP.Models.P384Ifma512.X8
open NistP.Formulas NistP.Sched

/-- The number whose bits are the signs: `k + (2 ^ 386 - 1 + 3 n - 3 * 2 ^ 385) / 2`. -/
def signs (k : Nat) : Nat :=
  k + 0x7fffffffffffffffffffffffffffffffffffffffffffffffab14f442ee52c4cf0427148b6d08fb38636226203327be2c

/-- The tables in the order of the additions: 21, 20, 0, 1, .., 19. -/
def order (u : Nat) : Nat := if u < 2 then 21 - u else u - 2

/-- The bit positions of the teeth of table `c` in column `j`. -/
def places (c j : Nat) : List Nat :=
  (List.range (if c < 20 then 9 else 27 - c)).map fun v => (if c < 21 then 18 * c else 374) + 2 * v + j

/-- The last table has no sign. -/
def top (c j : Nat) : Sel := if c < 21 then .bit ((places c j).getLastD 0) else .one

def low (c j : Nat) : List Sel := (if c < 21 then (places c j).dropLast else places c j).map .bit

section Model
variable {F : Type} [CommRing F] (tab : ℕ → ℕ → F × F) (k j : ℕ)

def entry (u : ℕ) : F × F :=
  let s := (top (order u) j).eval (signs k)
  let e := tab (order u) (index (signs k) s (low (order u) j))
  (e.1, if s then e.2 else -e.2)

/-- The sum of the entries `0 .. u + 1` as `[X, r, q, ZZ, ZZZ]`, with `-Y = q r + ZZZ y` for the last entry's `y`. -/
def run : ℕ → List F
  | 0 => chain_start_open_2m2s.prog.eval [(entry tab k j 0).1, (entry tab k j 0).2, (entry tab k j 1).1, (entry tab k j 1).2]
  | u + 1 => chain_add_open_5m2s1d.prog.eval
      (run u ++ [(entry tab k j (u + 1)).2, (entry tab k j (u + 2)).1, (entry tab k j (u + 2)).2])

/-- The column as `[X, Y, ZZ, ZZZ]`. -/
def closed : List F :=
  let s := (run tab k j 20).getD
  [s 0 0, -(s 2 0 * s 1 0 + s 4 0 * (entry tab k j 21).2), s 3 0, s 4 0]

/-- What a lane inverts. -/
def baseZ : F := (dbl_add_xyzz_19m4s.prog.eval (closed tab k 1 ++ closed tab k 0)).getD 3 0

/-- `[k] G` in one lane. -/
def laneBase (inv : F → F) : List F :=
  let s := dbl_add_xyzz_19m4s.prog.eval (closed tab k 1 ++ closed tab k 0)
  xyzz_to_affine_3m1s.prog.eval (s ++ [inv (s.getD 3 0)])

end Model

variable {tab : ℕ → ℕ → P384.F × P384.F} {T : ℕ → ℕ → P384.Point} {k : ℕ}

private theorem steps_column : ∀ j < 2, ∀ u < 22,
    p384_ifma512_base_x8.steps[43 * (1 - j) + (2 * u - 1)]? =
      some (.look (order u) (top (order u) j) (low (order u) j)) ∧ order u < 22 ∧
    (low (order u) j).length = (p384_ifma512_base_x8.tables.getD (order u) default).low.length ∧
    (0 < u → p384_ifma512_base_x8.steps[43 * (1 - j) + 2 * u]? =
      some (.add (43 * (1 - j) + 2 * (u - 1)) (43 * (1 - j) + (2 * u - 1)))) := by decide +kernel

private theorem closed_spec (hs : p384_ifma512_base_x8.Safe T (signs k))
    (ht : ∀ c < 22, ∀ i < 2 ^ (p384_ifma512_base_x8.tables.getD c default).low.length,
      IsAff (T c i) (tab c i).1 (tab c i).2) {j : ℕ} (hj : j < 2) :
    ∃ X Y ZZ ZZZ, closed tab k j = [X, Y, ZZ, ZZZ] ∧
      Rep.xyzz (p384_ifma512_base_x8.reg T (signs k) (43 * (1 - j) + 42)) X Y ZZ ZZZ := by
  have en : ∀ u < 22, Rep.aff (p384_ifma512_base_x8.reg T (signs k) (43 * (1 - j) + (2 * u - 1)))
      (entry tab k j u).1 (entry tab k j u).2 := fun u hu => by
    obtain ⟨l, c, n, -⟩ := steps_column j hj u hu
    have := ht _ c _ (n ▸ index_lt (signs k) ((top (order u) j).eval (signs k)) (low (order u) j))
    rw [Schedule.reg_look l]
    refine ⟨_, _, ?_, rfl, rfl⟩
    simp only [Schedule.looked, entry]
    split
    · exact this
    · exact this.neg
  have add := fun u (h0 : 0 < u) hu => Schedule.reg_add hs ((steps_column j hj u hu).2.2.2 h0) (by omega) (by omega)
  generalize p384_ifma512_base_x8.reg T (signs k) = ρ at *
  have all : ∀ u ≤ 20, ∃ X r q ZZ ZZZ, run tab k j u = [X, r, q, ZZ, ZZZ] ∧
      Rep.chainRQ (ρ (43 * (1 - j) + 2 * (u + 1))) X r q ZZ ZZZ
        (entry tab k j (u + 1)).2 := by
    intro u
    induction u with
    | zero =>
      intro _
      obtain ⟨e, o⟩ := add 1 (by omega) (by omega)
      obtain ⟨X, r, q, ZZ, ZZZ, ε⟩ := chain_start_open_2m2s.shape (entry tab k j 0).1 (entry tab k j 0).2
        (entry tab k j 1).1 (entry tab k j 1).2
      have := chain_start_open_2m2s.correct two_ne384 three_ne384 (en 0 (by omega)) (en 1 (by omega)) ε o.ne o.ne_neg
      exact ⟨_, _, _, _, _, ε, (e.trans rfl : ρ (43 * (1 - j) + 2 * (0 + 1)) = _) ▸ this⟩
    | succ u ih =>
      intro hu
      obtain ⟨X, r, q, ZZ, ZZZ, es, h⟩ := ih (by omega)
      obtain ⟨e, o⟩ := add (u + 2) (by omega) (by omega)
      obtain ⟨X', r', q', ZZ', ZZZ', ε⟩ := chain_add_open_5m2s1d.shape X r q ZZ ZZZ (entry tab k j (u + 1)).2
        (entry tab k j (u + 2)).1 (entry tab k j (u + 2)).2
      have := chain_add_open_5m2s1d.correct two_ne384 three_ne384 h (en (u + 2) (by omega)) ε o.ne o.ne_neg
      exact ⟨_, _, _, _, _, by rw [run, es]; exact ε, (e.trans rfl : ρ (43 * (1 - j) + 2 * (u + 1 + 1)) = _) ▸ this⟩
  obtain ⟨X, r, q, ZZ, ZZZ, es, h⟩ := all 20 le_rfl
  refine ⟨X, -(q * r + ZZZ * (entry tab k j 21).2), ZZ, ZZZ, by rw [closed, es]; rfl, ?_⟩
  obtain ⟨x, y, a, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨x, y, a, h₁, h₂, h₃, by linear_combination -h₄⟩

/-- STATUS: P-384, IFMA on 512-bit registers, eight at once: if the 22 tables hold the right multiples of `H = G / 2`, then for
every `1 ≤ k < n` what a lane of the fixed-base model inverts is not zero, and if `inv` inverts it, the lane gives the
affine coordinates of `[k] G`. This is what an inversion shared among the lanes needs. -/
theorem laneBase_shared {H : P384.Point} (hH : (2 : ℤ) • H = P384.G) (hT : p384_ifma512_base_x8.TablesOk H T)
    (ht : ∀ c < 22, ∀ i < 2 ^ (p384_ifma512_base_x8.tables.getD c default).low.length,
      IsAff (T c i) (tab c i).1 (tab c i).2) (h0 : 0 < k) (hk : k < P384.n) (inv : P384.F → P384.F) :
    baseZ tab k ≠ 0 ∧ (inv (baseZ tab k) * baseZ tab k = 1 →
      ∃ x y, laneBase tab k inv = [x, y] ∧ IsAff (k • P384.G) x y) := by
  obtain ⟨out, hs⟩ := p384_ifma512_base_x8.certified.fixedBase P384 H T hH hT k h0 hk
  replace hs : p384_ifma512_base_x8.Safe T (signs k) := hs List.not_mem_nil
  replace out : p384_ifma512_base_x8.reg T (signs k) 87 = k • P384.G := (one_smul ℤ _).symm.trans out
  obtain ⟨X₁, Y₁, A₁, B₁, e₁, h₁⟩ := closed_spec hs ht (by omega : 1 < 2)
  obtain ⟨X₀, Y₀, A₀, B₀, e₀, h₀⟩ := closed_spec hs ht (by omega : 0 < 2)
  obtain ⟨d, -⟩ := Schedule.reg_dbl hs (i := 86) (a := 42) (by decide +kernel) (by omega)
  obtain ⟨v, o⟩ := Schedule.reg_add hs (i := 87) (a := 86) (b := 85) (by decide +kernel) (by omega) (by omega)
  generalize p384_ifma512_base_x8.reg T (signs k) = ρ at *
  rw [d, ← two_zsmul] at v o
  obtain ⟨X, Y, A, B, ε⟩ := dbl_add_xyzz_19m4s.shape X₁ Y₁ A₁ B₁ X₀ Y₀ A₀ B₀
  have h := dbl_add_xyzz_19m4s.correct two_ne384 three_ne384 h₁ h₀ ε o.left_ne o.symm.ne
    (by rw [neg_zsmul]; exact o.symm.ne_neg)
  rw [laneBase, baseZ, e₁, e₀]
  rw [show [X₁, Y₁, A₁, B₁] ++ [X₀, Y₀, A₀, B₀] = [X₁, Y₁, A₁, B₁, X₀, Y₀, A₀, B₀] from rfl, ε]
  refine ⟨fun (c : B = 0) => ?_, fun (hi : inv B * B = 1) => ?_⟩
  · obtain ⟨_, _, -, hA, e, -⟩ := h
    exact pow_ne_zero 3 hA (by rw [e, c]; norm_num)
  obtain ⟨x, y, ε'⟩ := xyzz_to_affine_3m1s.shape X Y A B (inv B)
  obtain ⟨_, _, a, rfl, rfl⟩ := xyzz_to_affine_3m1s.correct two_ne384 three_ne384 h ε' (eq_inv_of_mul_eq_one_left hi)
  exact ⟨_, _, ε', by rw [← out, v]; exact a⟩

/-- STATUS: P-384, IFMA on 512-bit registers, eight at once: if the 22 tables hold the right multiples of `H = G / 2`, a lane
of the fixed-base model, with the inverse of the field, gives the affine coordinates of `[k] G` for every `1 ≤ k < n`.
-/
theorem laneBase_correct {H : P384.Point} (hH : (2 : ℤ) • H = P384.G) (hT : p384_ifma512_base_x8.TablesOk H T)
    (ht : ∀ c < 22, ∀ i < 2 ^ (p384_ifma512_base_x8.tables.getD c default).low.length,
      IsAff (T c i) (tab c i).1 (tab c i).2) (h0 : 0 < k) (hk : k < P384.n) :
    ∃ x y, laneBase tab k (·⁻¹) = [x, y] ∧ IsAff (k • P384.G) x y :=
  have h := laneBase_shared hH hT ht h0 hk (·⁻¹)
  h.2 (inv_mul_cancel₀ h.1)

end NistP.Models.P384Ifma512.X8
