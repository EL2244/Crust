import Sylvanite.Spec.Lemmas.Math.Sampler.BasicMore
import Sylvanite.Spec.Math.Projection.Defs
/-!
When 4 divides the rows and 8 the columns, `bin1Matrix` has independent entries, each the difference of two uniform
bits; the bit-pair extraction is a bijection.
-/
open PMF ENNReal
namespace Sylvanite.Sampler

/-- The first bit minus the second. -/
def pairDiff (b : Bool × Bool) : ℤ := (b.1.toNat : ℤ) - b.2.toNat

theorem isBin1_pairDiff : Math.Projection.IsBin1 pairDiff :=
  ⟨inferInstance, by decide, by decide, by decide⟩

/-- The two bits of the words `s` that give entry `(i, j)`. -/
def pairAt (s : ℕ → Word) (cols i j : ℕ) : Bool × Bool :=
  let b := i / 4 * cols + j
  let k := 4 * (b % 8) + i % 4
  ((s (b / 8)).getLsbD (2 * k), (s (b / 8)).getLsbD (2 * k + 1))

/-- The bit pairs of all entries. -/
def pairs (rows cols : ℕ) (w : Fin (rows / 4 * (cols / 8)) → Word) :
    Fin rows → Fin cols → Bool × Bool := fun i j => pairAt (extend w) cols i j

theorem pairs_bijective {rows cols : ℕ} (hr : 4 ∣ rows) (hc : 8 ∣ cols) :
    Function.Bijective (pairs rows cols) := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨c, rfl⟩ := hc
  have ea : 4 * a / 4 = a := by omega
  have ec : 8 * c / 8 = c := by omega
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro w w' h
    funext n
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    have hn : n.val < a * c := by simpa [ea, ec] using n.2
    have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    set b := 8 * n.val + z / 8 with hb
    have hg : b / (8 * c) < a := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : a * (8 * c) = 8 * (a * c) := by ring
      omega
    have h1 := congrFun (congrFun h ⟨4 * (b / (8 * c)) + z % 8 / 2, by omega⟩)
      ⟨b % (8 * c), Nat.mod_lt _ (by omega)⟩
    have e1 : (4 * (b / (8 * c)) + z % 8 / 2) / 4 = b / (8 * c) := by omega
    have e2 : (4 * (b / (8 * c)) + z % 8 / 2) % 4 = z % 8 / 2 := by omega
    have e3 : b / 8 = n.val := by omega
    have e4 : b % 8 = z / 8 := by omega
    simp only [pairs, pairAt, e1, e2, Nat.div_add_mod', e3, e4, extend, n.2, dif_pos, Fin.eta,
      Prod.mk.injEq] at h1
    rcases Nat.mod_two_eq_zero_or_one z with hz2 | hz2
    · rw [show z = 2 * (4 * (z / 8) + z % 8 / 2) by omega]; exact h1.1
    · rw [show z = 2 * (4 * (z / 8) + z % 8 / 2) + 1 by omega]; exact h1.2
  · have hw : Fintype.card Word = 2 ^ 64 := by
      rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, hw, ea, ec]
    rw [show 2 * 2 = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul, ← pow_mul]
    exact congrArg (2 ^ ·) (by ring)

/-- Uniform words give independent uniform bit pairs, one for each entry. -/
theorem uniform_map_pairs {rows cols : ℕ} (hr : 4 ∣ rows) (hc : 8 ∣ cols) :
    (uniformOfFintype (Fin (rows / 4 * (cols / 8)) → Word)).map (pairs rows cols) =
      uniformOfFintype (Fin rows → Fin cols → Bool × Bool) :=
  uniform_map_equiv (Equiv.ofBijective _ (pairs_bijective hr hc))

/-- On a stream, the matrix holds `bin1Entry`. -/
theorem run_bin1Matrix {rows cols : ℕ} (hr : 4 ∣ rows) (hc : 8 ∣ cols) (s : ℕ → Word) :
    ((bin1Matrix rows cols).run s).1 =
      Matrix.of fun (i : Fin rows) (j : Fin cols) => bin1Entry s cols i j := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨c, rfl⟩ := hc
  rw [bin1Matrix, run_bind, run_words]
  ext i j
  have hi := i.2
  have hj := j.2
  have : (i.val / 4 * (8 * c) + j.val) / 8 < 4 * a / 4 * (8 * c / 8) := by
    rw [show 4 * a / 4 = a by omega, show 8 * c / 8 = c by omega]
    have h1 : (i.val / 4 + 1) * c ≤ a * c := Nat.mul_le_mul_right _ (by omega)
    have h2 : i.val / 4 * (8 * c) = 8 * (i.val / 4 * c) := by ring
    rw [Nat.add_mul] at h1
    omega
  show bin1 (List.getD _ _ _) _ = bin1 _ _
  rw [List.getD_eq_getElem _ _ (by simpa using this), List.getElem_ofFn]

/-- The entries are independent, each `pairDiff` of a uniform pair of bits. -/
theorem dist_bin1Matrix {rows cols : ℕ} (hr : 4 ∣ rows) (hc : 8 ∣ cols) :
    (bin1Matrix rows cols).dist =
      (uniformOfFintype (Fin rows → Fin cols → Bool × Bool)).map
        fun ρ => Matrix.of fun i j => pairDiff (ρ i j) := by
  rw [← (reads_bin1Matrix rows cols).uniform_run le_rfl, ← uniform_map_pairs hr hc, map_comp]
  simp only [run_bin1Matrix hr hc]; rfl

end Sylvanite.Sampler
