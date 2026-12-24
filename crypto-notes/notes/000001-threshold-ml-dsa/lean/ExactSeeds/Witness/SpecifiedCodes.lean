import ExactSeeds.Witness.Dealings
/-! # Witnesses for lines: the circulant codes for 5 of 11, 6 of 13, 7 of 15 and 8 of 21 parties

`Lines.code13` is a matrix with four rows. The specification takes a circulant code at 13 parties, as at 9, 11, 15, 17 and 25. The code for 21
stands in Table 1 of proofs/yedoma.md alone. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common ExactSeeds.Proof Lines

/-- `x₁ + X (1 + X) (1 + X) (1 + X^3) x₂` for eleven parties. -/
def cycle11 := circulant (M := 11) 1 [(1, 1), (1, 1), (3, 1)] ![0]
/-- `x₁ + X^2 (1 + X) (1 + X) (1 + X^3) x₂` for thirteen parties. -/
def cycle13 := circulant (M := 13) 2 [(1, 1), (1, 1), (3, 1)] ![0]
/-- `x₁ + X^2 (1 + X) (1 - X^2) (x₂ + X^3 x₃)` for fifteen parties. -/
def cycle15 := circulant (M := 15) 2 [(1, 1), (2, -1)] ![0, 3]
/-- `x₁ + X^8 (1 - X) (1 - X^5) (1 + X^9) x₂` for twenty-one parties. -/
def cycle21 := circulant (M := 21) 8 [(1, -1), (5, -1), (9, 1)] ![0]
theorem paced11 : Rank.paced 600 2 11 5 11 0 (Rank.rows (M := 10) 600 (circulant 1 [(1, 1), (1, 1), (3, 1)] ![0])) = true := by
  decide +kernel
theorem paced13 : Rank.paced 600 2 13 6 13 0 (Rank.rows (M := 12) 600 (circulant 2 [(1, 1), (1, 1), (3, 1)] ![0])) = true := by
  decide +kernel
theorem paced15 : Rank.paced 600 3 15 7 15 0 (Rank.rows (M := 14) 600 (circulant 2 [(1, 1), (2, -1)] ![0, 3])) = true := by
  decide +kernel
theorem paced21 : Rank.paced 800 2 21 8 21 0 (Rank.rows (M := 20) 800 (circulant 8 [(1, -1), (5, -1), (9, 1)] ![0])) = true := by
  decide +kernel
/-- The codes hide their rows from 5 of 11, 6 of 13, 7 of 15 and 8 of 21 parties, modulo `q` and modulo `p`. -/
theorem specifiedRanks : (cycle11.Hides q 5 ∧ cycle11.Hides 1021 5) ∧ (cycle13.Hides q 6 ∧ cycle13.Hides 1021 6) ∧
    (cycle15.Hides q 7 ∧ cycle15.Hides 1021 7) ∧ cycle21.Hides q 8 ∧ cycle21.Hides 1021 8 :=
  haveI := Rank.primeQ
  ⟨⟨Rank.hides_of_paced (M := 10) Rank.zeroQ _ _ _ (by decide +kernel) paced11,
      Rank.hides_of_paced (M := 10) Rank.zeroP _ _ _ (by decide +kernel) paced11⟩,
    ⟨Rank.hides_of_paced (M := 12) Rank.zeroQ _ _ _ (by decide +kernel) paced13,
      Rank.hides_of_paced (M := 12) Rank.zeroP _ _ _ (by decide +kernel) paced13⟩,
    ⟨Rank.hides_of_paced (M := 14) Rank.zeroQ _ _ _ (by decide +kernel) paced15,
      Rank.hides_of_paced (M := 14) Rank.zeroP _ _ _ (by decide +kernel) paced15⟩,
    Rank.hides_of_paced (M := 20) Rank.zeroQ _ _ _ (by decide +kernel) paced21,
    Rank.hides_of_paced (M := 20) Rank.zeroP _ _ _ (by decide +kernel) paced21⟩

/-- The chain for row `i` of `x₁ + X^s (1 + X) (1 + X) (1 + X^3) x₂`. Each factor costs one addition, and `x₁` enters last. -/
def chainCube {M : ℕ} (s i : ZMod M) : Chain (Option (Fin 1) × ZMod M) :=
  let u (j : ZMod M) : Chain (Option (Fin 1) × ZMod M) := .add (.col (some 0, j)) (.col (some 0, j - 1))
  let v (j : ZMod M) : Chain (Option (Fin 1) × ZMod M) := .add (u j) (u (j - 1))
  .add (.col (none, i)) (.add (v (i - s)) (v (i - s - 3)))
/-- The chain for row `i` among fifteen parties. -/
def chain15 (i : ZMod 15) : Chain (Option (Fin 2) × ZMod 15) :=
  let x (j : ZMod 15) : Chain (Option (Fin 2) × ZMod 15) := .add (.col (some 0, j)) (.col (some 1, j - 3))
  let u (j : ZMod 15) : Chain (Option (Fin 2) × ZMod 15) := .add (x j) (x (j - 1))
  .add (.col (none, i)) (.add (u (i - 2)) (.neg (u (i - 2 - 2))))
/-- The chain for row `i` among twenty-one parties. -/
def chain21 (i : ZMod 21) : Chain (Option (Fin 1) × ZMod 21) :=
  let u (j : ZMod 21) : Chain (Option (Fin 1) × ZMod 21) := .add (.col (some 0, j)) (.neg (.col (some 0, j - 1)))
  let v (j : ZMod 21) : Chain (Option (Fin 1) × ZMod 21) := .add (u j) (.neg (u (j - 5)))
  .add (.col (none, i)) (.add (v (i - 8)) (v (i - 8 - 9)))
theorem cycle11_forms (i : ZMod 11) : (chainCube 1 i).row = cycle11.E i ∧ (chainCube 1 i).most 23 / 2 ^ 23 = 8 ∧
    ((chainCube 1 i).most 10 + 1023 + 1) / 2 ^ 10 ≤ 19 := by
  have : ∀ (i : Fin 11) (u : Option (Fin 1)) (j : Fin 11), rowOf (chainCube (M := 11) 1 i) (u, j) = cycle11.E i (u, j) := by decide +kernel
  refine ⟨funext fun d => (row_eq _ d).trans (this i d.1 d.2), ?_, ?_⟩ <;> simp only [chainCube, Chain.most] <;> decide +kernel
theorem cycle13_forms (i : ZMod 13) : (chainCube 2 i).row = cycle13.E i ∧ (chainCube 2 i).most 23 / 2 ^ 23 = 8 ∧
    ((chainCube 2 i).most 10 + 1023 + 1) / 2 ^ 10 ≤ 19 := by
  have : ∀ (i : Fin 13) (u : Option (Fin 1)) (j : Fin 13), rowOf (chainCube (M := 13) 2 i) (u, j) = cycle13.E i (u, j) := by decide +kernel
  refine ⟨funext fun d => (row_eq _ d).trans (this i d.1 d.2), ?_, ?_⟩ <;> simp only [chainCube, Chain.most] <;> decide +kernel
theorem cycle15_forms (i : ZMod 15) : (chain15 i).row = cycle15.E i ∧ (chain15 i).most 23 / 2 ^ 23 = 8 ∧
    ((chain15 i).most 10 + 1023 + 1) / 2 ^ 10 ≤ 19 := by
  have : ∀ (i : Fin 15) (u : Option (Fin 2)) (j : Fin 15), rowOf (chain15 i) (u, j) = cycle15.E i (u, j) := by decide +kernel
  refine ⟨funext fun d => (row_eq _ d).trans (this i d.1 d.2), ?_, ?_⟩ <;> simp only [chain15, Chain.most] <;> decide +kernel
theorem cycle21_forms (i : ZMod 21) : (chain21 i).row = cycle21.E i ∧ (chain21 i).most 23 / 2 ^ 23 = 8 ∧
    ((chain21 i).most 10 + 1023 + 1) / 2 ^ 10 ≤ 19 := by
  have : ∀ (i : Fin 21) (u : Option (Fin 1)) (j : Fin 21), rowOf (chain21 i) (u, j) = cycle21.E i (u, j) := by decide +kernel
  refine ⟨funext fun d => (row_eq _ d).trans (this i d.1 d.2), ?_, ?_⟩ <;> simp only [chain21, Chain.most] <;> decide +kernel
theorem row_of {N f k K : ℕ} [NeZero K] {ι : Type} [Fintype ι] {code : Code (Fin N) (ZMod K) ι} {chain takes}
    (h : Serves code chain takes f k) (a : 2 * f + 1 ≤ N ∧ N ≤ 255 ∧ 2 ≤ k) : CodeRow N f k code chain takes := fun _ _ C hC => by
  obtain ⟨S, e, hS, -⟩ := setsExist C hC (by omega)
  obtain ⟨R, hR⟩ := h N S.H hS.2.1.le
  exact ⟨⟨allOf_valid a.1 a.2.1, rfl, rfl, layouts_cover⟩, a.2.2, S, (R · (.refl _)), e, hS, hR fun _ _ _ => .refl _⟩
/-- These codes serve, with four digits above digit 22. -/
theorem specifiedCodes : Serves cycle11 (chainCube 1) (firstPart 11 1) 5 4 ∧ Serves cycle13 (chainCube 2) (firstPart 13 1) 6 4 ∧
    Serves cycle15 chain15 (firstPart 15 2) 7 4 ∧ Serves cycle21 chain21 (firstPart 21 1) 8 4 :=
  ⟨serves_of (by norm_num) (by norm_num) cycle11_forms specifiedRanks.1 fun _ => circulant_part ..,
    serves_of (by norm_num) (by norm_num) cycle13_forms specifiedRanks.2.1 fun _ => circulant_part ..,
    serves_of (by norm_num) (by norm_num) cycle15_forms specifiedRanks.2.2.1 fun _ => circulant_part ..,
    serves_of (by norm_num) (by norm_num) cycle21_forms specifiedRanks.2.2.2 fun _ => circulant_part ..⟩
/-- Their rows of the table of codes meet the premises of the claims on real dealers. -/
theorem specifiedRows : CodeRow 11 5 4 cycle11 (chainCube 1) (firstPart 11 1) ∧ CodeRow 13 6 4 cycle13 (chainCube 2) (firstPart 13 1) ∧
    CodeRow 15 7 4 cycle15 chain15 (firstPart 15 2) ∧ CodeRow 21 8 4 cycle21 chain21 (firstPart 21 1) :=
  ⟨row_of specifiedCodes.1 (by norm_num), row_of specifiedCodes.2.1 (by norm_num), row_of specifiedCodes.2.2.1 (by norm_num),
    row_of specifiedCodes.2.2.2 (by norm_num)⟩
end ExactSeeds.Witness
