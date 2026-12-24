import ExactSeeds.Proof.LinesHidden
/-! # Witnesses for lines: codes that hide, codes that do not, and the chains of two circulant codes -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common Matrix ExactSeeds.Lines ExactSeeds.Proof
open scoped BigOperators

/-- Control: the rank condition is needed. If the columns of the dealers outside `C` lack full rank, the rows are not
uniform, whatever the known parts of the columns are. -/
theorem not_uniform_of_rank (m : ℕ) [Fact m.Prime] {P κ ι : Type} [Fintype κ] [Fintype ι] (c : Code P κ ι) (C : Finset P)
    (known : ι → ZMod m)
    (h : ((c.mod m).submatrix id (Subtype.val : {d // c.dealer d ∉ C} → ι)).rank ≠ Fintype.card κ) :
    (unif (ι → ZMod m)).map (fun r => c.mod m *ᵥ fun d => known d + if c.dealer d ∈ C then 0 else r d) ≠
      unif (κ → ZMod m) := fun e => h <| (rank_off_iff m c C).2 fun y => by
  have hy : c.mod m *ᵥ known + y ∈ (unif (κ → ZMod m)).support := PMF.mem_support_uniformOfFintype _
  rw [← e, PMF.mem_support_map_iff] at hy
  obtain ⟨r, -, hr⟩ := hy
  refine ⟨fun d => if c.dealer d ∈ C then 0 else r d, fun d hd => if_pos hd, add_left_cancel (a := c.mod m *ᵥ known) ?_⟩
  rw [← hr]
  exact (mulVec_add (c.mod m) known _).symm

/-- The code `(1, .., 1)` on `n` columns with distinct owners. -/
def ones (n : ℕ) : Code (Fin n) Unit (Fin n) := ⟨fun _ _ => 1, id⟩

/-- The code of leaders has `f + 1` columns, and it hides its row from the owners of any `f` of them. -/
theorem ones_hides (m f : ℕ) [Fact m.Prime] : (ones (f + 1)).Hides m f := (hides_iff m f _).2 fun C hC y => by
  obtain ⟨d, hd⟩ : ∃ d, d ∉ C := by
    by_contra h
    push Not at h
    have := card_le_card (show (univ : Finset (Fin (f + 1))) ⊆ C from fun d _ => h d)
    simp at this
    omega
  refine ⟨Pi.single d (y ()), fun e he => Pi.single_eq_of_ne (by rintro rfl; exact hd he) _, funext fun _ => ?_⟩
  simp [Code.mod, ones, mulVec, dotProduct, Matrix.map]

/-- Control: the owners of all columns know the row. -/
theorem ones_fails (m n : ℕ) [Fact m.Prime] : ¬ (ones n).Hides m n := fun h => by
  obtain ⟨r, h0, hr⟩ := (hides_iff m n _).1 h univ (by simp) fun _ => 1
  have : r = 0 := funext fun d => h0 d (mem_univ _)
  simpa [this] using congrFun hr ()

/-- Two rows on three dealers, `ξ₀ + ξ₁` and `ξ₁ + ξ₂`. -/
def twoRows : Code (Fin 3) (Fin 2) (Fin 3) := ⟨!![1, 1, 0; 0, 1, 1], id⟩

/-- Control: beside dealers 0 and 2 one column is hidden, each of the two rows reads it, and the rows are not uniform
together. -/
theorem twoRows_shows (m : ℕ) [Fact m.Prime] (known : Fin 3 → ZMod m) :
    (unif (Fin 3 → ZMod m)).map (fun r => twoRows.mod m *ᵥ fun d => known d +
      if twoRows.dealer d ∈ ({0, 2} : Finset (Fin 3)) then 0 else r d) ≠ unif (Fin 2 → ZMod m) := by
  have := not_uniform_of_rank m twoRows {0, 2} known fun h => by
    obtain ⟨r, h0, hr⟩ := (rank_off_iff m twoRows {0, 2}).1 h ![0, 1]
    have a := congrFun hr 0
    have b := congrFun hr 1
    simp [Code.mod, twoRows, mulVec, dotProduct, Fin.sum_univ_three, h0 0 (by simp [twoRows]), h0 2 (by simp [twoRows])]
      at a b
    exact zero_ne_one (a.symm.trans b)
  convert this

/-- The same code hides both rows from any one dealer. -/
theorem twoRows_hides (m : ℕ) [Fact m.Prime] : twoRows.Hides m 1 := (hides_iff m 1 _).2 fun C hC y => by
  obtain ⟨d, hd⟩ := card_le_one_iff_subset_singleton.1 hC
  have h (e : Fin 3) (he : twoRows.dealer e ∈ C) : e = d := mem_singleton.1 (hd he)
  fin_cases d
  · refine ⟨![0, y 0, y 1 - y 0], fun e he => by rw [h e he]; rfl, funext fun i => ?_⟩
    fin_cases i <;> simp [Code.mod, twoRows, mulVec, dotProduct, Fin.sum_univ_three]
  · refine ⟨![y 0, 0, y 1], fun e he => by rw [h e he]; rfl, funext fun i => ?_⟩
    fin_cases i <;> simp [Code.mod, twoRows, mulVec, dotProduct, Fin.sum_univ_three]
  · refine ⟨![y 0 - y 1, y 1, 0], fun e he => by rw [h e he]; rfl, funext fun i => ?_⟩
    fin_cases i <;> simp [Code.mod, twoRows, mulVec, dotProduct, Fin.sum_univ_three]

/-- For any `f` leaders, the other sets of `f` parties can be cut into groups, each for a leader that its sets lack. -/
theorem groups_exist (P : Type) [Fintype P] [Nonempty P] (f : ℕ) (L : Finset P) (hL : #L = f) :
    ∃ group : Finset P → P, ∀ T, #T = f → T ≠ L → group T ∈ L ∧ group T ∉ T := by
  have h := (leaders 2 P Unit f (fun _ => L) L (fun _ => hL) hL).1 ()
  choose! group h1 h2 using h
  exact ⟨group, fun T a b => ⟨h1 T a b, h2 T a b⟩⟩

/-- The premises of absorbing a value can be met by numbers below the modulus, for a code with no negative entry and
an invertible part `S`. -/
theorem absorb_met (m : ℕ) [NeZero m] {P κ ι : Type} [Fintype κ] [Fintype ι] (c : Code P κ ι) (S : κ ↪ ι)
    (h : ∀ i d, 0 ≤ c.E i d) (D : κ → ZMod m) (ξ : ι → ZMod m) : ∃ (V : ι → ℕ) (T : κ → ℕ), (∀ d, V d < m) ∧
      (∀ d, (V d : ZMod m) =
        ξ d + Function.extend S (((c.mod m).submatrix id S)⁻¹ *ᵥ (D - fun _ => ((0 : ℤ) : ZMod m))) 0 d) ∧
      ∀ i, (T i : ℤ) = ∑ d, c.E i d * V d + 0 :=
  ⟨fun _ => ZMod.val _, fun _ => Int.toNat _, fun _ => ZMod.val_lt _, fun _ => ZMod.natCast_zmod_val _, fun i =>
    Int.toNat_of_nonneg (add_nonneg (sum_nonneg fun d _ => mul_nonneg (h i d) (Nat.cast_nonneg _)) le_rfl)⟩

/-- With leaders, one column takes the public value: its part of the code is the identity. -/
theorem ones_part (m f : ℕ) [DecidableEq Unit] :
    IsUnit (((ones (f + 1)).mod m).submatrix id (⟨fun _ => Fin.last f, fun _ _ _ => rfl⟩ : Unit ↪ Fin (f + 1))).det := by
  simp [Code.mod, ones, Matrix.map]

/-- The columns of the part `x₁` of a circulant code. -/
def firstPart (M t : ℕ) : ZMod M ↪ Option (Fin t) × ZMod M := ⟨fun i => (none, i), fun _ _ h => congrArg Prod.snd h⟩

/-- In a circulant code the part `x₁` is the identity, so it can take the public value. -/
theorem circulant_part {M t : ℕ} [NeZero M] (s : ZMod M) (l : List (ZMod M × ℤ)) (r : Fin t → ZMod M) (m : ℕ)
    [DecidableEq (ZMod M)] : IsUnit (((Lines.circulant s l r).mod m).submatrix id (firstPart M t)).det := by
  have : ((Lines.circulant s l r).mod m).submatrix id (firstPart M t) = 1 := by
    ext i j
    show ((@ite ℤ (i = j) (ZMod.decidableEq M i j) 1 0 : ℤ) : ZMod m) = _
    by_cases h : i = j <;> simp [one_apply, h]
  rw [this, det_one]
  exact isUnit_one

/-- The code for nine parties has no negative entry. -/
theorem code9_nonneg : ∀ i d, 0 ≤ code9.E i d := by
  have : ∀ (i : Fin 9) (u : Option (Fin 1)) (j : Fin 9), 0 ≤ code9.E i (u, j) := by decide +kernel
  exact fun i d => this i d.1 d.2

/-- Among nine parties, for all residues `ξ` and each public `D`, there are numbers below the modulus with ties `V ≡ ξ + Δ`,
where `Δ` is 0 off the part `x₁`, whose rows are `E ξ + D`. -/
theorem absorb_code9 (m : ℕ) [NeZero m] (D : ZMod 9 → ZMod m) (ξ : Option (Fin 1) × ZMod 9 → ZMod m) :
    ∃ (V : Option (Fin 1) × ZMod 9 → ℕ) (T : ZMod 9 → ℕ), (∀ d, V d < m) ∧ (∀ j, (V (some 0, j) : ZMod m) = ξ (some 0, j)) ∧
      (∀ i, (T i : ℤ) = ∑ d, code9.E i d * V d) ∧ ∀ i, (T i : ZMod m) = (code9.mod m *ᵥ ξ) i + D i := by
  obtain ⟨V, T, h1, h2, h3⟩ := absorb_met m code9 (firstPart 9 1) code9_nonneg D ξ
  refine ⟨V, T, h1, fun j => ?_, fun i => by rw [h3, add_zero],
    absorb m _ _ _ code9 (firstPart 9 1) (fun _ => 0) D ξ V T (@circulant_part 9 1 _ _ _ _ m (_)) h2 h3⟩
  rw [h2, Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)]
  simp

/-- With leaders, the numbers of the leaders keep their residues, the last summand takes `D`, and the sum is `∑ ξ + D`. -/
theorem absorb_ones (m f : ℕ) [NeZero m] (D : ZMod m) (ξ : Fin (f + 1) → ZMod m) :
    ∃ V : Fin (f + 1) → ℕ, (∀ d, V d < m) ∧ (∀ d : Fin f, (V d.castSucc : ZMod m) = ξ d.castSucc) ∧
      ((∑ d, V d : ℕ) : ZMod m) = ∑ d, ξ d + D := by
  obtain ⟨V, T, h1, h2, h3⟩ := absorb_met m (ones (f + 1)) ⟨fun _ => Fin.last f, fun _ _ _ => rfl⟩
    (fun _ _ => zero_le_one) (fun _ => D) ξ
  have h := absorb m _ _ _ (ones (f + 1)) _ (fun _ => 0) (fun _ => D) ξ V T (@ones_part m f (_)) h2 h3 ()
  have e : T () = ∑ d, V d := by
    have := h3 ()
    simp only [ones, one_mul, add_zero] at this
    exact_mod_cast this
  refine ⟨V, h1, fun d => ?_, ?_⟩
  · rw [h2, Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; exact (Fin.castSucc_lt_last d).ne' ha)]
    simp
  · rw [← e, h]
    simp [Code.mod, ones, mulVec, dotProduct, Matrix.map]
end ExactSeeds.Witness
