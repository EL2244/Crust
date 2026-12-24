import Refine.Rime87.Witness.Values
/-! # Rows at which toy functions give a whole honest run -/
namespace Rime.Mldsa87.MaskedForm.Tie.Witness.Whole
open Common Finset Rime.Lemmas.Sampler

/-- The bytes of F that make a piece zero. -/
def pieceByte (d : PieceDist) (c : ℕ) (i : Fin 136) : Fin 256 := if d = .uniform then 0x22 else if c % 7 = 0 ∧ i.val < 60 then 0 else 255
/-- What a run needs of a row: the piece zero is drawn and passes the key check, blocks of the byte 255 give
the nonce (a, b), coins of zero pass, the cells of t nonces open to w, whose cell v lies just below zero, and t a is short. -/
structure Toy (ρ : Row) (a b : ℤ) (w v : ℕ) : Prop where
  (pos : 0 < ρ.n) (small : ρ.n ≤ 8) (draw : ρ.dist.draw (fun c => pieceByte ρ.dist c) = some 0)
  (check : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off 0 = true)
  (nonce : gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (fun _ _ => 255) = some (fun _ => a, fun _ => b))
  (coins : ∀ j : Fin 64, ρ.lnMZ.testBit j → (0 : ℤ) < (powers ρ.Z 64 192).getD j 0)
  (opened : openSum ρ.t (ρ.t • (cellOf fun _ => (b : Fq)).wrap) = fun _ => (w : Fq))
  (cell : (((((w : Fq).val * 2 ^ 16 + q / 2) / q : ℕ) : ZMod (2 ^ 16)) + 2048).val = v) (low : v < 2048)
  (short : ∀ x : Fq, x = 0 ∨ x = 1 ∨ x = -1 → (ρ.t • (a : Fq) + x).valMinAbs.natAbs ≤ 500000)
/-- Strings whose bits follow one rule give the same values in each lane. -/
theorem sample_const (v₁ v₂ : ℕ × ℕ) (X : Strings) (f : ℕ → Bool) (a b : ℤ) (bit : ∀ i < 64, Strings.bit X i = f)
    (all : (fun x y => (List.range 60).all fun g => Samp.value f x y g = (if g < 28 then a else b, false)) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) = true) :
    gaussianSample v₁ v₂ X = some (fun _ => a, fun _ => b) := by
  replace all := fun g hg => of_decide_eq_true (List.all_eq_true.1 all g (List.mem_range.2 hg))
  generalize hx : blk v₁.1 v₁.2 = x at all
  generalize hy : blk v₂.1 v₂.2 = y at all
  have fine : (Samp.sampleVec (Strings.bit X) x y).2 = false := List.any_eq_false.2 fun i hi => by
    rw [bit i (List.mem_range.1 hi), Samp.ties, List.filter_eq_nil_iff.2 fun g hg => by rw [all g (List.mem_range.1 hg)]; exact Bool.false_ne_true]; decide
  have get (k : ℕ) (hk : k < 3840) : (Samp.sampleVec (Strings.bit X) x y).1.getD k 0 = if k < 1792 then a else b := by
    rw [Samp.sampleVec, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range, bit _ (by omega), all _ (by omega)]
    exact if_congr (by omega) rfl rfl
  simp only [gaussianSample, hx, hy, fine, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq]
  exact ⟨funext fun k => by rw [get _ (by omega), if_pos k.isLt], funext fun k => by rw [get _ (by omega), if_neg (by omega)]⟩
theorem ones (i : ℕ) (hi : i < 64) : Strings.bit (fun _ _ => 255) i = fun p => decide (p < 7616) := funext fun p => by
  have : ∀ c < 8, (255 : Fin 256).val.testBit c = true := by decide
  by_cases h : p < 7616
  · rw [Strings.bit, dif_pos ⟨hi, h⟩, this _ (Nat.mod_lt _ (by decide)), decide_eq_true h]
  · rw [Strings.bit, dif_neg fun c => h c.2, decide_eq_false h]
theorem gauss_zero : gaussianSample (261, 256) (112, 256) (fun c => pieceByte (.gauss 261 112) c) = some 0 :=
  sample_const _ _ _ (fun p => decide (480 ≤ p ∧ p < 7616)) 0 0 (fun i hi => funext fun p => by
    have : ∀ c < 8, (255 : Fin 256).val.testBit c = true := by decide
    by_cases h : p < 7616
    · rw [Strings.bit, dif_pos ⟨hi, h⟩, pieceByte, if_neg nofun]; split
      · rename_i c; dsimp only at c; rw [decide_eq_false (by omega)]; exact Nat.zero_testBit _
      · rename_i c; dsimp only at c; rw [this _ (Nat.mod_lt _ (by decide)), decide_eq_true (by omega)]
    · rw [Strings.bit, dif_neg fun c => h c.2, decide_eq_false (by omega)]) (by decide +kernel)
/-- The rows of the runs: 2 of 2 and 2 of 3 with stock pieces at three numbers of attempts, 2 of 2 and 4 of 8 with Gaussian pieces, and 3 of 4 with stock pieces. -/
abbrev rowAt (K : ℕ) : Row := ⟨2, 2, .uniform, K, 194400000, 19999, 4255000000, 8484000, 32, -35083440358, 4⟩
abbrev rowGauss : Row := ⟨2, 2, .gauss 261 112, 5, 174100000, 18957, 1805000000, 1820000, 36, -40703248438, 4⟩
abbrev rowFew (K : ℕ) : Row := ⟨2, 3, .uniform, K, 199400000, 20248, 19470000000, 42420000, 32, -35750234031, 5⟩
abbrev rowThree : Row := ⟨3, 4, .uniform, 25, 144900000, 21247, 18540000000, 50900000, 32, -36213016757, 6⟩
abbrev rowEight : Row := ⟨4, 8, .gauss 484 112, 59, 114000000, 21872, 590300000000, 1722000000, 30, -36578015541, 9⟩
theorem check_zeros (ρ : Row) (h : ρ = rowAt 0 ∨ ρ = rowGauss ∨ ρ = rowThree ∨ ρ = rowFew 0 ∨ ρ = rowEight) : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off 0 = true := by
  have g (m : Fin 256) : gram 0 m = 0 := by simp [gram, times, part, conj]
  have step (s : ℤ) (k : ℕ) : mgfStep (.ofFn fun _ => 0, s, true) k = (.ofFn fun _ => 0, s + (k - 1 : ℤ), true) := by
    have m : mirror (.ofFn fun _ => 0) = .ofFn fun _ => 0 := by ext; simp [mirror]
    have sq : squared (.ofFn fun _ => 0) = .ofFn fun _ => 0 := by ext; simp [squared, times]
    simp [mgfStep, m, sq]
  have all (l : List ℕ) (s : ℤ) : l.foldl mgfStep (.ofFn fun _ => 0, s, true) = (.ofFn fun _ => 0, s + (l.map fun k : ℕ => (k - 1 : ℤ)).sum, true) := by
    induction l generalizing s with
    | nil => simp
    | cons k l ih => rw [List.foldl_cons, step, ih, List.map_cons, List.sum_cons, add_assoc]
  simp only [keyCheck, g, zero_mul, Int.zero_ediv, spread, logMgf, Fin.getElem_fin, Vector.getElem_ofFn, mul_zero, all]
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp <;> decide
theorem opened_const (t : ℕ) (b : ℤ) (w : ℕ) (h : (((2 * (t • ((Fin.ofNat 1024 (((b : Fq).val + (b : Fq).val / 2 ^ 10) / 2 ^ 13)).val :
    ZMod (2 ^ bits 1))).val + t) * q / 2 ^ 11 : ℕ) : Fq) = w) : openSum t (t • (cellOf fun _ => (b : Fq)).wrap) = fun _ => (w : Fq) := funext fun _ => h
theorem toyAt (K : ℕ) : Toy (rowAt K) (-150346) (-26868) 8323128 1600 :=
  ⟨two_pos, by show 2 ≤ 8; omega, piece_zero, check_zeros (rowAt 0) (.inl rfl), sample_const (32 * 194400000, 1) (194400000, 1) _ _ _ _ ones (by decide +kernel),
    (by decide +kernel : ∀ j : Fin 64, (rowAt 0).lnMZ.testBit j → (0 : ℤ) < (powers (rowAt 0).Z 64 192).getD j 0),
    opened_const 2 _ _ (by decide +kernel), by decide +kernel, by decide, 
    show ∀ x : Fq, x = 0 ∨ x = 1 ∨ x = -1 → (2 • ((-150346 : ℤ) : Fq) + x).valMinAbs.natAbs ≤ 500000 by rintro _ (rfl | rfl | rfl) <;> decide +kernel⟩
theorem toyGauss : Toy rowGauss (-146250) (-25836) 8323128 1600 :=
  ⟨two_pos, by decide, gauss_zero, check_zeros _ (.inr (.inl rfl)), sample_const _ _ _ _ _ _ ones (by decide +kernel), by decide +kernel,
    opened_const 2 _ _ (by decide +kernel), by decide +kernel, by decide, by rintro _ (rfl | rfl | rfl) <;> decide +kernel⟩
theorem toyFew (K : ℕ) : Toy (rowFew K) (-154442) (-26868) 8323128 1600 :=
  ⟨three_pos, by show 3 ≤ 8; omega, piece_zero, check_zeros (rowFew 0) (.inr (.inr (.inr (.inl rfl)))),
    sample_const (32 * 199400000, 1) (199400000, 1) _ _ _ _ ones (by decide +kernel),
    (by decide +kernel : ∀ j : Fin 64, (rowFew 0).lnMZ.testBit j → (0 : ℤ) < (powers (rowFew 0).Z 64 192).getD j 0),
    (toyAt K).opened, (toyAt K).cell, (toyAt K).low,
    show ∀ x : Fq, x = 0 ∨ x = 1 ∨ x = -1 → (2 • ((-154442 : ℤ) : Fq) + x).valMinAbs.natAbs ≤ 500000 by rintro _ (rfl | rfl | rfl) <;> decide +kernel⟩
theorem toyThree : Toy rowThree (-133322) (-23531) 8319036 1568 :=
  ⟨four_pos, by decide, piece_zero, check_zeros _ (.inr (.inr (.inl rfl))), sample_const _ _ _ _ _ _ ones (by decide +kernel), by decide +kernel,
    opened_const 3 _ _ (by decide +kernel), by decide +kernel, by decide, by rintro _ (rfl | rfl | rfl) <;> decide +kernel⟩
theorem gauss_zero8 : gaussianSample (484, 256) (112, 256) (fun c => pieceByte (.gauss 484 112) c) = some 0 :=
  sample_const _ _ _ (fun p => decide (480 ≤ p ∧ p < 7616)) 0 0 (fun i hi => funext fun p => by
    have : ∀ c < 8, (255 : Fin 256).val.testBit c = true := by decide
    by_cases h : p < 7616
    · rw [Strings.bit, dif_pos ⟨hi, h⟩, pieceByte, if_neg nofun]; split
      · rename_i c; dsimp only at c; rw [decide_eq_false (by omega)]; exact Nat.zero_testBit _
      · rename_i c; dsimp only at c; rw [this _ (Nat.mod_lt _ (by decide)), decide_eq_true (by omega)]
    · rw [Strings.bit, dif_neg fun c => h c.2, decide_eq_false (by omega)]) (by decide +kernel)
theorem toyEight : Toy rowEight (-115658) (-20331) 8298576 1408 :=
  ⟨by decide, by decide, gauss_zero8, check_zeros _ (.inr (.inr (.inr (.inr rfl)))), sample_const _ _ _ _ _ _ ones (by decide +kernel), by decide +kernel,
    opened_const 4 _ _ (by decide +kernel), by decide +kernel, by decide, by rintro _ (rfl | rfl | rfl) <;> decide +kernel⟩
theorem toyGaussAt (K : ℕ) : Toy { rowGauss with K := K } (-146250) (-25836) 8323128 1600 := { toyGauss with }
theorem toyThreeAt (K : ℕ) : Toy { rowThree with K := K } (-133322) (-23531) 8319036 1568 := { toyThree with }
end Rime.Mldsa87.MaskedForm.Tie.Witness.Whole
