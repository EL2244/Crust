import Refine.RimeStamped.Statement.World
import Refine.Rime87.Witness.Toy
import Rime.Mldsa87.Witness.Live.SignNarrow
/-! # Rows at which toy functions give a whole honest run -/
namespace Rime.Mldsa87.StampedTie.Witness
open Common Finset Rime.Lemmas.Sampler
attribute [local irreducible] gaussianSample keyCheckOne
export MaskedForm.Tie.Witness (stream challenge ball_stream)
export MaskedForm.Tie.Witness.Whole (pieceByte sample_const ones)

/-- The value that t equal commitments with the second part b open to. -/
def opened (t : ℕ) (b : ℤ) : Fq := ((t * ((b : Fq).val / 2 ^ 13 % 2 ^ 10) % 1023 % 2 ^ 10 * 2 ^ 13 + t * (2 ^ 12 - 1) : ℕ) : Fq)
/-- What a run needs of a row: the piece zero is drawn and passes the key check, blocks of the byte 255 give the nonce
(a, b), its free part (a', b') and some column, coins of zero pass, t such nonces open near zero, and their sum is short. -/
structure Toy (ρ : Row) (a b a' b' : ℤ) : Prop where
  (mem : ρ ∈ served) (draw : ρ.dist.draw (fun c => pieceByte ρ.dist c) = some 0) (check : keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt 0 = true)
  (core : gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (fun _ _ => 255) = some (fun _ => a, fun _ => b))
  (free : gaussianSample (ρ.vx1, 1) (ρ.vx2, 1) (fun _ _ => 255) = some (fun _ => a', fun _ => b'))
  (column : (gaussianSample (ρ.vc1, 1) (ρ.vc2, 1) fun _ _ => 255).isSome)
  (coins : ∀ j : Fin 64, ρ.lnMZ.testBit j → (0 : ℤ) < (powers ρ.Z 64 192).getD j 0)
  (cell : (((((opened ρ.t (b + b')).val * 2 ^ 16 + q / 2) / q : ℕ) : ZMod (2 ^ 16)) + 2048).val < 4096)
  (short : ∀ x ∈ ([-2, -1, 0, 1, 2] : List ℤ), ((ρ.t * (a + a') + x : ℤ) : Fq).valMinAbs.natAbs ≤ 520000)
theorem challenge_passes : admissible 2800 challenge = true := by decide +kernel
theorem gauss_zero (v : ℕ) (h : v = 261 ∨ v = 311) : gaussianSample (v, 256) (112, 256) (fun c => pieceByte (.gauss v 112) c) = some 0 :=
  sample_const _ _ _ (fun p => decide (480 ≤ p ∧ p < 7616)) 0 0 (fun i hi => funext fun p => by
    have : ∀ c < 8, (255 : Fin 256).val.testBit c = true := by decide
    by_cases h : p < 7616
    · rw [Strings.bit, dif_pos ⟨hi, h⟩, pieceByte, if_neg nofun]; split
      · rename_i c; dsimp only at c; rw [decide_eq_false (by omega)]; exact Nat.zero_testBit _
      · rename_i c; dsimp only at c; rw [this _ (Nat.mod_lt _ (by decide)), decide_eq_true (by omega)]
    · rw [Strings.bit, dif_neg fun c => h c.2, decide_eq_false (by omega)]) (by obtain rfl | rfl := h <;> decide +kernel)
theorem check_zero (nb nom off filt : ℕ) (h : 0 < off) : keyCheckOne nb nom off filt 0 = true := by
  have g (m : Fin 256) : gram 0 m = 0 := by simp [gram, times, part, conj]
  have : (0 : ℤ) < 1024 * off - 1 := by omega
  unfold keyCheckOne
  simp [g]
  exact ⟨by omega, by omega⟩
/-- The rows of the runs: 2 of 2, 2 of 3 and 3 of 4. -/
abbrev rowTwo : Row := ⟨2, 2, .gauss 261 112, 8, 93600000, 19070, 1570000000, 1820000, 1583000, 4, 2660000000, 49500000, 55500, 1020, 83600, 2800,
  (List.replicate 8 [7, 7, 9]).flatten, 5, 8, 12, 2 ^ 64⟩
abbrev rowFew : Row := ⟨2, 3, .gauss 261 112, 9, 93200000, 19180, 7114000000, 9097000, 1641000, 6, 2750000000, 51400000, 56000, 1040, 87500, 2800,
  (List.replicate 8 [7, 7, 9]).flatten, 5, 8, 12, 2 ^ 64⟩
abbrev rowThree : Row := ⟨3, 4, .gauss 311 112, 17, 77300000, 19190, 7094000000, 11050000, 1645000, 6, 1630000000, 24300000, 57500, 863, 51600, 2800,
  (List.replicate 8 [5, 5, 5, 5]).flatten, 5, 8, 12, 2 ^ 64⟩
theorem toyTwo_core : gaussianSample (32 * 93600000, 1) (93600000, 1) (fun _ _ => 255) = some (fun _ => -107434, fun _ => -18795) :=
  sample_const _ _ _ _ _ _ ones (by decide +kernel)
theorem toyTwo_free : gaussianSample (2660000000, 1) (49500000, 1) (fun _ _ => 255) = some (fun _ => -99242, fun _ => -13434) :=
  sample_const _ _ _ _ _ _ ones (by decide +kernel)
theorem toyTwo_column : gaussianSample (55500, 1) (1020, 1) (fun _ _ => 255) = some (fun _ => -454, fun _ => -65) :=
  sample_const _ _ _ _ _ _ ones (by decide +kernel)
theorem toyTwo : Toy rowTwo (-107434) (-18795) (-99242) (-13434) :=
  ⟨List.mem_of_getElem? (i := 0) rfl, gauss_zero 261 (.inl rfl), check_zero _ _ _ _ (by decide), toyTwo_core, toyTwo_free,
    Option.isSome_of_eq_some toyTwo_column, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Rime.Mldsa87.StampedTie.Witness
