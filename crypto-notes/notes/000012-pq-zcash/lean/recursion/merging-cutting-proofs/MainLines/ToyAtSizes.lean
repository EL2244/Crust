import MainLines.Statements
/-! The toy node over a leaf at fixed sizes: a field of 2^128 elements, links of 256 bits, work factors 2^128 and five queries. -/
open Classical
namespace TapeTheorems.CompiledLine.MainStatementsModel
noncomputable local instance : Fintype (GaloisField 2 128) := Fintype.ofFinite _
noncomputable abbrev sys128 : Sys := Toy.sys (GaloisField 2 128) (Fin 256 → Bool) (2 ^ 128)
/-- All hypotheses of main_theorem_form hold together, with the three maxima. An object is shown with probability 1, on good runs
the node and the fresh leaf are needed, and the theorem's bound on failure is at most 2^-115. -/
theorem toy_128 : ∃ M : Main sys128, sys128.OK ∧ sys128.Weights 0 ∧ Hyp M 5 5 0 5 ∧
    M.law.P (fun H => M.tops H ≠ []) = 1 ∧ (∀ H, M.tops H ≠ [] → M.Open H → ∀ id, ∃ a ∈ M.Need H, a.rc.id = id) ∧
    (∃ m, sys128.Max (sys128.Λ (5 : ℕ) (1 + 0) (sys128.F + 0)) m ∧ 1.5 * 5 * 5 / Fintype.card sys128.Link + 5 / sys128.W' +
      5 * sys128.wb * 5 * (1 / sys128.W' + 1 / sys128.W) + 5 * m ≤ 1 / 2 ^ 115) ∧
    sys128.Max sys128.ΛN 18 ∧ sys128.Max sys128.ΛL 18 ∧ M.fail ≤ 1 / 2 ^ 115 := by
  obtain ⟨a, b, c, d, e, f⟩ := toy (K := GaloisField 2 128) (Lk := Fin 256 → Bool) CharTwo.two_eq_zero (W := 2 ^ 128) (by positivity) 1 default none
  have k : Fintype.card (GaloisField 2 128) = 2 ^ 128 := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 128 (by omega))
  have l : Fintype.card (Fin 256 → Bool) = 2 ^ 256 := by simp
  refine ⟨_, a, b, c, d, fun H x y id => (e H x y).2 id fun _ => rfl, ⟨_, Toy.max _ (by positivity), ?_⟩,
    ⟨by norm_num, fun id _ _ i _ => ?_⟩, ⟨by norm_num, fun id _ _ i _ => ?_⟩, f.trans ?_⟩
  · show 1.5 * 5 * 5 / (Fintype.card (Fin 256 → Bool) : ℝ) + 5 / 2 ^ 128 + 5 * 2 * 5 * (1 / 2 ^ 128 + 1 / 2 ^ 128) + _ ≤ _
    rw [k, l]; norm_num
  · cases id <;> simp [Sys.ΛN, RP.n, ind] <;> split_ifs <;> norm_num
  · cases id <;> simp [Sys.ΛL, Sys.vs, RP.n, ind] <;> split_ifs <;> norm_num
  · rw [k, l]; norm_num
end TapeTheorems.CompiledLine.MainStatementsModel
#print axioms TapeTheorems.CompiledLine.MainStatementsModel.toy_128
