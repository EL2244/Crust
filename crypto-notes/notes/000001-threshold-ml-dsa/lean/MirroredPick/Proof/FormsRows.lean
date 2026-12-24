import MirroredPick.Proof.FormsChar
/-! # The characters of the table's rows, by computing -/
namespace MirroredPick

theorem rows0 : (List.range' 0 32).all rowOk = true := by decide +kernel
theorem rows1 : (List.range' 32 32).all rowOk = true := by decide +kernel
theorem rows2 : (List.range' 64 32).all rowOk = true := by decide +kernel
theorem rows3 : (List.range' 96 32).all rowOk = true := by decide +kernel

theorem rowOk_of_lt {τ : ℕ} (h : τ < 128) : rowOk τ = true := by
  by_cases a : τ < 32
  · exact List.all_eq_true.1 rows0 τ (List.mem_range'_1.2 (by omega))
  by_cases b : τ < 64
  · exact List.all_eq_true.1 rows1 τ (List.mem_range'_1.2 (by omega))
  by_cases c : τ < 96
  · exact List.all_eq_true.1 rows2 τ (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 rows3 τ (List.mem_range'_1.2 (by omega))

end MirroredPick
