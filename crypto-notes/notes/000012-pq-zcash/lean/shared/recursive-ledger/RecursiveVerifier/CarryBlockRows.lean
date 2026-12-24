import RecursiveVerifier.WideShapeCounts
/-! The rows of the carry block at steps 6, 7 are empty (closed test), so kw is the list read from the block bytes on every row, and slots 3-5 of the table of all circuits are the wide verifier's matrices. -/
set_option linter.deprecated false
namespace RecursiveVerifier
open LedgerRules.BackendDecider
def kwOk (k : ByteArray) : Bool := let O := ko k; (List.range 3).all fun q => (List.range 16384).all fun r => r / 128 % 8 < 6 || (kl k O[q + 3]! r).isEmpty
variable {k : ByteArray} (h : kwOk k = true) {q r : ℕ} (a : q < 3) (b : r < 16384)
include h a b
theorem kw_all : RecursiveVerifier.kw k q r = kl k (ko k)[q + 3]! r := by
  by_cases c : r / 128 % 8 < 6; exact kw_eq ⟨a, b, c⟩
  simp only [kwOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  rw [RecursiveVerifier.kw, if_neg (by omega), (h q a r b).resolve_left c]
/-- row x = 256 (r mod 64) + r / 64 of slot q + 3 is gate r -/
theorem Mt_wide (C) (w : Shw) (G x) : ProductDecider.Mt k C (q + 3) (r % 64 * 256 + r / 64) = (w.N (RecursiveVerifier.kw k) G x).Mb q r := by
  rw [ProductDecider.Mt, if_pos (by omega), ProductDecider.kr, if_pos (by omega), ProductDecider.pm, if_neg (by omega), show (r % 64 * 256 + r / 64) % 256 * 64 + (r % 64 * 256 + r / 64) / 256 = r by omega, ← kw_all h a b]; rfl
#print axioms Mt_wide
end RecursiveVerifier
