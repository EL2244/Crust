import NistP.Small.Rust.Over
import NistP.Small.Text.Mulx384
/-! # Controls of the check for a last branch: the C under a driver that ends as a caller of the crate does -/
namespace NistP.Small.Text.LastTest
open Isa NistP.Edge C384 Seam.Mulx384 Mulx384

def ending (last : String) (a n : ℕ) (shown := false) : Program :=
  Mulx384.files 0 ((caller (dump 2) (Mulx384.head 2) [(a, n)] "own" "0" shown).replace "  return status;" last ++ shim "fastp_run_mulx384" (runsFor (dump 2) a (min n D.form.size)) [109, 119, 129] [])
def zeros := "if (status) { for (int i = 0; i < (bytes + 7) / 8; i++) out[i] = 0; return 1; } return 0;"
def passes (last : String) (a n : ℕ) : Bool :=
  lastOk (ending last a n) (dump 2) T parts' numberJobs aids (numbers ++ Seam.lanes D T.length) formatMulx384.le a n { skip := if 3 ≤ a then ["fastp_set_bytes"] else [], loose := 3 ≤ a }

theorem answers {last a n} (h : passes last a n = true) : AnswersOver P384 (dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 (ending last a n) a n :=
  last_sound (C := P384) (X := formatMulx384) ok2 h rfl fun F G B e he => (List.mem_append.1 he).elim (numbers_mean _ F G e) (Seam.Mulx384.means B e)

#control taken : [(0, 0), (1, 0), (2, 48), (3, 32), (4, 32), (5, 0)].all (fun c => passes zeros c.1 c.2) && passes "if (status) return 1; return 0;" 1 0 && passes "return status;" 2 32 &&
  overForgets (ending zeros 2 48 true) (dump 2) T parts' numberJobs 0 2 48

/-- swapped returns, a failure that returns 0, other bytes on failure, zeros on success and a secret left on one way or by the way taken are refused. -/
#control refused : (["if (status) return 0; return 1;", "if (status) return 0; return 0;", "if (status) { out[0] = 1; return 1; } return 0;", "if (status) return 1; out[0] = 0; return 0;", "if (in[0]) { out[8000] = 1; return 0; } return 0;", "if (status) { out[8000] = in[0]; return 1; } return 0;"].all (fun l => 9 ≤ (ending l 2 48 true).funcs.length) && [(0, 0), (2, 48), (3, 32)].all (fun c => !passes "if (status) return 0; return 1;" c.1 c.2) && !passes "if (status) return 0; return 0;" 2 48 &&
    !passes "if (status) { out[0] = 1; return 1; } return 0;" 2 48 && !passes "if (status) return 1; out[0] = 0; return 0;" 2 48 &&
    !overForgets (ending "if (in[0]) { out[8000] = 1; return 0; } return 0;" 2 48 true) (dump 2) T parts' numberJobs 0 2 48 &&
    !overForgets (ending "if (status) { out[8000] = in[0]; return 1; } return 0;" 2 48 true) (dump 2) T parts' numberJobs 0 2 48) = true

end NistP.Small.Text.LastTest
