import Refine.Glaze.Witness.Stream
/-! # On that seed, the rounded direction fits four digits -/
noncomputable section
namespace Refine.Glaze.Witness
open Rust Fips204.Keccak Fips204.Twin glaze
open Common (Bytes)
open Mldsa (read)

/-- The normal value of 24 bytes with the number w. -/
def valueOf (w : ℕ) : ℤ :=
  let z := roundedUp (Normal.invert tables.NORMAL (w % 2 ^ 191 + 1)) 32
  if w < 2 ^ 191 then z else -z
def values (N n : ℕ) : List ℤ := (List.range n).map fun j => valueOf (N / 256 ^ (24 * j) % 256 ^ 24)
set_option maxRecDepth 100000 in
theorem all_fit : now (Fips204.Twin.stream 136 4 input 46) (fun N =>
    ((Sample.direction (values N 257)).map (roundedUp · 68)).all fun v => decide (|v| ≤ 3280)) = true := by
  unfold values valueOf Normal.invert Normal.locate tables.NORMAL tables.LOG2; decide +kernel
theorem normals_eq (n : ℕ) (hn : n ≤ 257) :
    draws (Normal.standard flow) n 0 = some (values (Fips204.Twin.stream 136 4 input 46) n, 24 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have k := all_kept
    rw [now_eq, allN_iff] at k
    have k := Nat.le_of_ble_eq_true (k n (by omega))
    rw [← number_le, ← read_flow n (by omega)] at k
    have hv : Normal.standard flow (24 * n) = some (valueOf (number (read flow (24 * n) 24)), 24 * n + 24) :=
      firstKept_first (if_neg (not_lt.2 k))
    rw [read_flow n (by omega), number_le] at hv
    simp only [draws, ih (by omega), Option.bind_eq_bind, Option.bind_some, hv, values, List.range_succ, List.map_append]
    rfl
theorem fix_fits : ∃ x j, Sample.fix flow 0 = some (x, j) ∧ ∀ v ∈ x.a, |v| ≤ 3280 := by
  have k := all_fit
  rw [now_eq, List.all_eq_true] at k
  unfold Sample.fix
  rw [normals_eq 257 le_rfl]
  exact ⟨_, _, rfl, fun v hv => of_decide_eq_true (k v hv)⟩

end Refine.Glaze.Witness
