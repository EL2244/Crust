import Refine.Glaze.Statement.Parts.Latent
import Refine.GlazeProof.Proof.Runs
import Fips204.Witness.Ring
/-! # On one seed, each of 257 normal values keeps its first candidate -/
noncomputable section
namespace Refine.Glaze.Witness
open Rust Fips204.Keccak Fips204.Twin
open Common (Bytes)
open Mldsa (read)

/-- What cSHAKE256 absorbs for the pool's stream, on the zero seed, the zero pool id and party 0. -/
def input : Bytes := [1, 136, 1, 0, 1, 80, 103, 108, 97, 122, 101, 47, 112, 111, 111, 108] ++ List.replicate 120 0 ++
  ([2, 1, 0] ++ List.replicate 32 0 ++ [2, 1, 0] ++ List.replicate 32 0 ++ [1, 16, 0, 0])
set_option maxRecDepth 100000 in
theorem all_kept : now (Fips204.Twin.stream 136 4 input 46) (fun N => allN 257 fun j =>
    Nat.ble (2 ^ 96) (N / 256 ^ (24 * j) % 256 ^ 24 % 2 ^ 191)) = true := by decide +kernel

def flow : Flow := Glaze.stream cshake "glaze/pool" [.replicate 32 0, .replicate 32 0, two 0]
theorem flow_eq : flow = sponge 136 4 input := by
  have e : bytepad (encodeString [] ++ encodeString (label "glaze/pool")) 136 ++
      strings [.replicate 32 0, .replicate 32 0, two 0] = input := by
    rewrite [strings, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
  have n : ¬ (([] : Bytes) = [] ∧ label "glaze/pool" = []) := by decide +kernel
  rw [flow, Glaze.stream, cshake, cshake256, cshake256N, if_neg n, e]
theorem read_flow (j : ℕ) (hj : j < 257) : read flow (24 * j) 24 = le 24 (Fips204.Twin.stream 136 4 input 46 / 256 ^ (24 * j)) := by
  refine List.ext_getElem (by simp [Mldsa.read]) fun i h _ => Fin.ext ?_
  have hi : i < 24 := by simpa [Mldsa.read] using h
  simp only [Mldsa.read, le, List.getElem_ofFn, List.getElem_map, List.getElem_range, flow_eq, Fin.val_ofNat]
  rw [sponge_eq 136 (by omega) _ (by decide) input 46 _ (by omega), Nat.div_div_eq_div_mul, ← pow_add]
theorem normals (n : ℕ) (hn : n ≤ 257) : ∃ z, draws (Normal.standard flow) n 0 = some (z, 24 * n) := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨z, e⟩ := ih (by omega)
    have k := all_kept
    rw [now_eq, allN_iff] at k
    have k := Nat.le_of_ble_eq_true (k n (by omega))
    rw [← number_le, ← read_flow n (by omega)] at k
    have : ∃ v, Normal.standard flow (24 * n) = some (v, 24 * n + 24) := ⟨_, firstKept_first (if_neg (not_lt.2 k))⟩
    obtain ⟨v, hv⟩ := this
    exact ⟨z ++ [v], by simp only [draws, e, Option.bind_eq_bind, Option.bind_some, hv]; rfl⟩
/-- The values that Pool1 fixes for one attempt exist on this stream. -/
theorem fix_ends : ∃ x j, Sample.fix flow 0 = some (x, j) := by
  obtain ⟨z, e⟩ := normals 257 le_rfl
  unfold Sample.fix
  rw [e]
  exact ⟨_, _, rfl⟩

end Refine.Glaze.Witness
