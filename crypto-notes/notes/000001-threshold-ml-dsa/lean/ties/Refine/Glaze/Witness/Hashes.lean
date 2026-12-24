import Refine.Glaze.Witness.Stream
/-! # cSHAKE256 on numbers, for hashes that the kernel evaluates -/
noncomputable section
namespace Refine.Glaze.Witness
open Rust Fips204.Keccak Fips204.Twin
open Common (Bytes)
open Mldsa (read)

def headOf (l : String) : Bytes := bytepad (encodeString [] ++ encodeString (label l)) 136
theorem le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := List.map_congr_left fun i hi => Fin.ext <| by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (List.mem_range.1 hi)
  simp only [Fin.val_ofNat]
  rw [Nat.add_assoc, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
theorem read_eq (l : String) (h : label l ≠ []) (x : Bytes) (m i n : ℕ) (hn : i + n ≤ 136 * m) :
    read (cshake l x) i n = le n (Fips204.Twin.stream 136 4 (headOf l ++ x) m / 256 ^ i) := by
  refine List.ext_getElem (by simp [Mldsa.read]) fun j hj _ => Fin.ext ?_
  have hj : j < n := by simpa [Mldsa.read] using hj
  simp only [Mldsa.read, le, List.getElem_ofFn, List.getElem_map, List.getElem_range, Fin.val_ofNat, cshake, cshake256, cshake256N,
    h, and_false, if_false]
  rw [sponge_eq 136 (by omega) _ (by decide) _ m _ (by omega), Nat.div_div_eq_div_mul, ← pow_add, headOf]
theorem read_val {l : String} {x : Bytes} {i n v : ℕ} (m : ℕ) (h : label l ≠ [] ∧ i + n ≤ 136 * m ∧
    Fips204.Twin.stream 136 4 (headOf l ++ x) m / 256 ^ i % 256 ^ n = v) : read (cshake l x) i n = le n v := by
  rw [read_eq l h.1 x m i n h.2.1, ← h.2.2, le_mod]

/-- The stream on an input with the number S and the length n. -/
theorem stream_num (x : Bytes) (m : ℕ) : Fips204.Twin.stream 136 4 x m = out 136 (m - 1) (soakN 136 (x.length / 136 + 1)
    (Fips204.Pack.number x + 256 ^ x.length * (4 + 128 * 256 ^ (136 - x.length % 136 - 1))) 0) := by
  rw [Fips204.Twin.stream, now_eq, now_eq, now_eq, num_eq, len_eq]; rfl
theorem number_zeros (a : Bytes) (n : ℕ) (b : Bytes) :
    Fips204.Pack.number (a ++ (.replicate n 0 ++ b)) = num a + 256 ^ (len a + n) * num b ∧ (a ++ (.replicate n 0 ++ b)).length = len a + n + len b := by
  have z (n : ℕ) : Fips204.Pack.number (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, Fips204.Pack.number_cons, ih]; rfl
  simp only [Fips204.Pack.number_append, z, num_eq, len_eq, List.length_append, List.length_replicate, pow_add]
  exact ⟨by ring, by ring⟩
theorem soak_succ (a P n : ℕ) : soakN 136 (a + 1) P n = soakN 136 a (P / 256 ^ 136) (kf (Nat.xor n (P % 256 ^ 136))) := by
  show now _ (fun n => now _ fun P => soakN 136 a P n) = _
  rw [now_eq, now_eq]
theorem soak_add (a b P n : ℕ) : soakN 136 (a + b) P n = soakN 136 b (P / (256 ^ 136) ^ a) (soakN 136 a (P % (256 ^ 136) ^ a) n) := by
  induction a generalizing P n with
  | zero => simp only [Nat.zero_add, pow_zero, Nat.div_one]; rfl
  | succ a ih =>
    rw [Nat.add_right_comm, soak_succ, ih, soak_succ, Nat.div_div_eq_div_mul, ← pow_succ', pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mul_right_mod]
theorem soak_zero {a b n s : ℕ} (h : soakN 136 a 0 n = s) : soakN 136 (a + b) 0 n = soakN 136 b 0 s := by
  rw [soak_add, Nat.zero_div, Nat.zero_mod, h]

end Refine.Glaze.Witness
