import Lang.KeccakProofC
/-! Contracts of the procedures of the sponge. -/
namespace Threshold.Lang.Kp
open Threshold.Keccak hiding rotl
variable {O : Oracle} {a : Vec}

theorem keccak_f_does (ha : a.size = 25) : keccak_f.Does O [] [a] fun _ out => out 0 = f a := by
  vc_start
  vc!
  vc_for [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24].toArray
    = rounds a (2 * r)
  · exact all25 ha
  · vc!
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 from rfl, rounds_succ, rounds_succ, ← inv, round_eq, round_eq, ← rc_eq _ (by omega),
      ← rc_eq _ (by omega)]
    rfl
  · vc!
    rw [wr25 ha]; exact inv
theorem keccak_f.spec (ha : a.size = 25) : keccak_f.Does O [] [a] fun _ out => out 0 = f a := keccak_f_does ha

theorem sponge_start_does (ha : a.size = 25) : sponge_start.Does O [] [a] fun _ out => out 0 = start .cshake := by
  vc_start
  vc_for Fill a a₀ (rd cshake_start.data) i
  · exact Fill.start
  · vc
    exact inv.wr (by omega) rfl
  · vc
    rw [start_eq]
    exact (inv.is sz_a).eq (Is.self rfl)

theorem sponge_absorb_does {p r : Nat} {m : Vec} (ha : a.size = 25) (hp : p < r) (hr : r ≤ 200) :
    sponge_absorb.Does O [p, r] [a, m] fun pos out => (out 0, pos) = feed r (a, p) m.toList := by
  vc_start
  vc
  vc_for pos < r ∧ (a, pos) = feed r (a₀, p) (m.toList.take i)
  · exact ⟨hp, rfl⟩
  · vc
    · refine ⟨by omega, ?_⟩
      rw [feed_take_succ _ _ _ hi_i, ← inv.2, step_full _ _ (by omega), h_keccak_f, h_sponge_xor]
    · refine ⟨by omega, ?_⟩
      rw [feed_take_succ _ _ _ hi_i, ← inv.2, step_part _ _ (by omega), h_sponge_xor, hpos]
  · vc
    rw [inv.2, List.take_of_length_le (by simp)]

theorem sponge_read.spec {y : Vec} (ha : a.size = 25) (hy : y.size ≤ 200) :
    sponge_read.Does O [] [y, a] fun _ out => ∀ j, j < y.size → rd (out 0) j = byte a j := by
  vc_start
  vc_for Fill out y (byte a) (8 * i)
  · exact Fill.start
  · vc
    refine inv.row sz_out' (by omega) fun j hj => ?_
    rw [h_store_lane j hj, byte_eq]; congr 4 <;> omega
  · vc_for Fill out y (byte a) j
    · exact inv.cast (by omega)
    · vc
      exact inv.wr (by omega) (byte_eq ..).symm
    · vc
      exact fun j hj => inv.on hj

theorem sponge_squeeze_does {p r d : Nat} {y : Vec} (ha : a.size = 25) (hp : p < r) (hr : r ≤ 200) (hy : y.size < 2 ^ 64) :
    sponge_squeeze.Does O [p, r, d] [a, y] fun _ out =>
      out 1 = ((List.range y.size).map fun i => byte (Nat.repeat f (i / r + 1) (close r d (a, p))) (i % r)).toArray := by
  vc_start
  vc
  have hC : a = close r d (a_0, p) := by rw [h_sponge_xor, h_sponge_xor_0]; rfl
  rw [← hC]
  have hb := Nat.div_add_mod y.size r
  have hm := Nat.mod_lt y.size (show 0 < r by omega)
  rw [← hblocks] at hb
  vc_for a = Nat.repeat f i a₀ ∧ Fill out y (outByte r a₀) (r * i)
  · exact ⟨rfl, Fill.start⟩
  · have := block_le (hblocks ▸ hi_i)
    vc
    have ha' : a = Nat.repeat f (i + 1) _ := h_keccak_f.trans (congrArg f inv.1)
    refine ⟨ha', inv.2.row sz_out' (by omega) fun j hj => ?_⟩
    rw [h_sponge_read j (by rw [size_slice (by omega)]; exact hj), outByte_block _ _ hj, ha']
  · have fin : ∀ {z C : Vec}, z.size = y.size → Fill z y (outByte r C) y.size →
        z = ((List.range y.size).map fun i => byte (Nat.repeat f (i / r + 1) C) (i % r)).toArray := fun hz h =>
      (h.is hz).eq (Is.of_toList rfl)
    vc
    · have ha' : a = Nat.repeat f (blocks + 1) _ := h_keccak_f.trans (congrArg f inv.1)
      refine fin (by rw [size_splice]; omega) ((inv.2.splice sz_out' (by omega) fun j hj => ?_).cast (by omega))
      rw [h_sponge_read j (by rw [size_slice (by omega)]; exact hj), outByte_block _ _ (by omega), ha']
    · exact fin sz_out (inv.2.cast (by omega))

end Threshold.Lang.Kp
