import Rime.Estimates.Proof.HashBytes.OrderSize
noncomputable section
namespace Rime.Estimates.Whole
open Classical Finset Function Shared.Games Common Rime.Estimates.Encoding
variable {G : Setting}
theorem num_lt (h : G.n ≤ 10) (i : Party G) : number i < 2 ^ 16 := by have := i.2; unfold number; omega
theorem width_lt (h : G.n ≤ 10) : G.width ≤ 1034 := by have := parts_len h; unfold Setting.width; omega
theorem hide_lt (h : G.n ≤ 10) (x : List Key) (pad : Fin G.width → Key) : (hide x pad).length < 2 ^ 40 := by
  have := width_lt h; simp only [hide, List.length_zipWith, List.length_ofFn]; omega
theorem xor_lt (h : G.n ≤ 10) (x : Bytes) (pad : B (32 * G.width)) : (xorBytes x pad.bytes).length < 2 ^ 20 := by
  have := width_lt h; simp only [xorBytes, List.length_zipWith, bytes_length]; omega
theorem led_lt (h : G.n ≤ 10) (i : Party G) : (dealtBy i).length ≤ 1024 := (List.length_filter_le ..).trans (parts_len h)
theorem sent_lt (h : G.n ≤ 10) (i j : Party G) : (sent i j).length ≤ 1024 := (List.length_filter_le ..).trans (led_lt h i)

end Rime.Estimates.Whole
