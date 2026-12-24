import Rime.Proof.Core.Stock.Spec
noncomputable section
set_option exponentiation.threshold 1100
namespace Cost.Met.Keys
open Classical Function Shared.Games Shared.GamesRime Shared.Games.Roster Shared.Games.Roster.Core Common
open Shared.Games.Roster.Core.Stock (X shake stream expandA expandS expandMask fromSeed attempt loop format Secret Big)

theorem take_le (n : ℕ) (o : Out) : (take n o).length ≤ n := List.length_take_le ..
theorem packed_le {mu : Bytes} (h : mu.length ≤ 64) (v : Vec 8 (ZMod 16)) :
    (mu ++ Standard.w1Encode Standards.Fips204.ML_DSA_87 v).length ≤ 1088 := by
  rw [Groups.Stock.w1_form, List.length_append, bitPack, List.length_ofFn]; omega
theorem format_length (c m : Bytes) : (format c m).length = c.length + m.length + 2 := by simp [format]
end Cost.Met.Keys
