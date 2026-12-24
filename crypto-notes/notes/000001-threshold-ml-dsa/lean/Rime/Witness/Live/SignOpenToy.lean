import Rime.Witness.Live.KeyWorld
import Rime.Witness.Live.SampLift
import Rime.Witness.Live.SignBase
noncomputable section
namespace Rime.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
attribute [local irreducible] keyCheck gaussianSample floorRule sumTest steer cells choose admissible short
abbrev world (n : ℕ) (C : Finset (Fin n)) (h : Fin n) (F : Prf) (Qs : ℕ) : World n := ⟨C, h, toyScheme, toyKem, F, 99, 99, 99, 99, Qs⟩
theorem take_zero (m n : ℕ) : B.take m (0 : B n) = 0 := by funext i; simp [B.take, B.slice]
def liftF (pw nw : Width) (coin : ℕ → B 8) : Prf := fun K p c l =>
  if p = 9 then samp_lift.choose (Fin.ofNat _ c) else toyF pw (fun _ => nw) coin K p c l
section
variable (pw nw : Width) (coin : ℕ → B 8) (K : Key) (lab : Dig)
theorem use_nonce : (liftF pw nw coin).use K (.nonce lab) = zeroStr nw := by funext i; simp [Prf.use, liftF, toyF]
theorem use_piece : (liftF pw nw coin).use K (.piece lab) = zeroStr pw := by funext i; simp [Prf.use, liftF, toyF]
theorem use_sd : (liftF pw nw coin).use K (.sd lab) = (0 : Seed) := by funext i; simp [Prf.use, liftF, toyF, Block.cut]
theorem use_id (c) : (liftF pw nw coin).use K (.id c lab) = (0 : Dig) := by funext i; simp [Prf.use, liftF, toyF, Block.cut]
theorem use_coins (c : Fin 160) : (liftF pw nw coin).use K (.coins lab) c = coin c := by
  funext i; have := i.2
  simp [Prf.use, liftF, toyF, Block.cut, Nat.mod_eq_of_lt (show i.val < 136 by omega)]
end
def Single (pts : List (ℕ × Bytes)) : Prop := ∀ k x x', (k, x) ∈ pts → (k, x') ∈ pts → x = x'
end Rime.Live.Sign
