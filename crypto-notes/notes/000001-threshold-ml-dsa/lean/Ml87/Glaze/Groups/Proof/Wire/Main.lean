import Ml87.Glaze.Groups.Proof.Early.Main
import Ml87.Glaze.Groups.Proof.Wire.Nets
import Ml87.Glaze.Groups.Proof.Wire.Plays
import Ml87.Glaze.Groups.Proof.Wire.Real
import Ml87.Glaze.Groups.Proof.Wire.Top
import Ml87.Glaze.Groups.Proof.Engine.Layout
-- A copy of `Ml87.Glaze.Joined.Proof.Wire.Main` for keys on small groups.
/-! # Lemma A6 on real messages -/
namespace Glaze.Game.Joined.OnEngine.Wire

theorem toSession : ToSession := toSession_of defers (fun _ _ _ _ r n B ok => real_tie ok (plays ok r) n B) fun _ _ _ _ r n B ok => ideal_tie ok (nets ok r) n B
open Finset MoulinUnaided.EngineWire in
theorem small : Small := fun G Φ r m q hr hm hq ht => by
  have a := (OnEngine.small r hr 0 (by norm_num)).2
  have c : (#(MoulinUnaided.EngineWire.naming Game.OnWire.limits G).cover : ℝ) ≤ 128 := by
    exact_mod_cast card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; simp [Game.OnWire.limits])
  have d : (128 * #(MoulinUnaided.EngineWire.naming Game.OnWire.limits G).cover / 2 ^ 294 : ℝ) ≤ 128 * 128 / 2 ^ 294 := by gcongr
  have m' : (m : ℝ) ≤ 2 ^ 113 := by exact_mod_cast hm
  have q' : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  have b : guesses Φ m q ≤ 256 * 2 ^ 113 / 2 ^ 256 + 6 * (2 ^ 180 + 520 * 2 ^ 113) ^ 2 / 2 ^ 512 := by
    unfold guesses; rw [ht, Nat.cast_pow, Nat.cast_ofNat]; gcongr
  have e : (128 * 128 / 2 ^ 294 + (256 * 2 ^ 113 / 2 ^ 256 + 6 * (2 ^ 180 + 520 * 2 ^ 113) ^ 2 / 2 ^ 512) : ℝ) ≤ 1 / 2 ^ 134 := by
    rw [show (294 : ℕ) = 200 + 94 from rfl, show (512 : ℕ) = 256 + 256 from rfl, pow_add, pow_add]; norm_num
  simp only [Nat.cast_zero, zero_div, zero_add] at a
  linarith

end Glaze.Game.Joined.OnEngine.Wire
