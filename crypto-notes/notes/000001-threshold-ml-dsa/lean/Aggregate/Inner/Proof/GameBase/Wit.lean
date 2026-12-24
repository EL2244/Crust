import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Inner.Proof.GameBase.Rounds
import Aggregate.Inner.Statement.GameBase
open Compressed


open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.InnerGame

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Inner
open Aggregate.Iop.Fields (K E4)

attribute [local irreducible] positions

theorem index_eq (c : ℕ) {x : ℕ × ℕ} (h : x.1 < 512) : index c x =
    2 ^ (13 - c) * (512 * (x.2 / 2 ^ (13 - c)) + x.1) + x.2 % 2 ^ (13 - c) := by
  unfold index
  generalize 13 - c = r
  rw [Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib,
    ← Nat.shiftLeft_add_eq_or_of_lt (show x.1 < 2 ^ 9 from h),
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by positivity)), Nat.shiftLeft_eq,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  ring

theorem index_inj (c : ℕ) {x y : ℕ × ℕ} (hx : x.1 < 512) (hy : y.1 < 512)
    (h : index c x = index c y) : x = y := by
  rw [index_eq c hx, index_eq c hy] at h
  have hp : 0 < 2 ^ (13 - c) := by positivity
  have h1 := congrArg (· / 2 ^ (13 - c)) h
  have h2 := congrArg (· % 2 ^ (13 - c)) h
  simp only [Nat.mul_add_div hp, Nat.mul_add_mod, Nat.mod_mod,
    Nat.div_eq_of_lt (Nat.mod_lt _ hp), add_zero] at h1 h2
  have e1 := Nat.div_add_mod x.2 (2 ^ (13 - c))
  have e2 := Nat.div_add_mod y.2 (2 ^ (13 - c))
  have h3 : x.2 / 2 ^ (13 - c) = y.2 / 2 ^ (13 - c) := by omega
  rw [h3, h2] at e1
  exact Prod.ext (by omega) (e1.symm.trans e2)

theorem chance_one {C : Type} [Fintype C] (y : C) : chance {u | u = y} = 1 / Fintype.card C := by
  simp [chance]

theorem card_stream : Fintype.card Stream = 2 ^ (64 * 118) := by
  rw [← Nat.card_eq_fintype_card]; exact (bits_fin 64).fin 118

theorem small_stream (n : ℕ) (hn : n ≤ 64 * 118) (y : Stream) :
    chance {u : Stream | u = y} ≤ 1 / 2 ^ n := by
  rw [chance_one, card_stream, Nat.cast_pow, Nat.cast_ofNat]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)

end Aggregate.Iop.InnerGame
