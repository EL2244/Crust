import Refine.GlazeLevers.Statement.Class
import Refine.MoulinUnaided.Proof.Ring.Int192
/-! # The calls of class.rs -/
namespace Refine.GlazeLevers.Class
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers
open MoulinUnaided.Ring (big wrap_eq pow2_spec mul_u64_spec)

theorem times_spec (x : U64) (k : U32) (hx : x.val < 2 ^ 8) (hk : k.val ≤ 150) : class.times x k ⦃ r => big r = (x.val * 2 ^ k.val : ℕ) ⦄ := by
  unfold class.times
  step with pow2_spec k (by omega) as ⟨p, hp⟩
  have p1 : 2 ^ k.val ≤ 2 ^ 150 := Nat.pow_le_pow_right (by omega) hk
  have p2 : x.val * 2 ^ k.val ≤ 2 ^ 8 * 2 ^ 150 := Nat.mul_le_mul hx.le p1
  refine spec_mono (mul_u64_spec (a := p) x) fun r hr => ?_
  rw [hr, hp, show (2 : ℤ) ^ k.val * x.val = (x.val * 2 ^ k.val : ℕ) by push_cast; ring, wrap_eq (by rw [abs_lt]; omega)]
theorem chain_spec (n : Usize) (x : U64) (k : U32) (hx : x.val < 2 ^ 8) (hk : k.val ≤ 150) :
    class.chain n x k ⦃ r => r.draws = n ∧ big r.extra = (x.val * 2 ^ k.val : ℕ) ⦄ := by
  unfold class.chain
  step with times_spec x k hx hk as ⟨p, hp⟩
  exact hp
attribute [local step] times_spec chain_spec

theorem byte_val (c : class.Class) : (IScalar.hcast .U8 (read_discriminant c)).val + 1 = (kind c).number := by
  rw [IScalar.hcast_val_eq]; cases c <;> simp [read_discriminant, class.Class.read_discriminant, kind]
theorem size_val (c : class.Class) : (IScalar.hcast .Usize (read_discriminant c)).val + 1 = (kind c).number := by
  rw [IScalar.hcast_val_eq]
  rcases System.Platform.numBits_eq with e | e <;> cases c <;> simp [read_discriminant, class.Class.read_discriminant, kind, e]
theorem claim : Class.Claim := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
  · have := byte_val c; have : (kind c).number ≤ 6 := by cases c <;> decide
    unfold class.Class.number; simp only [lift, bind_tc_ok]
    step as ⟨r, hr⟩
    omega
  · have := byte_val c
    unfold class.Class.hashed; simp only [lift, bind_tc_ok, spec_ok, decide_eq_true_eq]
    scalar_tac
  · have hv := size_val c
    unfold class.Class.constants; simp only [lift, bind_tc_ok]
    step as ⟨s, hs⟩
    have sv : s.val = ((kind c).number - 1) % 3 := by omega
    clear hs hv
    have three : s = 0#usize ∨ s = 1#usize ∨ s = 2#usize := by
      have : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 := by omega
      rcases this with e | e | e
      exacts [.inl (UScalar.eq_of_val_eq e), .inr (.inl (UScalar.eq_of_val_eq e)), .inr (.inr (UScalar.eq_of_val_eq e))]
    rcases three with rfl | rfl | rfl <;> cases c <;> simp [kind] at sv
    all_goals
      step*
      all_goals simp_all [cap, kind, GlazeLasting.IsChain]
end Refine.GlazeLevers.Class
