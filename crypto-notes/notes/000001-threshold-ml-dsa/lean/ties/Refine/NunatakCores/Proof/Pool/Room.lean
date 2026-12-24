import Refine.NunatakCores.Statement.Pool
import Refine.NunatakCores.Proof.Profile.Rows
import Rust.NunatakCores.Funs.Party
/-! # The bound on what is held -/
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.profile (Profile)

theorem saturated (a b : Usize) : (core.num.Usize.saturating_add a b).val = min (a.val + b.val) Usize.max := by
  have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by simp [Usize.max, Usize.numBits]
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalar.max_USize_eq]
  rw [Nat.min_comm]; exact Nat.mod_eq_of_lt (by omega)
theorem has_room_eq {p : Profile} (h : Row p) (held n : Usize) {x : ℕ} (hx : held.val = min x Usize.max) (hn : n.val ≤ 64) :
    party.has_room held n p.stages = ok (decide (HasRoom p x n.val)) := by
  have := h.block_eq
  have big := @usize_big
  have hm : party.MOST_HELD.val = 8192 := by simp [party.MOST_HELD]
  refine (spec_imp_exists (show _ ⦃ r => r = decide (HasRoom p x n.val) ⦄ from ?_)).elim fun _ e => e.2 ▸ e.1
  unfold party.has_room
  step as ⟨i, hi⟩
  have := Nat.mul_le_mul hn (show i.val ≤ 8 by omega)
  step as ⟨j, hj⟩
  simp only [lift, bind_tc_ok, spec_ok, decide_eq_decide, UScalar.le_equiv, saturated, hm, HasRoom, ← hi, ← hj, hx]
  omega

end Refine.NunatakCores
