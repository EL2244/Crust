import Refine.FrazilLarge.Statement.Profile
import Rust.FrazilLarge.Funs.Rule
import Rust.Std.Spec
/-! Rules, constants, copies and casts to bytes. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open large_engine.points (Terms)
open seed_engine (Abort)
open Common (Bytes)
namespace Calls
@[step] theorem rule.holds_spec (a b : U64) : rule.holds a b ⦃ r => r = true ⦄ := by simp [rule.holds]
theorem rule.holds_eq (a b : U64) : rule.holds a b = .ok true := rfl
@[step] theorem rule.COVER_spec : rule.COVER ⦃ _ => True ⦄ := by unfold rule.COVER; step*
@[step] theorem rule.PAIRS_spec : rule.PAIRS ⦃ _ => True ⦄ := by unfold rule.PAIRS; step*
@[step] theorem rule.MU_spec : rule.MU ⦃ _ => True ⦄ := by unfold rule.MU; step*
@[step] theorem rule.USE_spec : rule.USE ⦃ _ => True ⦄ := by unfold rule.USE; step*
@[step] theorem rule.POSITION_spec : rule.POSITION ⦃ _ => True ⦄ := by unfold rule.POSITION; step*
@[step] theorem rule.OWNER_spec : rule.OWNER ⦃ _ => True ⦄ := by unfold rule.OWNER; step*
@[step] theorem rule.DIGEST_spec : rule.DIGEST ⦃ _ => True ⦄ := by unfold rule.DIGEST; step*
@[step] theorem rule.EACH_BLIND_spec : rule.EACH_BLIND ⦃ _ => True ⦄ := by unfold rule.EACH_BLIND; step*
@[step] theorem rule.CHALLENGE_spec : rule.CHALLENGE ⦃ _ => True ⦄ := by unfold rule.CHALLENGE; step*
@[step] theorem rule.WRAPPED_MACS_spec : rule.WRAPPED_MACS ⦃ _ => True ⦄ := by unfold rule.WRAPPED_MACS; step*
@[step] theorem rule.COIN_BLIND_spec : rule.COIN_BLIND ⦃ _ => True ⦄ := by unfold rule.COIN_BLIND; step*
@[step] theorem rule.GIVEN_MACS_spec : rule.GIVEN_MACS ⦃ _ => True ⦄ := by unfold rule.GIVEN_MACS; step*
@[step] theorem rule.EACH_TRACE_spec : rule.EACH_TRACE ⦃ _ => True ⦄ := by unfold rule.EACH_TRACE; step*
@[step] theorem rule.MACS_spec : rule.MACS ⦃ _ => True ⦄ := by unfold rule.MACS; step*
@[step] theorem rule.TRUE_spec : rule.TRUE ⦃ _ => True ⦄ := by unfold rule.TRUE; step*
@[step] theorem rule.TOLD_spec : rule.TOLD ⦃ _ => True ⦄ := by unfold rule.TOLD; step*
@[step] theorem rule.NEXT_KEY_spec : rule.NEXT_KEY ⦃ _ => True ⦄ := by unfold rule.NEXT_KEY; step*
@[step] theorem rule.OWN_POINT_spec : rule.OWN_POINT ⦃ _ => True ⦄ := by unfold rule.OWN_POINT; step*
@[step] theorem rule.SHOWING_spec : rule.SHOWING ⦃ _ => True ⦄ := by unfold rule.SHOWING; step*
@[step] theorem rule.ATTEMPT_ONCE_spec : rule.ATTEMPT_ONCE ⦃ _ => True ⦄ := by unfold rule.ATTEMPT_ONCE; step*
@[step] theorem rule.COIN_ONCE_spec : rule.COIN_ONCE ⦃ _ => True ⦄ := by unfold rule.COIN_ONCE; step*
@[step] theorem rule.KIT_ONCE_spec : rule.KIT_ONCE ⦃ _ => True ⦄ := by unfold rule.KIT_ONCE; step*
@[step] theorem rule.LATER_spec : rule.LATER ⦃ _ => True ⦄ := by unfold rule.LATER; step*
@[step] theorem rule.FORGET_spec : rule.FORGET ⦃ _ => True ⦄ := by unfold rule.FORGET; step*
@[step] theorem rule.OWN_KEY_spec : rule.OWN_KEY ⦃ _ => True ⦄ := by unfold rule.OWN_KEY; step*
@[step] theorem rule.LOAD_SLOTS_spec : rule.LOAD_SLOTS ⦃ _ => True ⦄ := by unfold rule.LOAD_SLOTS; step*
@[step] theorem rule.TIE_spec : rule.TIE ⦃ _ => True ⦄ := by unfold rule.TIE; step*
@[simp] theorem PROFILE_BYTES_val : profile.PROFILE_BYTES.val = 5 := by simp [profile.PROFILE_BYTES]
@[simp] theorem GAMMA_val : profile.GAMMA.val = 128 := by simp [profile.GAMMA]
@[simp] theorem BOTH_val : profile.BOTH.val = 2816 := by simp [profile.BOTH]
@[simp] theorem CELLS_val : profile.CELLS.val = 128 := by simp [profile.CELLS]
@[simp] theorem AHEAD_val : profile.AHEAD.val = 4 := by simp [profile.AHEAD]
@[simp] theorem WHOLE_val : profile.WHOLE.val = 32 := by simp [profile.WHOLE]
@[simp] theorem MOST_POSITIONS_val : profile.MOST_POSITIONS.val = 16 := by simp [profile.MOST_POSITIONS]
@[simp] theorem FACTOR_val : profile.FACTOR.val = 2132919163 := by simp [profile.FACTOR]
@[simp] theorem LEVEL_val : profile.LEVEL.val = 6588621948905050795 := by simp [profile.LEVEL]
theorem SCALES_val : profile.SCALES.val = [516#u64, 43#u64] := by simp [profile.SCALES]
theorem PLACES_val : profile.PLACES.val = [1280#usize, 1536#usize] := by simp [profile.PLACES]
theorem PLACES_at (a : Usize) (h : a.val < 2) : Array.index_usize profile.PLACES a ⦃ r => r.val = places a.val ⦄ := by
  step as ⟨r, hr⟩
  obtain e | e : a.val = 0 ∨ a.val = 1 := by omega
  all_goals simp [hr, PLACES_val, e, places]
theorem PLACES_zero : Array.index_usize profile.PLACES 0#usize = .ok 1280#usize := by simp [Array.index_usize, PLACES_val]
theorem PLACES_one : Array.index_usize profile.PLACES 1#usize = .ok 1536#usize := by simp [Array.index_usize, PLACES_val]
theorem panels_at (p : Profile) (a : Usize) (h : a.val < 2) : Array.index_usize p.panels a ⦃ r => r.val = panelSize p a.val ⦄ := by
  step as ⟨c, hc⟩
  rw [hc, panelSize]
  simp [nats, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a.val < p.panels.val.length by scalar_tac)]
@[step] theorem Profile.clone_spec (p : Profile) : profile.Profile.Insts.CoreCloneClone.clone p ⦃ r => r = p ⦄ := by
  simp [profile.Profile.Insts.CoreCloneClone.clone]
@[step] theorem Order.clone_spec (o : Order) : items.Order.Insts.CoreCloneClone.clone o ⦃ r => r = o ⦄ := by
  simp [items.Order.Insts.CoreCloneClone.clone]
@[step] theorem Seat.clone_spec (s : Seat) : items.Seat.Insts.CoreCloneClone.clone s ⦃ r => r = s ⦄ := by
  simp [items.Seat.Insts.CoreCloneClone.clone]
theorem le_mod (n x : ℕ) : le n (x % 256 ^ n) = le n x := by
  refine List.map_congr_left fun i hi => Fin.ext ?_
  have hi := List.mem_range.1 hi
  simp only [Fin.val_ofNat]
  rw [show 256 ^ n = 256 ^ i * (256 * 256 ^ (n - i - 1)) by rw [← pow_succ', ← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self,
    Nat.mod_mul_right_mod]
theorem cast8 (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, ← le_mod 1 x.val]; congr 1; scalar_tac
theorem le_number (b : Bytes) : le b.length (number b) = b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    rw [List.length_cons, le_succ, number_cons, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt a.isLt, Nat.zero_add, ih]
    congr 1
    exact Fin.ext (by simp)
theorem le_inj {n x y : ℕ} (hx : x < 256 ^ n) (hy : y < 256 ^ n) (e : le n x = le n y) : x = y := by
  rw [← Nat.mod_eq_of_lt hx, ← number_le, e, number_le, Nat.mod_eq_of_lt hy]
theorem max64 (W : Words64) : Usize.max = 2 ^ 64 - 1 := by
  have : System.Platform.numBits = 64 := W
  simp [Usize.max, Usize.numBits, UScalarTy.numBits, this]
theorem usize_shl {k : ℕ} (h : k < 32) : 1 <<< k % Usize.size = 2 ^ k := by
  have : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right one_lt_two h
  have := usize_big
  rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt (by scalar_tac)]
end Calls

end Refine.FrazilLarge
