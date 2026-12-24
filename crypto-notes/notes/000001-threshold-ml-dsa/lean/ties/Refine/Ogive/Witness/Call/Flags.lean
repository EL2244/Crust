import Refine.Ogive.Witness.Call.Run
import Refine.Ogive.Statement.Chain
import Refine.Ogive.Proof.Halves.Shapes
/-! # The place has a pick and a flag, and Call gives its part -/
noncomputable section
namespace Refine.Ogive.Witness.Call
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
set_option maxRecDepth 100000
variable {s : Signer} {G : Link}

theorem shift_toy (hs : First s) (coin d1 k) : lateShift toy s.g coin d1 k = some 0 := by
  have bit (e : ℕ) (he : e < 8 * 1536) : bitAt (List.replicate 1536 68) e = (68 : ℕ).testBit (e % 8) := by
    rw [bitAt, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega)]; rfl
  have four (m : ℕ) (hm : m < 3072) : field (List.replicate 1536 68) (4 * m) 4 = 4 := by
    simp only [field, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, bit _ (show 4 * m + 0 < _ by omega),
      bit _ (show 4 * m + 1 < _ by omega), bit _ (show 4 * m + 2 < _ by omega), bit _ (show 4 * m + 3 < _ by omega)]
    rcases Nat.mod_two_eq_zero_or_one m with e | e
    · rw [show (4 * m + 0) % 8 = 0 by omega, show (4 * m + 1) % 8 = 1 by omega, show (4 * m + 2) % 8 = 2 by omega,
        show (4 * m + 3) % 8 = 3 by omega]; decide
    · rw [show (4 * m + 0) % 8 = 4 by omega, show (4 * m + 1) % 8 = 5 by omega, show (4 * m + 2) % 8 = 6 by omega,
        show (4 * m + 3) % 8 = 7 by omega]; decide
  have all : (upTo 3072 fun m => field (List.replicate 1536 68) (4 * m) 4) = List.replicate 3072 4 :=
    List.eq_replicate_iff.2 ⟨upTo_length _ _, fun b hb => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
      exact four m (List.mem_range.1 hm)⟩
  simp only [lateShift, hs.τ, Fns.H, show pairs.form = .pairs from rfl, flow_at "shift" _ 68 (by decide), read_flat, all]
  rw [List.filter_replicate_of_pos (by decide), if_pos (by rw [List.length_replicate]; decide)]
  refine congrArg some (funext fun p => ?_)
  rw [getElem!_pos _ _ (by rw [List.length_replicate]; have := p.2; omega), List.getElem_replicate]; rfl
theorem pick_toy (hs : First s) {mu w pk} (h : s.g.steer mu w = some pk) (coin d1 k) : pick toy s.g mu w coin d1 k = some (pk, 0) := by
  have z : s.g.A.app (modq (0 : Vec 5 ℤ)) = 0 := by
    rw [show modq (0 : Vec 5 ℤ) = 0 by funext i; simp [modq]]; exact Common.app_zero _
  simp only [pick, shift_toy hs, z, add_zero, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
theorem accept_toy (c y) : Rime.accept (64 * pairs.row.V) 1 pairs.row.lnMZ c 0 y (fun _ _ => 0) = true := by
  have e : 2 * ((1 : ℕ) : ℤ) * Rime.cross c 0 y + Rime.energy c 0 + (pairs.row.lnMZ : ℤ) = (6652000000 : ℕ) := by
    simp [Rime.cross, Rime.energy, Common.scale_zero, Rime.dot, show pairs.row.lnMZ = 6652000000 from rfl]
  simp only [Rime.accept, e]
  decide +kernel
theorem flags_toy (hs : First s) (hG : G.form = .pairs) (ct w y e n) {mu pk} (h : s.g.steer mu w = some pk) : ∃ ch far d r,
    Keeper.flags toy ⟨s, [pool G 1 (some (ones 32))], [], [], [listing mu ⟨ones 16, 15, 0, ct, w, [⟨y, e, fun _ _ => 0⟩]⟩], n⟩
      (ones 16 ++ [0, 1] ++ zeros 64) = (⟨s, [pool G 1 (some (ones 32))], [], [],
        [⟨ones 16, ones 16, ones 64, mu, 0, [⟨ones 16, 15, 0, ct, w, [⟨y, e, fun _ _ => 0⟩]⟩], .tested, zeros 64, d, 1, .new (ones 64),
          ⟨ch, far, [⟨0, pk, ones 32, true, true⟩]⟩⟩], n⟩, .ok r) := by
  unfold Keeper.flags Keeper.onList
  rw [if_neg (show ¬ List.length (ones 16 ++ [0, 1] ++ zeros 64 : Bytes) < 16 by decide)]
  simp only [listing, show (ones 16 ++ [0, 1] ++ zeros 64).take 16 = ones 16 by decide, takeOut, List.find?_cons, decide_true,
    Option.map_some, List.eraseP_cons, cond_true, found, ok_bind, List.getElem!_cons_zero]
  simp only [pool, if_true, must_some, ok_bind, openChain, show (ones 16 ++ [0, 1] ++ zeros 64).drop 18 = zeros 64 by decide, half,
    List.getElem!_cons_zero, link_H hG "half", across, hs.τ, show pairs.form = .pairs from rfl, H_toy "across", xor_ones, Witness.xor_zeros,
    show num (ones 16 ++ [0, 1] ++ zeros 64) 16 1 = 0 by decide, show num (ones 16 ++ [0, 1] ++ zeros 64) 17 1 = 1 by decide]
  rw [need_pos (by decide), ok_bind, need_pos (by simp), ok_bind, need_pos (by decide), ok_bind, pure_ok, ok_bind, pure_ok]
  simp only [bodies, List.range'_one, List.filterMap_cons, List.filterMap_nil, Listing.pick, List.getElem!_cons_zero, pick_toy hs h,
    Option.map_some, List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, walk, flagAt, hs.τ, accept_toy, showing,
    show pairs.form = .pairs from rfl, H_toy "show", true_or, decide_true]
  exact ⟨_, _, _, _, rfl⟩
theorem call_toy (k mu a coin d st ch far pk n) : ∃ K r,
    Keeper.call ⟨s, [pool G 1 k], [], [], [⟨ones 16, ones 16, ones 64, mu, 0, [a], .tested, coin, d, 1, st,
      ⟨ch, far, [⟨0, pk, ones 32, true, true⟩]⟩⟩], n⟩ (ones 16 ++ [0] ++ ones 32) = (K, .ok r) ∧ r.length = 1600 := by
  unfold Keeper.call Keeper.onList
  rw [if_neg (show ¬ List.length (ones 16 ++ [0] ++ ones 32 : Bytes) < 16 by decide)]
  simp only [show (ones 16 ++ [0] ++ ones 32).take 16 = ones 16 by decide, takeOut, List.find?_cons, decide_true, Option.map_some,
    List.eraseP_cons, cond_true, found, ok_bind, show num (ones 16 ++ [0] ++ ones 32) 16 1 = 0 by decide, must_some,
    show (ones 16 ++ [0] ++ ones 32).drop 17 = ones 32 by decide, if_true]
  rw [need_pos (by decide), ok_bind, need_pos (by simp), ok_bind, pure_ok]
  refine ⟨_, _, rfl, pack20_length (part_length _ ?_)⟩
  rw [(respond_shape _ _ _).1]; omega
end Refine.Ogive.Witness.Call
