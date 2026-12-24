import Refine.MoulinBlock.Proof.Correct
import Refine.MoulinBlock.Proof.Online
import Refine.MoulinBlock.Witness.Startable
import Refine.MoulinUnaided.Witness.Playable
import MoulinUnaided.Proof.Keyed.Table
/-! # States of the code that sign under a key other than 0 -/
noncomputable section
namespace Refine.MoulinBlock.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc Classical Finset
open _root_.MoulinUnaided (keyVec KeyVec)
open _root_.MoulinUnaided.Keyed
open Refine.MoulinUnaided hiding LoadedIs settingOf lifting exists_params rowOf
open Refine.MoulinUnaided.Wire hiding signing outcome outcomes Finishes Possible Begin PreparedIs
open _root_.Block (Fetched packed pubDigits)
open Witness (blank octets)

/-- The channel of place i among two signers, with pair keys 0. -/
def seat (party : Bool) (i : ℕ) : Chan := ⟨⟨false, [1, 2], 0⟩, i, fun _ => List.replicate 32 0, blank, blank, party, none, 1, some blank⟩
theorem exists_seat (party : Bool) {i : ℕ} (hi : i < 2) : ∃ c, ChannelIs c (seat party i) := by
  obtain ⟨v, hv⟩ := to_vec (p := fun l : List U8 => l = [1#u8, 2#u8]) ⟨_, rfl⟩ fun l h => small_le (by simp [h])
  obtain ⟨k, hk⟩ := octets blank (by simp)
  obtain ⟨u, hu⟩ := exists_usize (t := i) (by omega)
  obtain ⟨z, hz⟩ := exists_bytes (N := 64#usize) blank List.length_replicate
  refine ⟨⟨⟨.Batch, v, 0#usize⟩, u, party, z, z, some z, k, 1#u16, none, none, default⟩, ?_, ⟨by simp [seat], Nat.zero_le _, fun _ => rfl⟩,
    hu, hz, hz, rfl, rfl, rfl, nofun, congrArg some hz, nofun, fun _ => ⟨List.mem_range.2 hi, ?_, fun j hj => ?_⟩⟩
  · simp [partiesOf, hv, seat, nats]
  · rw [← bytes_length, hk]; rfl
  · have : j < 2 := List.mem_range.1 (List.mem_of_mem_erase hj)
    rw [hk]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals rfl
variable [set : Grade]
/-- A state of the code for one live attempt on any shares. -/
theorem exists_prepared (me : Fetched) (party first : Bool) {i : ℕ} (hi : i < 2) (pk : PK) (d : KeyVec) (ks dw a) :
    ∃ p, PreparedIs p ⟨⟨party, first, set.size, pk, d, ks⟩, seat party i,
      [some ⟨dw, liftVec set.size.lift₁ (me.pub a).1 0, me.attempt first pk.A a⟩], []⟩ := by
  obtain ⟨σ, -⟩ := MoulinUnaided.Witness.playable true
  let _ := σ.ext σ.off
  obtain ⟨c, hc⟩ := exists_seat party hi
  obtain ⟨params, hk⟩ := exists_params set.size
  obtain ⟨key, hkey⟩ := exists_key pk
  obtain ⟨s, hs⟩ := exists_sliceP d.values (by norm_num)
  obtain ⟨w, hw⟩ := exists_sliceP dw (by norm_num)
  obtain ⟨y, hy⟩ := exists_vecQ (me.lifted first a).1 (by norm_num)
  obtain ⟨v, hv⟩ := exists_vecQ ks (by norm_num)
  obtain ⟨rows, hrows⟩ := exists_rows (settingOf me party first pk d dw a) (me.pub a)
  have lifts := lifting me party first pk d dw a params hk
  obtain ⟨l, -, hl⟩ := spec_imp_exists (lifts.2.2 key s hkey (by rwa [List.take_of_length_le (by rw [hs.upto.1])]))
  obtain ⟨t, -, ht⟩ := spec_imp_exists (lifts.2.1 rows y w hrows (fun _ => hy) hw)
  obtain ⟨ts, hts⟩ := to_vec (p := fun l => l = [some t]) ⟨_, rfl⟩ fun l h => small_le (by simp [h])
  refine ⟨⟨c, l, v, .new _, ts⟩, hc, rfl, rfl, fun _ => ⟨hl.key, hl.table, hl.params, hl.slots, hl.gram⟩, fun _ => hv, ?_, by simp, rfl, by simp⟩
  rw [hts]; exact .cons (.some ht) .nil
omit set in
theorem accepts_at (k : Size) : Accepts (rowOf k) (2 ^ 42) 0 := by
  cases k <;> simp only [Accepts, Admitted, rowOf, MoulinTracked.Signer.row, ZMod.val_zero] <;> decide +kernel
omit set in
attribute [local irreducible] weight hintsFor size centred bucket offsetBy phase linearForm cross gram Moulin.Accepts ranked sampleInBall pick in
theorem possible : Possible := by
  intro k O
  let _ : Grade := ⟨k⟩
  let ρ := rowOf k; let pk := PK.of (0, A1) (image A1 s1)
  let β : Block.Batch := ⟨0, 0, fun _ => ⟨0, ((2 : Fp) ^ 42 - (linearForm ball (cross ρ 0 s1) (gram ρ s1) : ℤ)).val, 0, 0, 0, 0⟩⟩
  let me (j : ℕ) : Fetched := { (default : Fetched) with batch := if j = 0 then β.total ρ else 0 }
  let a : MoulinTracked.Signer.Slot := (0 : Fin 238)
  let ks (j : ℕ) : Vec 5 Fq := if j = 0 then modq s1.1 else 0
  have lifted (j) (f : Bool) : (me j).lifted f a = 0 := by
    have : (me j).nonce f a = 0 := by
      unfold Fetched.nonce
      rw [show (me j).pads.1 a = 0 from rfl, show (me j).pub a = 0 from rfl, ite_self, add_zero, sub_zero]
      refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_) <;> simp only [me] <;> split_ifs <;> rfl
    rw [Fetched.lifted, this]
    exact Prod.ext (Run.Zero.lift_zero _) (Run.Zero.lift_zero _)
  have zero (Λ) {n} : liftVec Λ (0 : Vec n Fp) 0 = 0 := Run.Zero.lift_zero _
  have W : ∑ j ∈ range 2, packed A1 ((me j).lifted (j = 0) a) = 0 := by
    simp only [lifted, packed, Prod.fst_zero, Prod.snd_zero, app_zero, add_zero, Run.Zero.phase_zero]
    funext i; simp [Moulin.pack]
  have digits : Moulin.unpack 0 + pubDigits A1 0 = commitOf 0 := by
    rw [commit_zero, pubDigits, Prod.fst_zero, Prod.snd_zero, zero, zero, app_zero, add_zero, Run.Zero.phase_zero, add_zero]
    funext i; simp [Moulin.unpack]
  let t (j : ℕ) (f : Bool) : Item := ⟨0 - 0, liftVec k.lift₁ (0 : Vec 5 Fp) 0, (me j).attempt f A1 a⟩
  let b (party : Bool) (j i : ℕ) : Batch := ⟨⟨party, j = 0, k, pk, keyVec s1 - 0, ks j⟩, seat party i, [some (t j (j = 0))], []⟩
  have r : rising (counted [0]) = some [0] := by simp [rising, counted]
  obtain ⟨c, y, e⟩ : ∃ c y, ((b false 1 0).request O [0] []).1 = .ok (c, y) := by
    rw [Batch.request, if_neg (by simp [b, seat]), if_neg (by simp), Batch.spend, r]
    dsimp only
    rw [if_pos (by simp [b])]; exact ⟨_, _, rfl⟩
  let H := hashAt (commitOf 0)
  have mu : (b false 1 0).fixed.mu H [] = take 64 markOut := by
    have g : Gives H (digest call pk []) (take 64 (H (take 64 (H pk.encode) ++ []))) := (Gives.call _).bind ((Gives.call _).bind (.pure _))
    rw [show H pk.encode = plainOut from hash_key _] at g
    exact (value_eq g).trans mu_nil
  have hpick : Gives H (pick call A1 (take 64 markOut) (commitOf 0)) (some (pickFor (commitOf 0))) := by
    have := gives_pick (H := H) A1 (take 64 markOut) (commitOf 0)
    have first : firstPassing (fun j => sampleInBall (H (take 48 (H (hashPoint A1 (take 64 markOut) (commitOf 0) j))))) = some 0 := by
      rw [firstPassing, List.finRange_succ]
      refine List.find?_cons_of_pos (decide_eq_true ?_)
      rw [show H (hashPoint _ _ _ 0) = _ from hash_point, show H _ = _ from hash_ct, Moulin.Witness.ball, ← Moulin.Witness.challenge_val]
      exact Moulin.Witness.challenge.2.2
    rwa [first, Option.map_some, show H (hashPoint _ _ _ 0) = _ from hash_point, show H _ = _ from hash_ct] at this
  have small (i) : |(0 : Pair).1 i| ≤ 8 := by simp
  have small' (i) : |(0 : Pair).2 i| ≤ 8 := by simp
  have z : ∑ j ∈ range 2, ((me j).lifted (j = 0) a).1 + (liftVec Grade.size.lift₁ (0 : Vec 5 Fp) 0 + MoulinUnaided.offsetVec (pickFor (commitOf 0)).offset) +
      scale ball (modq s1.1) = respOf 0 := by simp [lifted, zero, respOf, pickFor, modq_zero]
  have main := correct H 0 A1 s1 [] 2 me ks β 0 a (b false 1 0).fixed (t 1 false) (pickFor (commitOf 0))
  dsimp only [Prod.fst_zero, Prod.snd_zero] at main
  rw [W, digits, mu, show (pickFor (commitOf 0)).c = ball from rfl, z] at main
  replace main := main (by norm_num) (by norm_num) (by simp [me]; rfl) (fun _ _ => rfl) (by simp [ks]) rfl rfl rfl hpick
    (by simp only [β]; rw [ZMod.natCast_zmod_val, add_zero]; exact (congrArg (Accepts _ · 0) (add_sub_cancel ..)).mpr (accepts_at k)) ((resp_short' small).trans_lt (by norm_num))
    (by simp only [lifted, zero, low_key, show s1.2 = 0 from rfl, modq_zero, scale_zero, Prod.snd_zero, sum_const_zero, add_zero, sub_zero]
        exact (modq_zero (n := 6) ▸ size_centred_modq 0).trans (size_le_iff_abs.2 fun _ => by simp))
    ((congrArg weight (hints_none small small' 0)).trans_le (by unfold weight; simp))
  refine ⟨H, fun i => b true i i, b false 1 0, [0], [], c, y, ⟨by simp [Parties.Fine, b, seat], rfl,
    fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, by simp [b, seat], by simp, fun _ _ => ⟨rfl, rfl, .cons (.some rfl) .nil⟩, e⟩, by simp, rfl,
    ⟨rfl, fun _ => rfl⟩, t1_ne, exists_prepared (me 1) false false (by norm_num) pk _ _ _ a,
    fun i hi => exists_prepared (me i) true _ hi pk _ _ _ a, fun e => ?_⟩
  exact Option.some_ne_none _ (main.symm.trans (List.filterMap_eq_nil_iff.1 e 0 (by simp)))
end Refine.MoulinBlock.Honest
