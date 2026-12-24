import Refine.Aggregate.Proof.Rounds.MathRound
import Refine.Aggregate.Proof.Rounds.Round
import Rust.AggregateVerify.Funs.Keccak
open Refine.Aggregate.Math.Keccak aggregate_verify
namespace Refine.Aggregate.Rounds
open Aeneas Aeneas.Std Result Refine.Aggregate.Math.Keccak ControlFlow Rust

abbrev vl := U64.Insts.Aggregate_verifyKeccakLanes
theorem vxor_eq (a b : Lane) : vl.xor (wordOfLane a) (wordOfLane b) = ok (wordOfLane (a ^^^ b)) := rfl
theorem vsplat_eq (a : U64) : vl.splat a = ok (wordOfLane a.bv) := rfl
theorem vxor5_eq (a b c d e : Lane) : vl.xor5 (wordOfLane a) (wordOfLane b) (wordOfLane c) (wordOfLane d) (wordOfLane e) =
    ok (wordOfLane (a ^^^ b ^^^ c ^^^ d ^^^ e)) := by
  simp only [U64.Insts.Aggregate_verifyKeccakLanes.xor5, lift, bind_tc_ok]
  rfl
theorem vchi_eq (a b c : Lane) :
    vl.chi (wordOfLane a) (wordOfLane b) (wordOfLane c) = ok (wordOfLane (a ^^^ (~~~b &&& c))) := by
  simp only [U64.Insts.Aggregate_verifyKeccakLanes.chi, lift, bind_tc_ok]
  rfl
theorem vrol_eq (L R : I32) (a : Lane) (h : 0 < L.val ∧ L.val < 64 ∧ L.val + R.val = 64) :
    vl.rol L R (wordOfLane a) = ok (wordOfLane (a.rotateLeft L.val.toNat)) := by
  apply eq_ok
  simp only [U64.Insts.Aggregate_verifyKeccakLanes.rol]
  step*
  have e : i1.val = L.val.toNat := by rw [i1_post, IScalar.hcast_val_eq]; simp; omega
  rw [← e]; rfl

abbrev Regs := U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64
def Regs.st : Regs → State
  | (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24) => #v[a0.bv, a1.bv, a2.bv, a3.bv, a4.bv, a5.bv, a6.bv, a7.bv, a8.bv, a9.bv, a10.bv, a11.bv, a12.bv, a13.bv, a14.bv, a15.bv, a16.bv, a17.bv, a18.bv, a19.bv, a20.bv, a21.bv, a22.bv, a23.bv, a24.bv]

set_option maxRecDepth 20000 in
theorem rounds_turn (it it' : core.slice.iter.Iter U64) (k : U64) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : Lane)
    (h : core.slice.iter.IteratorSliceIter.next it = ok (some k, it')) :
    keccak.rounds_loop.body vl it (wordOfLane a0) (wordOfLane a1) (wordOfLane a2) (wordOfLane a3) (wordOfLane a4) (wordOfLane a5) (wordOfLane a6) (wordOfLane a7) (wordOfLane a8) (wordOfLane a9) (wordOfLane a10) (wordOfLane a11) (wordOfLane a12) (wordOfLane a13) (wordOfLane a14) (wordOfLane a15) (wordOfLane a16) (wordOfLane a17) (wordOfLane a18) (wordOfLane a19) (wordOfLane a20) (wordOfLane a21) (wordOfLane a22) (wordOfLane a23) (wordOfLane a24)
      ⦃ r => ∃ s, r = cont (it', s) ∧ Regs.st s = Math.Keccak.round #v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] k.bv ⦄ := by
  unfold keccak.rounds_loop.body
  rw [h, bind_tc_ok]
  simp only [uncurry_apply_pair]
  repeat first
    | with_reducible refine bind_eq (vxor5_eq _ _ _ _ _) ?_
    | with_reducible refine bind_eq (vrol_eq _ _ _ (by decide)) ?_
    | with_reducible refine bind_eq (vchi_eq _ _ _) ?_
    | with_reducible refine bind_eq (vsplat_eq _) ?_
    | with_reducible refine bind_eq (vxor_eq _ _) ?_
  rw [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [round_eq_flat]
  rfl

theorem lanes_eq (A : State) : #v[lane A 0, lane A 1, lane A 2, lane A 3, lane A 4, lane A 5, lane A 6, lane A 7, lane A 8, lane A 9, lane A 10, lane A 11, lane A 12, lane A 13, lane A 14, lane A 15, lane A 16, lane A 17, lane A 18, lane A 19, lane A 20, lane A 21, lane A 22, lane A 23, lane A 24] = A := by
  refine lane_ext fun l hl => ?_
  interval_cases l <;> rfl
theorem st_list (s : Array U64 25#usize) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : U64) (h : s.val = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24]) :
    st s = Regs.st (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24) := by
  refine lane_ext fun l hl => ?_
  rw [← lane_stOf _ _ _ (by simpa using hl)]
  simp only [h]
  interval_cases l <;> rfl

set_option maxRecDepth 20000 in
@[step] theorem rounds_spec (s : Array U64 25#usize) (rc : Slice U64) :
    keccak.rounds vl s rc ⦃ s' => st s' = (rc.val.map U64.bv).foldl Math.Keccak.round (st s) ⦄ := by
  unfold keccak.rounds
  repeat with_reducible refine bind_eq (index_eq _ _ (by decide)) ?_
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  unfold keccak.rounds_loop
  refine WP.spec_bind (yields_loop _ rc.val (fun pre q => Regs.st q = (pre.map U64.bv).foldl Math.Keccak.round (st s))
    (fun q => Regs.st q = (rc.val.map U64.bv).foldl Math.Keccak.round (st s)) ?_ ?_ (yields_slice_zero rc) [] _ rfl ?_) ?_
  · rintro it it' ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩ h1 h2
    simp only [keccak.rounds_loop.body, h1, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, h2⟩
  · rintro pre x rest it it' ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩ _ h1 h2
    refine WP.spec_mono (rounds_turn it it' x a0.bv a1.bv a2.bv a3.bv a4.bv a5.bv a6.bv a7.bv a8.bv a9.bv a10.bv a11.bv a12.bv a13.bv a14.bv a15.bv a16.bv a17.bv a18.bv a19.bv a20.bv a21.bv a22.bv a23.bv a24.bv h1) ?_
    rintro r ⟨q, rfl, hq⟩
    refine Or.inl ⟨q, rfl, ?_⟩
    rw [hq, List.map_append, List.foldl_append, ← h2]
    rfl
  · exact lanes_eq (st s)
  · rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩ h
    simp only [uncurry_apply_pair, WP.spec_ok]
    exact (st_list _ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 rfl).trans h

end Refine.Aggregate.Rounds
