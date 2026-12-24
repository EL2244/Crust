import Refine.Aggregate.Proof.Rounds.KeccakRounds
open Refine.Aggregate.Math.Keccak aggregate_verify
namespace Refine.Aggregate.Rounds
open Aeneas Aeneas.Std Result Refine.Aggregate.Math.Keccak ControlFlow Rust

theorem vRC_bv : shake.RC.val.map U64.bv = RC := by unfold shake.RC; decide +kernel
theorem last_rounds (n i : ℕ) (hn : n ≤ 24) (hi : i = 24 - n) (l : List U64) (hl : l = shake.RC.val.drop i) (A : State) :
    (l.map U64.bv).foldl Math.Keccak.round A = keccakP n A := by
  rw [hl, List.map_drop, vRC_bv, keccakP_eq n hn, hi]

@[step] theorem permute_spec (s : Array U64 25#usize) (n : Usize) (hn : n.val ≤ 24) :
    keccak.permute s n ⦃ s' => st s' = keccakP n.val (st s) ⦄ := by
  unfold keccak.permute
  step as ⟨i, hi⟩
  step as ⟨rc, hrc⟩
  step as ⟨s', hs⟩
  rw [hs]
  exact last_rounds _ i.val hn (by scalar_tac) _ (by simpa using hrc) _
@[step] theorem permute_one_spec (s : Array U64 25#usize) (n : Usize) (hn : n.val ≤ 24) :
    keccak.permute_one s n ⦃ s' => st s' = keccakP n.val (st s) ⦄ := permute_spec s n hn
abbrev Wide := Array (Array U64 8#usize) 25#usize
abbrev col (k : ℕ) : Array U64 8#usize → Lane := fun w => w.val[k]!.bv

theorem col_set (w : Array U64 8#usize) (k : Usize) (hk : k.val < 8) (v : U64) (j : ℕ) :
    col j (w.set k v) = if k.val = j then v.bv else col j w := by
  have hw : w.val.length = 8 := by simp
  unfold col
  rw [Array.set_val_eq]
  by_cases h : k.val = j
  · subst h; simp [hk]
  · simp [h, List.getElem!_eq_getElem?_getD]

theorem gather_spec (s : Wide) (k : Usize) (hk : k.val < 8) (a : Array U64 25#usize) :
    keccak.permute_state_loop0 { start := 0#usize, «end» := 25#usize } s k a ⦃ a' => st a' = stOf (col k.val) s ⦄ := by
  unfold keccak.permute_state_loop0
  refine range_loop _ 25#usize (fun i a => ∀ l < i, lane (st a) l = lane (stOf (col k.val) s) l) _ ?_ ?_ _ _ (by decide)
    (fun l hl => absurd hl (by simp))
  · intro i it it' b hi h e
    have hi : i.val < 25 := hi
    simp only [keccak.permute_state_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨w, hw⟩
    step as ⟨x, hx⟩
    step as ⟨c, hc⟩
    refine ⟨c, rfl, fun l hl => ?_⟩
    rw [hc, lane_stOf_set _ _ _ _ _ (by omega)]
    split
    · rename_i h1
      rw [← h1, ← lane_stOf _ _ _ (by simpa using hi), ← hw, hx]
      simp [col, hk]
    · exact h l (by omega)
  · intro it it' b h e
    simp only [keccak.permute_state_loop0.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨b, rfl, lane_ext h⟩

theorem scatter_spec (s : Wide) (k : Usize) (hk : k.val < 8) (a : Array U64 25#usize) :
    keccak.permute_state_loop1 { start := 0#usize, «end» := 25#usize } s k a
      ⦃ s' => ∀ j, stOf (col j) s' = if k.val = j then st a else stOf (col j) s ⦄ := by
  unfold keccak.permute_state_loop1
  refine range_loop _ 25#usize (fun i b => ∀ j, ∀ l < 25, lane (stOf (col j) b) l =
    if k.val = j ∧ l < i then lane (st a) l else lane (stOf (col j) s) l) _ ?_ ?_ _ _ (by decide) (fun j l hl => by simp)
  · intro i it it' b hi h e
    have hi : i.val < 25 := hi
    simp only [keccak.permute_state_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨w, back, hw, hb⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, fun j l hl => ?_⟩
    rw [hb, lane_stOf_set _ _ _ _ _ hl, hc, col_set _ _ hk]
    by_cases h1 : i.val = l
    · subst h1
      have := h j i.val hi
      rw [← lane_stOf _ _ _ (by simpa using hi), ← hw] at this
      rw [if_pos rfl, this, hx, lane_stOf U64.bv a _ (by simpa using hi)]
      by_cases h2 : k.val = j <;> simp [h2]
    · rw [if_neg h1, h j l hl]
      exact if_congr (and_congr_right fun _ => by omega) rfl rfl
  · intro it it' b h e
    simp only [keccak.permute_state_loop1.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨b, rfl, fun j => lane_ext fun l hl => ?_⟩
    rw [h j l hl]
    have hl' : l < (25#usize : Usize).val := hl
    by_cases h2 : k.val = j <;> simp [h2, hl]

@[step] theorem permute_state_spec (s : Wide) (k : Usize) (rc : Slice U64) (hk : k.val < 8) :
    keccak.permute_state s k rc ⦃ s' => ∀ j, stOf (col j) s' =
      if k.val = j then (rc.val.map U64.bv).foldl Math.Keccak.round (stOf (col j) s) else stOf (col j) s ⦄ := by
  unfold keccak.permute_state
  step with gather_spec s k hk as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine WP.spec_mono (scatter_spec s k hk b) fun s' h j => ?_
  rw [h j, hb, ha]
  split
  · rename_i e; rw [e]
  · rfl

theorem bit_iff (x : U8) (k : ℕ) : (x.val >>> k) &&& 1 = 1 ↔ x.val.testBit k := by
  rw [Nat.testBit, Nat.and_comm]
  simp [Nat.one_and_eq_mod_two]

theorem permute_on_loop_spec (s : Wide) (live : U8) (rc : Slice U64) :
    keccak.permute_on_loop { start := 0#usize, «end» := 8#usize } s live rc ⦃ s' => ∀ j < 8, live.val.testBit j →
      stOf (col j) s' = (rc.val.map U64.bv).foldl Math.Keccak.round (stOf (col j) s) ⦄ := by
  unfold keccak.permute_on_loop
  refine range_loop _ 8#usize (fun i b => ∀ j, stOf (col j) b =
    if j < i ∧ live.val.testBit j then (rc.val.map U64.bv).foldl Math.Keccak.round (stOf (col j) s) else stOf (col j) s)
    _ ?_ ?_ _ _ (by decide) (fun j => by simp)
  · intro i it it' b hi h e
    have hi : i.val < 8 := hi
    simp only [keccak.permute_on_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hb : y = 1#u8 ↔ live.val.testBit i.val := by
      rw [← bit_iff, ← hx, UScalar.eq_equiv]
      simp [hy]
    split
    · rename_i h1
      step as ⟨c, hc⟩
      refine ⟨c, rfl, fun j => ?_⟩
      rw [hc j, h j]
      by_cases h2 : i.val = j
      · subst h2; simp [hb.1 h1]
      · rw [if_neg h2]
        exact if_congr (and_congr_left fun _ => by omega) rfl rfl
    · rename_i h1
      rw [WP.spec_ok]
      refine ⟨b, rfl, fun j => ?_⟩
      rw [h j]
      by_cases h2 : i.val = j
      · subst h2; simp [mt hb.2 h1]
      · exact if_congr (and_congr_left fun _ => by omega) rfl rfl
  · intro it it' b h e
    simp only [keccak.permute_on_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨b, rfl, fun j h1 h2 => by rw [h j, if_pos ⟨h1, h2⟩]⟩

@[step] theorem permute_on_spec (p : keccak.Path) (s : Wide) (live : U8) (n : Usize) (hn : n.val ≤ 24) :
    keccak.permute_on p s live n ⦃ s' => ∀ k < 8, live.val.testBit k →
      stOf (col k) s' = keccakP n.val (stOf (col k) s) ⦄ := by
  unfold keccak.permute_on
  step
  step as ⟨i, hi⟩
  step as ⟨rc, hrc⟩
  refine WP.spec_mono (permute_on_loop_spec s live rc) fun s' h k h1 h2 => ?_
  rw [h k h1 h2]
  exact last_rounds _ i.val hn (by scalar_tac) _ (by simpa using hrc) _

@[step] theorem permute_wide_spec (s : Wide) (live : U8) (n : Usize) (hn : n.val ≤ 24) :
    keccak.permute_wide s live n ⦃ s' => ∀ k < 8, live.val.testBit k →
      stOf (fun w => w.val[k]!.bv) s' = keccakP n.val (stOf (fun w => w.val[k]!.bv) s) ⦄ := by
  simp only [keccak.permute_wide, keccak.Path.current, keccak.path, bind_tc_ok]
  exact permute_on_spec _ s live n hn

@[step] theorem permute_four_spec (s : Wide) (live : U8) (n : Usize) (hn : n.val ≤ 24) :
    keccak.permute_four s live n ⦃ s' => ∀ k < 4, live.val.testBit k →
      stOf (fun w => w.val[k]!.bv) s' = keccakP n.val (stOf (fun w => w.val[k]!.bv) s) ⦄ := by
  unfold keccak.permute_four
  step as ⟨m, hm⟩
  refine WP.spec_mono (permute_wide_spec s m n hn) fun s' h k h1 h2 => h k (by omega) ?_
  rw [hm, UScalar.val_and, Nat.testBit_and, h2]
  interval_cases k <;> rfl

end Refine.Aggregate.Rounds
