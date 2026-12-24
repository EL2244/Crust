import Refine.Aggregate.Proof.Messages.DigestOne

namespace Refine.Aggregate.Messages.Digest
open Aeneas Aeneas.Std Result Refine.Aggregate.Math.Keccak Refine.Aggregate.Math.Sponge Refine.Aggregate.Rounds aggregate_verify ControlFlow

variable {T : Type} (inst : core.borrow.Borrow T messages.MessageList)

def Lends (ls : List T) (code : ℕ → List Lane) : Prop :=
  ∀ k (h : k < ls.length), ∃ l, inst.borrow ls[k] = ok l ∧ bvs l.code.val = code k ∧ (code k).length < 2 ^ 24

def Calls4 (calls : Array Usize 4#usize) (n : ℕ) (code : ℕ → List Lane) : Prop :=
  ∀ k < 4, calls.val[k]!.val = if k < n then callsM (code k).length else 0

theorem started_four_spec (salt : Array U64 7#usize) (four : Slice T) (code : ℕ → List Lane) (h4 : four.length ≤ 4)
    (h : Lends inst four.val code) : messages.started_four inst salt four ⦃ r => ∃ s calls, r = some (s, calls) ∧
      (∀ k < four.length, column (wAt s) k = ivM (bvs salt.val)) ∧ Calls4 calls four.length code ⦄ := by
  unfold messages.started_four messages.started_four_loop
  refine range_loop _ four.len (fun t (q : Array (Array U64 8#usize) 25#usize × Array Usize 4#usize) =>
    (∀ k < t, column (wAt q.1) k = ivM (bvs salt.val)) ∧ Calls4 q.2 t code) _ ?_ ?_ _ _ (by simp) ?_
  · rintro t it it' ⟨s, calls⟩ ht ⟨hI, hC⟩ hx
    have ht' : t.val < four.val.length := by simpa using ht
    obtain ⟨l, hb, hc, hl⟩ := h t.val ht'
    have hl' : l.code.length = (code t.val).length := by rw [← hc, bvs_length]
    simp only [messages.started_four_loop.body, hx, bind_tc_ok]
    step as ⟨x, hx'⟩
    rw [hx', hb, bind_tc_ok]
    step as ⟨o, iv, n, ho, hiv, hn⟩
    subst ho
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun k hk => lane_ext fun w hw => ?_, fun k hk => ?_⟩
    · have e1 : s1.val = o.val := by simp [s1_post]
      have e2 : s1.length = 25 := by simp [s1_post]
      rw [lane_column _ _ _ hw, s2_post w hw]
      by_cases c : k = t.val
      · rw [if_pos ⟨c, by omega⟩, e1, ← lane_st _ _ hw, hiv]
      · rw [if_neg fun x => c x.1, ← hI k (by omega), lane_column _ _ _ hw]
    · simp only
      rw [a_post, set_get _ _ _ _ (by scalar_tac)]
      by_cases c : k = t.val
      · rw [if_pos c, if_pos (by omega), hn, hl', c]
      · rw [if_neg c, hC k hk]
        exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨s, calls⟩ hI hx
    simp only [messages.started_four_loop.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, _, _, rfl, hI⟩
  · refine ⟨by simp, fun k hk => ?_⟩
    simp only
    rw [repeat_get _ _ _ hk]; simp

theorem put_blocks_spec (s : Array (Array U64 8#usize) 25#usize) (four : Slice T) (calls : Array Usize 4#usize)
    (t : Usize) (code : ℕ → List Lane) (h4 : four.length ≤ 4) (h : Lends inst four.val code) (ht : t.val ≤ 2 ^ 20) :
    messages.put_blocks inst s four calls t ⦃ (live, r) =>
      (∀ k < four.length, t.val < calls.val[k]!.val → live.val.testBit k) ∧ ∀ w < 25, ∀ k, wAt r w k =
        if k < four.length ∧ t.val < calls.val[k]!.val ∧ w < 16 then blockM (code k) t.val w else wAt s w k ⦄ := by
  unfold messages.put_blocks messages.put_blocks_loop
  refine range_loop _ four.len (fun n (q : Array (Array U64 8#usize) 25#usize × U8) =>
    (∀ k < n, t.val < calls.val[k]!.val → q.2.val.testBit k) ∧ ∀ w < 25, ∀ k, wAt q.1 w k =
      if k < n ∧ t.val < calls.val[k]!.val ∧ w < 16 then blockM (code k) t.val w else wAt s w k)
    _ ?_ ?_ _ _ (by simp) (by simp)
  · rintro i it it' ⟨r, live⟩ hi ⟨hL, hI⟩ hx
    have hi' : i.val < four.val.length := by simpa using hi
    obtain ⟨l, hb, hc, hl⟩ := h i.val hi'
    have := usize_big
    simp only [messages.put_blocks_loop.body, hx, bind_tc_ok]
    step as ⟨x, hx'⟩
    rw [get_eq] at hx'
    split
    · have hlt : t.val < calls.val[i.val]!.val := by rw [← hx']; scalar_tac
      step as ⟨y, hy⟩
      rw [hy, hb, bind_tc_ok]
      step*
      refine ⟨_, rfl, fun k hk hk' => ?_, fun w hw k => ?_⟩
      · have e : i1.val = 2 ^ i.val := by
          rw [i1_post, Nat.one_shiftLeft]
          refine Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show i.val ≤ 4 by scalar_tac)) ?_)
          simp [U8.size, U8.numBits]
        show live1.val.testBit k = true
        rw [live1_post, UScalar.val_or, Nat.testBit_or, e]
        by_cases c : k = i.val
        · rw [c, Nat.testBit_two_pow_self, Bool.or_true]
        · rw [show live.val.testBit k = true from hL k (by omega) hk', Bool.true_or]
      · have e1 : s2.val = a.val := by simp [s2_post]
        have e2 : s2.length = 16 := by simp [s2_post]
        simp only
        rw [s3_post w hw, e2, e1]
        by_cases c : k = i.val ∧ w < 16
        · rw [if_pos c, if_pos ⟨by omega, c.1 ▸ hlt, c.2⟩, a_post w c.2, c.1, ← hc, deref_val]
        · rw [if_neg c, hI w hw k]
          exact if_congr (by omega) rfl rfl
    · have hlt : ¬ t.val < calls.val[i.val]!.val := by rw [← hx']; scalar_tac
      refine (WP.spec_ok _).2 ⟨_, rfl, fun k hk hk' => hL k ?_ hk', fun w hw k => ?_⟩
      · by_contra c
        exact hlt ((show k = i.val by omega) ▸ hk')
      · rw [hI w hw k]
        refine if_congr ⟨fun x => ⟨by omega, x.2⟩, fun x => ⟨?_, x.2⟩⟩ rfl rfl
        by_contra c
        exact hlt ((show k = i.val by omega) ▸ x.2.1)
  · rintro it it' ⟨s, calls⟩ hI hx
    simp only [messages.put_blocks_loop.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩

theorem take_digests_spec (s : Array (Array U64 8#usize) 25#usize) (calls : Array Usize 4#usize) (t : Usize)
    (out : Array (Array U64 7#usize) 4#usize) (ht : t.val ≤ 2 ^ 20) :
    messages.take_digests s calls t out ⦃ r => ∀ k < 4, bvs r.val[k]!.val =
      if calls.val[k]!.val = t.val + 1 then (List.range 7).map (wAt s · k) else bvs out.val[k]!.val ⦄ := by
  unfold messages.take_digests messages.take_digests_loop
  refine WP.spec_mono (range_loop _ 4#usize (fun n r => ∀ k < 4, bvs r.val[k]!.val =
    if k < n ∧ calls.val[k]!.val = t.val + 1 then (List.range 7).map (wAt s · k) else bvs out.val[k]!.val)
    (fun r => ∀ k < 4, bvs r.val[k]!.val =
      if k < 4 ∧ calls.val[k]!.val = t.val + 1 then (List.range 7).map (wAt s · k) else bvs out.val[k]!.val)
    ?_ ?_ _ _ (by simp) (by simp)) fun r hr k hk => by rw [hr k hk]; simp only [hk, true_and]
  · intro i it it' r hi hI hx
    have hi' : i.val < 4 := hi
    have := usize_big
    simp only [messages.take_digests_loop.body, hx, bind_tc_ok]
    step as ⟨x, hx'⟩
    rw [get_eq] at hx'
    step as ⟨y, hy⟩
    split
    · have he : calls.val[i.val]!.val = t.val + 1 := by rw [← hx']; scalar_tac
      step*
      refine ⟨_, rfl, fun k hk => ?_⟩
      rw [a1_post, set_get _ _ _ _ hi]
      by_cases c : k = i.val
      · rw [if_pos c, if_pos ⟨by omega, c ▸ he⟩, a_post, c]
      · rw [if_neg c, hI k hk]
        exact if_congr (by omega) rfl rfl
    · have he : ¬ calls.val[i.val]!.val = t.val + 1 := by rw [← hx']; scalar_tac
      refine (WP.spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
      rw [hI k hk]
      refine if_congr ⟨fun x => ⟨by omega, x.2⟩, fun x => ⟨?_, x.2⟩⟩ rfl rfl
      by_contra c
      exact he ((show k = i.val by omega) ▸ x.2)
  · intro it it' s hI hx
    simp only [messages.take_digests_loop.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩

end Refine.Aggregate.Messages.Digest
