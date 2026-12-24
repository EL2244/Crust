import Refine.Aggregate.Proof.Messages.DigestIv
import Refine.Aggregate.Proof.Rounds.Keccak
open aggregate_verify.inner_hash aggregate_verify.messages

namespace Refine.Aggregate.Messages.Digest
open Aeneas Aeneas.Std Result Refine.Aggregate.Math.Keccak Refine.Aggregate.Math.Sponge Refine.Aggregate.Rounds aggregate_verify ControlFlow

theorem digestLen_eq : messages.DIGEST = ok 7#usize := by
  unfold messages.DIGEST shake.hw
  rw [if_neg (by decide)]

theorem callsM_le (n : ℕ) (h : n < 2 ^ 24) : 1 ≤ callsM n ∧ callsM n ≤ 2 ^ 20 := by unfold callsM; omega

theorem get_eq {α : Type} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) : l[i] = l[i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem bvs_seven (d : Array U64 7#usize) (f : ℕ → Lane) (h : ∀ i < 7, d.val[i]!.bv = f i) :
    bvs d.val = (List.range 7).map f := by
  have hd : d.val.length = 7 := by simp
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < 7 := by simpa using h2
  simp only [bvs, List.getElem_map, List.getElem_range]
  rw [get_eq, h i hi]

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem usize_big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

@[step] theorem started_spec (salt : Array U64 7#usize) (l : MessageList) :
    messages.started salt l ⦃ r => ∃ s n, r = some (s, n) ∧ st s = ivM (bvs salt.val) ∧
      n.val = callsM l.code.length ⦄ := by
  unfold messages.started MSG
  step with iv_pick_spec as ⟨r, w, hr, hw⟩
  subst hr
  simp only [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  step*
  refine ⟨_, _, rfl, hw, ?_⟩
  simp [callsM, *]

theorem one_loop_spec (salt : List Lane) (l : MessageList) (n : Usize) (s : Array U64 25#usize)
    (hn : n.val ≤ 2 ^ 20) (hs : st s = stateM salt (bvs l.code.val) 0) :
    messages.digest_one_loop { start := 0#usize, «end» := n } l s
    ⦃ r => st r = stateM salt (bvs l.code.val) n.val ⦄ := by
  unfold messages.digest_one_loop
  refine range_loop _ n (fun t s => st s = stateM salt (bvs l.code.val) t) _ ?_ ?_ _ _ (by simp) hs
  · intro t it it' s ht hI hx
    have := usize_big
    simp only [messages.digest_one_loop.body, hx, bind_tc_ok]
    unfold MSG messages.ROUNDS
    step*
    refine ⟨_, rfl, ?_⟩
    have hsl : s.val.length = 25 := by simp
    have hal : a.val.length = 16 := by simp
    have h4 : s4.val = a.val := by simp [s4_post, s3_post]
    have g (w : ℕ) (hw : w < 25) : lane (st s6) w =
        (if w = 16 then 0#u64 else (s.val.setSlice! 0 a.val)[w]!).bv := by
      rw [lane_st _ _ hw, s6_post, set_get _ _ _ _ (by decide), s1_post2, h4]; rfl
    have e : stateM salt (bvs l.code.val) (t.val + 1) = keccakP 12 (fillM (bvs l.code.val) t.val (st s)) := by
      rw [hI]; rfl
    refine s7_post.trans ((congrArg (keccakP 12) ?_).trans e.symm)
    refine eq_fillM (fun w hw => ?_) ?_ fun w h1 h2 => ?_
    · rw [g w (by omega), if_neg (by omega), List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
      exact (a_post w hw).trans (by rw [deref_val])
    · rw [g 16 (by omega), if_pos rfl]; rfl
    · rw [g w h2, if_neg (by omega), List.getElem!_setSlice!_suffix _ _ _ _ (by omega), lane_st _ _ h2]
  · intro it it' s hI hx
    simp only [messages.digest_one_loop.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩

@[step] theorem digest_one_spec (salt : Array U64 7#usize) (l : MessageList) (h : l.code.length < 2 ^ 24) :
    messages.digest_one salt l
    ⦃ r => ∃ d, r = some d ∧ bvs d.val = digestM (bvs salt.val) (bvs l.code.val) ⦄ := by
  unfold messages.digest_one
  step as ⟨o, s, n, ho, hs, hn⟩
  subst ho
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, digestLen_eq]
  step with one_loop_spec (bvs salt.val) as ⟨s1, h1⟩
  · have := callsM_le _ h; omega
  · simpa [stateM] using hs
  step*
  refine ⟨_, rfl, ?_⟩
  have hv : (to_slice_mut_back s4).val = s1.val.take 7 := by
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by scalar_tac), s4_post, s3_post]
    simp [List.slice]
  refine bvs_seven _ _ fun i hi => ?_
  rw [bvs_length, ← hn, ← h1, lane_st _ _ (by omega), hv]
  simp_lists

def wAt (s : Array (Array U64 8#usize) 25#usize) (w k : ℕ) : Lane := s.val[w]!.val[k]!.bv

theorem column_wAt (s : Array (Array U64 8#usize) 25#usize) (k : ℕ) :
    stOf (fun w => w.val[k]!.bv) s = column (wAt s) k := by
  refine lane_ext fun l hl => ?_
  have hl' : l < s.val.length := by simpa using hl
  rw [lane_column _ _ _ hl, ← lane_stOf _ _ _ hl', wAt, List.getElem!_eq_getElem?_getD (l := s.val),
    List.getElem?_eq_getElem hl']
  rfl

@[step] theorem put_spec (s : Array (Array U64 8#usize) 25#usize) (k : Usize) (words : Slice U64) (hk : k.val < 8)
    (hw : words.length ≤ 25) : messages.put s k words ⦃ r => ∀ w < 25, ∀ j,
      wAt r w j = if j = k.val ∧ w < words.length then words.val[w]!.bv else wAt s w j ⦄ := by
  unfold messages.put messages.put_loop
  refine range_loop _ words.len (fun t r => ∀ w < 25, ∀ j,
    wAt r w j = if j = k.val ∧ w < t then words.val[w]!.bv else wAt s w j) _ ?_ ?_ _ _ (by simp) (by simp)
  · intro t it it' r ht hI hx
    simp only [messages.put_loop.body, hx, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun w hw j => ?_⟩
    have hb := hI w hw j
    have ht' : t.val < words.length := by simpa using ht
    rw [wAt, index_mut_back_post, set_get _ _ _ _ (by scalar_tac)]
    by_cases c : w = t.val
    · rw [if_pos c, a1_post, set_get _ _ _ _ (by simpa using hk), a_post, i1_post, get_eq, get_eq, ← c]
      by_cases d : j = k.val
      · rw [if_pos d, if_pos ⟨d, by omega⟩]
      · rw [if_neg d, if_neg fun x => d x.1]
        rw [if_neg fun x => d x.1] at hb
        exact hb
    · rw [if_neg c]
      refine hb.trans (if_congr ?_ rfl rfl)
      omega
  · intro it it' s hI hx
    simp only [messages.put_loop.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩

@[step] theorem digest_in_spec (s : Array (Array U64 8#usize) 25#usize) (k : Usize) (hk : k.val < 8) :
    messages.digest_in s k ⦃ d => bvs d.val = (List.range 7).map (wAt s · k.val) ⦄ := by
  unfold messages.digest_in messages.digest_in_loop
  simp only [bind_tc_ok, digestLen_eq]
  have : loop (fun (iter1, d1) => messages.digest_in_loop.body s k iter1 d1)
      (({ start := 0#usize, «end» := 7#usize } : core.ops.range.Range Usize), Array.repeat 7#usize 0#u64)
      ⦃ d => ∀ i < 7, d.val[i]!.bv = wAt s i k.val ⦄ := by
    refine range_loop _ 7#usize (fun t d => ∀ i < t, d.val[i]!.bv = wAt s i k.val) _ ?_ ?_ _ _ (by simp) (by simp)
    · intro t it it' r ht hI hx
      simp only [messages.digest_in_loop.body, hx, bind_tc_ok]
      step*
      refine ⟨_, rfl, fun i hi => ?_⟩
      rw [a1_post, set_get _ _ _ _ ht]
      split_ifs with c
      · rw [i1_post, a_post, wAt, get_eq, get_eq, c]
      · exact hI i (by omega)
    · intro it it' s hI hx
      simp only [messages.digest_in_loop.body, hx, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩
  exact WP.spec_mono this fun d hd => bvs_seven _ _ hd

end Refine.Aggregate.Messages.Digest
