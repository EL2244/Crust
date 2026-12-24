import Refine.Aggregate.Proof.AbsMsgs
import Refine.Aggregate.Proof.Messages.MathDigest
import Refine.Aggregate.Proof.Rounds.Base
import Rust.AggregateVerify.Funs.Messages
open aggregate_verify.inner_hash aggregate_verify.messages

namespace Refine.Aggregate.Messages.Digest
open Aeneas Aeneas.Std Result Refine.Aggregate.Math.Keccak Refine.Aggregate.Math.Sponge Refine.Aggregate.Rounds aggregate_verify

theorem bvs_getD (l : List U64) (i : ℕ) : (bvs l).getD i 0 = l[i]!.bv := by
  by_cases h : i < l.length
  · simp [bvs, h]
  · simp [bvs, h]

theorem repeat_get {α : Type} [Inhabited α] (n : Usize) (x : α) (j : ℕ) (h : j < n.val) :
    (Array.repeat n x).val[j]! = x := by
  rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos h]; rfl

theorem set_get {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α) (j : ℕ) (h : i.val < n.val) :
    (a.set i x).val[j]! = if j = i.val then x else a.val[j]! := by
  have : a.val.length = n.val := by simp
  rw [Array.set_val_eq]
  split_ifs with c
  · subst c; simp_lists
  · simp_lists

theorem tagBound_eq : TAG_BOUND = ok 65536#u64 := by unfold TAG_BOUND; rfl
theorem domBound_eq : DOM_BOUND = ok 16777216#u64 := by unfold DOM_BOUND; rfl
theorem lenBound_spec : LEN_BOUND ⦃ x => x.val = 2 ^ 24 ⦄ := by
  unfold LEN_BOUND
  have hs : 2 ^ 32 ≤ Usize.size := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]
  have hb : (24#i32).val < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step as ⟨x, hx⟩
  rw [hx]
  exact Nat.mod_eq_of_lt (by omega)

theorem iv_word_spec (tag dom : U64) (len : Usize) : iv_word tag dom len ⦃ r =>
    match r with
    | .Ok w => tag.val < 2 ^ 16 ∧ dom.val < 2 ^ 24 ∧ len.val < 2 ^ 24 ∧
        w.val = tag.val + dom.val * 2 ^ 16 + len.val * 2 ^ 40
    | .Err _ => ¬ (tag.val < 2 ^ 16 ∧ dom.val < 2 ^ 24 ∧ len.val < 2 ^ 24) ⦄ := by
  unfold iv_word
  simp only [tagBound_eq, domBound_eq, bind_tc_ok]
  split
  · simp; scalar_tac
  split
  · simp; scalar_tac
  step with lenBound_spec as ⟨b, hb⟩
  split
  · simp; scalar_tac
  have h1 : tag.val < 2 ^ 16 := by scalar_tac
  have h2 : dom.val < 2 ^ 24 := by scalar_tac
  have h3 : len.val < 2 ^ 24 := by scalar_tac
  step as ⟨i3, h3'⟩
  have e3 : i3.val = dom.val * 2 ^ 16 := by
    rw [h3', Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt; simp [U64.size, U64.numBits]; omega
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have e5 : i5.val = len.val := by rw [h5]; simp
  step as ⟨i6, h6⟩
  have e6 : i6.val = len.val * 2 ^ 40 := by
    rw [h6, Nat.shiftLeft_eq, e5]; apply Nat.mod_eq_of_lt; simp [U64.size, U64.numBits]; omega
  step as ⟨i7, h7⟩
  omega

theorem lane_st (s : Array U64 25#usize) (l : ℕ) (h : l < 25) : lane (st s) l = s.val[l]!.bv := by
  have hl : l < s.val.length := by simpa using h
  rw [← lane_stOf _ _ _ hl, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rfl

theorem iv_spec (tag dom : U64) (len : Usize) (hd : dom.val ≠ 0) (ht : dom.val ≠ 0x2c) : iv tag dom len ⦃ r =>
    match r with
    | .Ok s => tag.val < 2 ^ 16 ∧ dom.val < 2 ^ 24 ∧ len.val < 2 ^ 24 ∧ ∀ l < 25,
        s.val[l]!.val = if l = 23 then tag.val + dom.val * 2 ^ 16 + len.val * 2 ^ 40 else 0
    | .Err _ => ¬ (tag.val < 2 ^ 16 ∧ dom.val < 2 ^ 24 ∧ len.val < 2 ^ 24) ⦄ := by
  unfold iv IV_LANE TRANSCRIPT
  · rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
    step with iv_word_spec as ⟨r, hr⟩
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      simpa [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hr
    | Ok w =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step*
      refine ⟨hr.1, hr.2.1, hr.2.2.1, fun l hl => ?_⟩
      subst_vars
      rw [set_get _ _ _ _ (by decide), repeat_get _ _ _ hl]
      by_cases b : l = 23
      · simp [b, hr.2.2.2]
      · simp [b]

theorem iv_pick_spec (salt : Array U64 7#usize) :
    iv_salted messages.TAG MESSAGE_DIGEST 0#usize salt ⦃ r =>
      ∃ s, r = .Ok s ∧ st s = ivM (bvs salt.val) ⦄ := by
  unfold iv_salted MESSAGE_DIGEST messages.TAG
  step with iv_spec 1#u64 41#u64 0#usize (by decide) (by decide) as ⟨r, hr⟩
  cases r with
  | Err e => simp at hr
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    unfold IV_LANE MODE_LANE
    step*
    refine ⟨_, rfl, lane_ext fun l hl => ?_⟩
    obtain ⟨-, -, -, hw⟩ := hr
    have hwl : w.val.length = 25 := by simp
    have hs1 : s1.val.length = 6 := by simpa using s1_post1
    have hi : i.val = 17 := by omega
    rw [lane_st _ _ hl, lane_ivM _ _ hl, val2_post, set_get _ _ _ _ (by decide), s_post2, s2_post, hi]
    by_cases c24 : l = 24
    · subst c24
      rw [if_pos (by simp), if_neg (by omega), if_neg (by omega), if_pos rfl, i1_post, bvs_getD]
      simp
    rw [if_neg (by simpa using c24)]
    by_cases cs : 17 ≤ l ∧ l < 23
    · rw [if_pos cs, List.getElem!_setSlice!_middle _ _ _ _ ⟨cs.1, by omega, by omega⟩, s1_post,
        List.getElem!_slice _ _ _ _ ⟨by simp, by omega⟩, bvs_getD]
      simp
    rw [if_neg cs, List.getElem!_setSlice!_same _ _ _ _ (by omega)]
    apply BitVec.eq_of_toNat_eq
    show (w.val[l]!).val = _
    rw [hw l hl]
    by_cases c23 : l = 23
    · rw [if_pos c23, if_pos c23]; simp
    · rw [if_neg c23, if_neg c23, if_neg c24]; rfl

theorem getD_msgM (c : List Lane) (j : ℕ) :
    (msgM c).getD j 0 = if j = 0 then .ofNat 64 c.length else c.getD (j - 1) 0 := by
  cases j <;> simp [msgM]

@[step] theorem block_spec (code : Slice U64) (t : Usize) (h : 16 * t.val + 16 ≤ Usize.max) :
    messages.block code t ⦃ a => ∀ i < 16, a.val[i]!.bv = blockM (bvs code.val) t.val i ⦄ := by
  unfold messages.block messages.counted_block
  simp only [global_simps]
  split
  · rename_i e
    step*
    · rw [s_post1, s1_post1, i4_post]; omega
    intro i hi
    have hn : n.val = min code.length 15 := by
      rw [n_post]; simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
    have hw : words1.val.length = 16 := by simp
    have hs1 : s1.val.length = n.val := by simpa using s1_post1
    have ht0 : t.val = 0 := by simp [e]
    rw [s_post2, s2_post, blockM, ht0, Nat.mul_zero, Nat.zero_add, getD_msgM]
    by_cases c0 : i = 0
    · subst c0
      rw [if_pos rfl, List.getElem!_setSlice!_same _ _ _ _ (.inl (by omega)), words1_post, set_get _ _ _ _ (by decide),
        if_pos (by simp), i3_post, bvs_length]
      apply BitVec.eq_of_toNat_eq
      show (UScalar.cast .U64 code.len).val = _
      rw [UScalar.cast_val_eq, BitVec.toNat_ofNat]
      simp [Slice.len]
    rw [if_neg c0]
    by_cases c1 : i - 1 < n.val
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, s1_post,
        List.getElem!_slice _ _ _ _ ⟨by scalar_tac, by omega⟩, bvs_getD, Nat.zero_add]
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), words1_post, set_get _ _ _ _ (by decide), if_neg (by simpa using c0),
        repeat_get _ _ _ hi]
      have : code.length ≤ i - 1 := by omega
      simp [bvs, List.getD_eq_getElem?_getD, this]
  · rename_i e
    have ht : 1 ≤ t.val := by
      rcases Nat.eq_zero_or_pos t.val with h0 | h0
      · exact absurd (UScalar.eq_of_val_eq (by simpa using h0)) e
      · exact h0
    have hb : ∀ j, blockM (bvs code.val) t.val j = (bvs code.val).getD (16 * t.val - 1 + j) 0 := fun j => by
      rw [blockM, getD_msgM, if_neg (by omega), show 16 * t.val + j - 1 = 16 * t.val - 1 + j by omega]
    have hr16 (j : ℕ) (hj : j < 16) (l : List U64) (hl : l = List.replicate 16 0#u64) : l[j]!.bv = 0 := by
      rw [hl, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hj]; rfl
    step*
    · intro j hj
      rw [hb, to_slice_mut_back_post, Array.from_slice_val _ _ (by scalar_tac), s2_post, s1_post,
        List.getElem!_slice _ _ _ _ ⟨by scalar_tac, by omega⟩, bvs_getD, from_post, i_post]
    · intro j hj
      have hf : «from».val = 16 * t.val - 1 := by rw [from_post, i_post]
      have hcl : code.val.length = code.length := rfl
      rw [hb, s_post2, s2_post]
      by_cases c : j < code.length - «from».val
      · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp [s1_post]; omega, by simpa using hj⟩, s1_post,
          Nat.sub_zero, List.getElem!_drop, bvs_getD, hf]
      · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by simp [s1_post]; omega), hr16 j hj _ (by simp)]
        have : code.length ≤ 16 * t.val - 1 + j := by omega
        simp [bvs, List.getD_eq_getElem?_getD, this]
    · intro j hj
      rw [hb, hr16 j hj _ (by simp)]
      have : code.length ≤ 16 * t.val - 1 + j := by scalar_tac
      simp [bvs, List.getD_eq_getElem?_getD, this]

end Refine.Aggregate.Messages.Digest
