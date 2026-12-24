import Refine.NunatakCores.Statement.Pads
import Refine.SeedEngine.Proof.Plan.Calls
import Refine.SeedEngine.Proof.Small
import Refine.SeedEngine.Proof.Fq
import Refine.SeedEngine.Proof.Wire
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Proof.Hash
import Refine.Mldsa.Proof.Ntt
import Refine.Mldsa.Proof.Pack
import Refine.Mldsa.Proof.Wipe
/-! # The streams of pads -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
set_option linter.unusedSectionVars false
variable [X : nunatak_cores.Ext]

/-- The pads of a step of the code. -/
def pads (st : sign.Step) (sh : key.Share) (layer : Slice (Array U8 32#usize)) : Pads :=
  padsOf sh (keyBytes layer.val) st.signers.val (bytes st.d.val)
/-- What the streams of a step need: n holders, with one layer key each. -/
structure Ready (st : sign.Step) (sh : key.Share) (layer : Slice (Array U8 32#usize)) (n : ℕ) : Prop where
  small : n ≤ 31
  me : sh.me.val < n
  keys : layer.val.length = n
  signers : st.signers.val < 2 ^ n
  number : st.number.val < 256
  stages : sh.group.profile.stages.val < 256

theorem listed_lt {S n : ℕ} (h : S < 2 ^ n) : ∀ l ∈ listed S, l < n := fun l hl => by
  have := (Batch.Proof.mem_listed.1 hl).2
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
  exact absurd this (by simp)
theorem others_lt {st sh layer n} (h : Ready st sh layer n) : ∀ l ∈ (pads st sh layer).others, l < n :=
  fun l hl => listed_lt h.signers l (List.mem_of_mem_filter hl)
theorem shl_rule (k : I32) (h : 0 ≤ k.val) (h' : k.val < 64) : (1#u64 <<< k : Result U64) ⦃ _ => True ⦄ := by
  step
theorem others_spec {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) :
    sign.Step.others st sh.me L ⦃ r => nats r.val = (pads st sh layer).others ⦄ := by
  have := h.small; have := h.me
  unfold sign.Step.others rule.PADS view.Limits.holds
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [bind_tc_ok, if_true, lift]
  refine spec_bind (Deal.one_shl sh.me (by omega)) fun i hi => spec_mono (Batch.Proof.members_spec _) fun r hr => ?_
  have e := Residue.members_without st.signers (j := sh.me.val) (by omega) hi
  rw [hr, pads, padsOf, Pads.others, listed, listed, List.filter_filter]
  refine List.filter_congr fun l hl => ?_
  have hl := List.mem_range.1 hl
  have := Finset.ext_iff.1 e l
  simp only [mem_members, Finset.mem_erase, hl, true_and] at this
  rw [Bool.eq_iff_iff, this]; simp
theorem joined_three (a b c : Slice U8) :
    joined (Array.make 3#usize [a, b, c]).to_slice = bytes a.val ++ bytes b.val ++ bytes c.val := by simp [joined, Rust.parts]
theorem pads_spec {st sh layer n} (h : Ready st sh layer n) (l i : Usize) (s : String) (hs : Label s) (hl : l.val < n) (hi : i.val < 256) :
    sign.Step.pads st sh layer l (toStr s) i ⦃ r => Gives r ((pads st sh layer).tape s i.val l.val) 0 ⦄ := by
  have := h.small; have := h.me; have hk := h.keys
  unfold sign.Step.pads
  refine spec_bind (Pₘ := fun t : Std.Array U8 3#usize => bytes t.val = le 1 i.val ++ le 1 (min sh.me.val l.val) ++ le 1 (max sh.me.val l.val)) ?_ fun t ht => ?_
  · split
    · have c : sh.me.val < l.val := by scalar_tac
      rw [min_eq_left c.le, max_eq_right c.le, ← Deal.low_byte i hi, ← Deal.low_byte l (by omega), ← Deal.low_byte sh.me (by omega)]
      simp [lift]
    · have c : l.val ≤ sh.me.val := by scalar_tac
      rw [min_eq_right c, max_eq_left c, ← Deal.low_byte i hi, ← Deal.low_byte l (by omega), ← Deal.low_byte sh.me (by omega)]
      simp [lift]
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (prf_spec a s _ hs) fun r hr => ?_
  rw [joined_three, to_slice_val, to_slice_val, to_slice_val, ht] at hr
  have e : (keyBytes layer.val)[l.val]! = bytes a.val := by simp [keyBytes, ha, show l.val < layer.val.length by omega]
  simpa only [pads, padsOf, Pads.tape, e, List.append_assoc] using hr
theorem stream_spec {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) (l : Usize) (hl : l.val < n) :
    sign.Step.stream st sh layer L l
      ⦃ r => Gives r ((pads st sh layer).tape (stepName sh.group.profile.stages.val st.number.val) st.number.val l.val) 0 ⦄ := by
  have := h.stages; have hn := h.number
  unfold sign.Step.stream rule.PAD_STEP view.Limits.holds stepName
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [bind_tc_ok, if_true]
  by_cases c0 : st.number.val = 0
  · rw [if_pos (by scalar_tac), if_pos c0]; exact pads_spec h l _ _ (by constructor <;> decide +kernel) hl hn
  rw [if_neg (by scalar_tac), if_neg c0]
  by_cases c1 : st.number.val ≤ sh.group.profile.stages.val
  · rw [if_pos (by scalar_tac), if_pos c1]; exact pads_spec h l _ _ (by constructor <;> decide +kernel) hl hn
  rw [if_neg (by scalar_tac), if_neg c1]
  step as ⟨i, hi⟩
  by_cases c2 : st.number.val = sh.group.profile.stages.val + 1
  · rw [if_pos (by scalar_tac), if_pos c2]; exact pads_spec h l _ _ (by constructor <;> decide +kernel) hl hn
  · rw [if_neg (by scalar_tac), if_neg c2]; exact pads_spec h l _ _ (by constructor <;> decide +kernel) hl hn
/-- Clearing returns. For words, F, K and sums the premise is fun _ => ⟨_, rfl⟩. -/
theorem wipe_vec {Z : Type} (inst : zeroize.Zeroize Z) (hf : ∀ x, ∃ y, inst.zeroize x = ok y) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := Mldsa.each_returns inst.zeroize hf v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]
theorem wipe_array {Z : Type} {N : Usize} (inst : zeroize.Zeroize Z) (hf : ∀ x, ∃ y, inst.zeroize x = ok y) (a : Std.Array Z N) :
    Array.Insts.ZeroizeZeroize.zeroize inst a ⦃ _ => True ⦄ := by
  obtain ⟨b, hb⟩ := Mldsa.array_zeroize_returns inst hf a
  rw [hb]; exact (spec_ok _).2 trivial

end Refine.NunatakCores.Proof.Sign
