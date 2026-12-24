import Refine.ChainRelay.Proof.Basic
import Refine.ChainRelay.Statement
/-! The two layouts of the crate, and the claim on wire.rs. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps

theorem wire_holds (hw : System.Platform.numBits = 64) : Wire :=
  ⟨fun a b => by simp [covers_eq], fun a b => by simp [below_eq], read_varint_spec, write_varint_spec hw,
    read_subject_spec, write_bits_spec hw, read_bits_spec, is_relay_spec, encode_spec hw, decode_spec⟩
theorem places_spec (bits : Slice Bool) (h : bits.val.length ≤ 2 ^ 16) : layout.places bits ⦃ r =>
    nats r.val = (List.range bits.val.length).filter fun j => bits.val.getD j false ⦄ := by
  have := usize_big
  unfold layout.places layout.places_loop
  step as ⟨n, hn⟩
  have hn : n.val = bits.val.length := by rw [hn, UScalar.cast_val_eq]; simp; omega
  refine span_loop steps32 _ (fun i v => nats v.val = (List.range i).filter fun j => bits.val.getD j false) _ _ _ _
    (by simp [nats]) ?_ ?_
  · intro i it it' v _ hi e hv
    have : v.val.length ≤ i.val := by
      simpa [nats] using (congrArg List.length hv).trans_le ((List.length_filter_le ..).trans (by simp))
    simp only [layout.places_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have hj : j.val = i.val := by simp [hj]
    step as ⟨b, hb⟩
    have hb : bits.val.getD i.val false = b := by simp [hb, hj, List.getD_eq_getElem?_getD, show i.val < bits.val.length by omega]
    cases b
    · exact (spec_ok _).2 (.inl ⟨v, rfl, by rw [List.range_succ, List.filter_append, ← hv]; simp only [List.filter, hb]; simp⟩)
    · simp only [if_true]
      step as ⟨w, hw⟩
      exact .inl ⟨w, rfl, by rw [List.range_succ, List.filter_append, ← hv, hw]; simp only [List.filter, hb]; simp [nats]⟩
  · intro it it' v e hv
    simp only [layout.places_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by simpa [hn] using hv⟩

theorem guard_bind {α : Type} (p : Prop) [Decidable p] (f : Unit → Option α) :
    (guard p : Option Unit).bind f = if p then f () else none := by
  by_cases h : p <;> simp [guard, h]
theorem get_range (l : Slice U8) (a b : Usize) (h : a.val ≤ b.val) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) l ⟨a, b⟩ ⦃ r => r.map (·.val) =
      if b.val ≤ l.val.length then some ((l.val.drop a.val).take (b.val - a.val)) else none ⦄ := by
  by_cases c : b.val ≤ l.val.length <;>
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, h, c, List.slice]
theorem be_drop (k j x : ℕ) : (Spec.be (j + k) x).drop j = Spec.be k x := by
  simp [Spec.be, Nat.add_comm j k, List.range_add, List.drop_append]

theorem signers_spec (hw : System.Platform.numBits = 64) (x : layout.Lists) (n : Usize) (h1 : 1 ≤ n.val)
    (hn : n.val ≤ 2 ^ 16) (w8 : x.width.val ≤ 8) (hb : x.before.val < 2 ^ 32) (l : Slice U8) :
    layout.Lists.signers x n l ⦃ r => r.map (fun y => (nats y.1.val, y.2.val)) = (toLists x).signers n.val l.val ⦄ := by
  have := usize_max hw
  unfold layout.Lists.signers Spec.Lists.signers
  step as ⟨e, he⟩
  refine spec_bind (get_range l x.before e (by omega)) fun o ho => ?_
  simp only [toLists, ← he, Option.bind_eq_bind, guard_bind]
  cases o with
  | none =>
    have : ¬ e.val ≤ l.val.length := fun c => by simp [c] at ho
    simp [this]
  | some s =>
    have hl : e.val ≤ l.val.length := by by_contra c; simp [c] at ho
    have hs : s.val = (l.val.drop x.before.val).take x.width.val := by
      rw [if_pos hl, he, Nat.add_sub_cancel_left] at ho; exact Option.some.inj ho
    simp only [branch_some, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨t, ht, _⟩
    have ht : t.val = Spec.be x.width.val n.val := by
      rw [ht, to_slice_val, be8, usize_cast_u64, ← be_drop x.width.val i.val, show i.val + x.width.val = 8 by omega]
    rw [ne_of_eq _ (slice_eq s t), bind_tc_ok]
    by_cases c : s.val = t.val
    · simp only [c, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
      step as ⟨u, hu, _⟩
      refine spec_bind (read_bits_spec u n) fun o ho => ?_
      simp only [← hs, c, ht, hl, and_self, if_true, ← hu, ← ho]
      cases o with
      | none => simp
      | some bits =>
        have hlen := (Spec.readBits_length ho.symm).1
        simp only [branch_some, bind_tc_ok]
        refine spec_bind (places_spec bits.deref (by simpa [hlen] using hn)) fun v hv => ?_
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        step as ⟨d, hd⟩
        step as ⟨f, hf⟩
        step as ⟨g, hg⟩
        simp only [deref_val, hlen] at hv
        have : v.val.length = (nats v.val).length := by simp [nats]
        simp only [Option.map_some, Option.bind_some, ← hv]
        by_cases q : d.val ≤ v.val.length <;>
          simp [core.bool.Bool.then_some, ← this, ← ha, ← hb, ← hd, q, hg, hf]
    · simp [c, ← hs, ← ht]

theorem lists_sized (x : Spec.Lists) {n : ℕ} (h : 1 ≤ n) : x.Sized n := by
  refine ⟨fun f sh e => ?_, fun s e => ?_⟩
  · simp only [Spec.Lists.layout, Option.bind_eq_bind, guard_bind, Option.mem_def, Option.bind_eq_some_iff] at e
    obtain ⟨⟨l, stop⟩, e, e'⟩ := e
    have := (Spec.signers_bounds h e).2
    have hs : stop = x.before + x.width + (n + 7) / 8 := by
      simp only [Spec.Lists.signers, Option.bind_eq_bind, guard_bind] at e
      split at e
      · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
        split at e <;> simp_all
      · cases e
    split at e'
    · cases e'; exact ⟨this, by omega⟩
    · cases e'
  · simp only [Spec.Lists.layout] at e
    split at e
    · omega
    · cases e

theorem whole_one {most n : ℕ} {f : Spec.Bytes} {sh : Spec.Shape} (e : sh ∈ (Spec.whole most).shape f) :
    sh.signers.length ≤ n + 1 := by
  simp only [Spec.whole, Option.mem_def] at e
  split at e
  · cases e; simp
  · cases e

theorem layouts_hold (hw : System.Platform.numBits = 64) : Layouts := by
  have := usize_max hw
  refine ⟨fun x n h1 hn _ w8 hb ha hp ho => ⟨⟨fun b _ => ?_, fun b _ => ?_, fun b _ => ?_, fun b hl => ?_, fun b _ => ?_⟩,
    Spec.lists_sane _ _ h1 hn hp, lists_sized _ h1,
    (Spec.lists_sane _ _ h1 hn hp).tested fun f sh e => ((lists_sized _ h1).1 f sh e).1.trans (Nat.le_succ _)⟩, fun x n => ⟨⟨fun b _ => ?_, fun b _ => ?_, fun b _ => ?_, fun b _ => ?_, fun b _ => ?_⟩,
    Spec.whole_sane _, (Spec.whole_sane _).tested fun f sh e => whole_one e⟩, by simp [toLists, layout.Lists.ML_DSA_65], by simp [toLists, layout.Lists.ED25519],
    Spec.Layout.tested_fits⟩
  · exact (spec_ok _).2 (congrArg some (if_pos rfl).symm)
  · exact (spec_ok _).2 (congrArg some (if_pos rfl).symm)
  · show layout.Lists.Insts.Chain_relayLayoutLayout.frame x n b ⦃ _ ⦄
    unfold layout.Lists.Insts.Chain_relayLayoutLayout.frame
    refine spec_bind (signers_spec hw x n h1 hn w8 hb b) fun o ho => ?_
    simp only [Spec.Lists.layout, ← ho, Option.bind_eq_bind, guard_bind]
    simp only [toLists]
    obtain _ | ⟨v, e⟩ := o
    · simp
    have hv := (Spec.signers_bounds h1 ho.symm).2
    simp only [nats, List.length_map] at hv
    have : v.val.length * x.part.val ≤ 2 ^ 16 * 2 ^ 32 := Nat.mul_le_mul (by omega) hp.le
    simp only [branch_some, bind_tc_ok, uncurry]
    step as ⟨o1, h1⟩
    obtain _ | t := o1
    · simp [nats] at h1 ⊢; omega
    simp only [branch_some, bind_tc_ok]
    step as ⟨m, hm⟩
    step as ⟨o2, h2⟩
    obtain _ | h := o2
    · simp [nats] at h1 h2 hm ⊢; omega
    simp only [branch_some, bind_tc_ok]
    simp at h1 h2 hm
    step as ⟨s, hs, _⟩
    step as ⟨f, hf⟩
    step as ⟨s1, hs1, _⟩
    have : x.after.val + v.val.length * x.part.val ≤ b.val.length := by omega
    refine spec_bind (extend_spec f s1 (by simp [hf, hs, hs1]; omega)) fun g hg => ?_
    simp [nats, this, hg, hf, hs, hs1, h1, h2, hm]
  · show layout.Lists.Insts.Chain_relayLayoutLayout.shape x n b ⦃ _ ⦄
    unfold layout.Lists.Insts.Chain_relayLayoutLayout.shape
    refine spec_bind (signers_spec hw x n h1 hn w8 hb b) fun o ho => ?_
    simp only [Spec.Lists.layout, ← ho, Option.bind_eq_bind, guard_bind]
    simp only [toLists]
    obtain _ | ⟨v, e⟩ := o
    · simp
    simp only [branch_some, bind_tc_ok, uncurry]
    step as ⟨o1, h1⟩
    obtain _ | t := o1
    · have : ¬ (e.val + x.after.val ≤ b.val.length ∧ b.val.length ≤ e.val + 5 + x.after.val) := by simp at h1; omega
      simp only [branch_none, bind_tc_ok, from_residual_eq]
      exact (spec_ok none).2 (if_neg this).symm
    simp only [branch_some, bind_tc_ok]
    simp at h1
    have hc : layout.COUNT.val = 5 := by simp [layout.COUNT]
    by_cases c : e.val ≤ t.val
    · rw [if_pos (show e ≤ t from c)]
      simp only [bind_assoc]
      step as ⟨i, hi⟩
      by_cases d : t.val ≤ i.val
      · have : e.val + x.after.val ≤ b.val.length ∧ b.val.length ≤ e.val + 5 + x.after.val := by omega
        simp [core.bool.Bool.then_some, toShape, d, this, ← h1.2.1]
      · have : ¬ (e.val + x.after.val ≤ b.val.length ∧ b.val.length ≤ e.val + 5 + x.after.val) := by omega
        refine (spec_ok _).2 (Eq.trans ?_ (if_neg this).symm); simp [d]
    · rw [if_neg (show ¬ e ≤ t from c)]
      have : ¬ (e.val + x.after.val ≤ b.val.length ∧ b.val.length ≤ e.val + 5 + x.after.val) := by omega
      rw [bind_tc_ok]; exact (spec_ok _).2 (if_neg this).symm
  · show layout.Lists.Insts.Chain_relayLayoutLayout.part x b ⦃ _ ⦄
    unfold layout.Lists.Insts.Chain_relayLayoutLayout.part
    have hc : layout.REST.val = 256 := by simp [layout.REST]
    step as ⟨e, he⟩
    step as ⟨i, hi⟩
    simp only [Spec.Lists.layout, toLists]
    split
    · rename_i c
      have c : b.val.length ≤ i.val := by simpa using c
      refine spec_mono (get_range b x.offset e (by omega)) fun r hr => ?_
      rw [hr, he]; simp [show b.val.length ≤ x.offset.val + x.part.val + 256 by omega]
    · rename_i c
      have c : ¬ b.val.length ≤ i.val := by simpa using c
      exact (spec_ok _).2 (if_neg (by omega)).symm
  · exact (spec_ok _).2 (congrArg some (if_pos rfl).symm)
  · exact (spec_ok _).2 (congrArg some (if_pos rfl).symm)
  · show layout.Whole.Insts.Chain_relayLayoutLayout.frame x n b ⦃ _ ⦄
    unfold layout.Whole.Insts.Chain_relayLayoutLayout.frame
    simp only [lift, bind_tc_ok, Spec.whole]
    have e : (UScalar.cast .Usize core.num.U32.MAX).val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
    split
    · rename_i c
      have c : _ < b.val.length := e ▸ (show _ < b.len.val from c).trans_eq (by simp)
      simp; omega
    · rename_i c
      have c : ¬ 2 ^ 32 - 1 < b.val.length := fun h => c (show _ < b.len.val by rw [e]; simpa using h)
      step as ⟨v, hv⟩
      rw [if_pos (by omega)]
      simp only [Option.map_some, hv, to_slice_val, be4, UScalar.cast_val_eq]
      simp; rw [Nat.mod_eq_of_lt (by omega)]
  · show layout.Whole.Insts.Chain_relayLayoutLayout.shape x n b ⦃ _ ⦄
    unfold layout.Whole.Insts.Chain_relayLayoutLayout.shape
    simp only [Spec.whole]
    by_cases c : b.val.length = 4
    · rw [if_neg (by simp [c])]
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨r, hr⟩
      step as ⟨s, hs⟩
      have : b.val = [p, q, r, s] := by
        apply List.ext_getElem (by simp [c])
        intro i h _
        have : i < 4 := by omega
        interval_cases i <;> simp [*]
      simp only [lift, bind_tc_ok, to_vec_eq' core.clone.CloneU32]
      have e : (UScalar.cast .Usize (core.num.U32.from_be_bytes (Array.make 4#usize [p, q, r, s]))).val =
          Spec.number b.val := by rw [this, ← show _ = Spec.number [p, q, r, s] from from_be4 (Array.make 4#usize [p, q, r, s])]; simp
      generalize UScalar.cast .Usize _ = y at e
      by_cases d : y.val ≤ x.max.val <;>
        simp [core.bool.Bool.then_some, c, ← e, d, toShape, nats, layout.NOBODY, core.num.U32.MAX, U32.rMax, Array.make]
    · rw [if_pos (by simpa using c)]; simp [c]
  · exact (spec_ok _).2 rfl
end Refine.ChainRelay
