import Refine.Aggregate.Proof.Load.Accumulator
import Refine.Aggregate.Proof.Load.Form
import Refine.Aggregate.Proof.Load.Key
import Refine.Aggregate.Proof.Load.Sys
import Rust.AggregateVerify.Funs.Tests
open Aggregate.Iop.Fields aggregate_verify aggregate_verify.pins.fields aggregate_verify.pins.pin aggregate_verify.systems.pinned aggregate_verify.table aggregate_verify.table.decode

namespace Refine.Aggregate.Load.Sys
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.KeyLists Aggregate.Iop.Fidelity aggregate_verify Refine.Aggregate.Load Refine.Aggregate.Packed
open Aggregate.Iop.Fields (K E2 E4)

structure Calls [X : aggregate_verify.Ext] : Prop where
  words : ∀ b, base.words b ⦃ r => OkThen r fun v => wds v.val = Aggregate.Reader.wordsOf (bytes b.val) ⦄
  dec : ∀ b, decode 4#usize b ⦃ r => OkThen r fun t => Chk.printed t = dec (u8s b.val) ∧ Good t ⦄
  clone : ∀ t : terms.Terms 4#usize, terms.Terms.Insts.CoreCloneClone.clone t ⦃ r => r = t ⦄
  key : ∀ (p : pins.pin.Pin) (pre : Slice U64),
    base.words (X.files p.files).2.2 ⦃ r => ∀ v, r = .Ok v → pre.length + v.val.length ≤ Usize.max ⦄ →
    key_holds 4#usize p pre ⦃ _ => True ⦄
  list : ∀ (t : terms.Terms 4#usize) (p : pins.pin.Pin), (absTerms t).Formed →
    p.nv.val ≤ 2 ^ 16 → list_test t p ⦃ _ => True ⦄
  each : ∀ (S : Sys K E2 E4) (cols : ℕ) (p : pins.SystemPin) (sys : systems.system.System 4#usize),
    8 ≤ p.pin.ln.val → S.p₀ = p0L → S.p₁ = p1L → Formed sys.terms S.MU S.M S.lty →
    (∀ k ∈ sys.params.val, k.lay.mu.val ≤ 30 ∧ k.lay.sl.val ≤ 30 ∧ k.lay.cut.val ≤ 2 ^ k.lay.mu.val) →
    (∀ o ∈ sys.own, OwnOk S o.val) → (∀ a ∈ sys.accumulator, AccumulatorOk S cols a.val) → forms.two_layer.test p sys ⦃ _ => True ⦄

theorem label_of_spec (p : pins.pin.Pin) : label_of p ⦃ _ => True ⦄ := by
  unfold label_of
  simp only [pins.fields.Pin.system, pins.fields.Pin.version, pins.fields.Pin.lc, pins.fields.Pin.ln,
    bind_tc_ok]
  cases p.system <;> simp only [bind_tc_ok, lift, uncurry_apply_pair] <;> step*

theorem agrees_spec (p : pins.pin.Pin) (label : U64) (kp : terms.Prefix (Usize × Usize)) (t : terms.Terms 4#usize)
    (hk : kp.kinds.val.length = 1) : agrees p label kp t ⦃ b => b = true →
      kp.mu_max.val = t.mu_max.val ∧ kp.m_max.val = t.m_max.val ∧ kp.lty.val = t.lty.val ∧
      p.nv.val = t.mu_max.val + t.m_max.val + 2 + t.lty.val ⦄ := by
  unfold agrees
  have hw : shake.hw 4#usize = ok 7#usize := by simp [shake.hw]
  simp only [pins.fields.Pin.label, pins.fields.Pin.nv, bind_tc_ok, lift, hw]
  split
  swap
  · simp
  split
  swap
  · simp
  split
  swap
  · simp
  split
  swap
  · simp
  split
  swap
  · simp
  rename_i a b c
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  split
  swap
  · simp
  rename_i d
  have := cast64 (alloc.vec.Vec.len kp.kinds)
  step as ⟨u, hu⟩
  refine spec_bind (class_from_spec _ _) fun _ _ => spec_ok _ |>.2 fun _ => ⟨by simp [a], by simp [b], by simp [c], ?_⟩
  have := congrArg UScalar.val d
  simp at this hx hy hz
  omega

theorem listed_spec [X : aggregate_verify.Ext] (Q : terms.Terms 4#usize → Prop) (p : pins.pin.Pin) (pre : Slice U64) (label : U64)
    (list : Option (terms.Terms 4#usize)) (h6 : pre.val[6]!.val = 1)
    (hkey : key_holds 4#usize p pre ⦃ _ => True ⦄) (hl : ∀ t ∈ list, Q t)
    (hd : decode 4#usize (X.files p.files).2.1 ⦃ r => OkThen r Q ⦄) :
    listed p pre label list ⦃ r => ∀ x ∈ r, Key.PrefixIs x.1 pre.val ∧ Q x.2.2 ∧
      (x.1.mu_max.val = x.2.2.mu_max.val ∧ x.1.m_max.val = x.2.2.m_max.val ∧ x.1.lty.val = x.2.2.lty.val ∧
        p.nv.val = x.2.2.mu_max.val + x.2.2.m_max.val + 2 + x.2.2.lty.val) ∧
      ∀ c ∈ x.1.codes.val.head?, c.1.val = 2 → ∃ z, x.2.1.val.head? = some (some z) ∧ z.val = 0 ⦄ := by
  unfold listed
  simp only [pins.fields.Pin.label, bind_tc_ok, lift]
  refine spec_bind hkey fun b _ => ?_
  split
  swap
  · simp
  refine spec_bind (Key.place_prefix_spec pre _ h6) ?_
  rintro (kp | er) hp
  swap
  · simp
  have hp := hp kp rfl
  simp only [opt_ok, branch_some, bind_tc_ok]
  split
  · simp
  refine spec_bind (kinds_named_spec _) fun ks hks => ?_
  have : list_or_decoded p list ⦃ o => ∀ t ∈ o, Q t ⦄ := by
    unfold list_or_decoded
    rcases list with _ | t
    · simp only [Pin.terms, bind_tc_ok]
      refine spec_bind hd ?_
      rintro (t | er) h
      · simpa using h
      · simp
    · exact spec_ok _ |>.2 hl
  refine spec_bind this ?_
  rintro (_ | t) ht
  · simp
  simp only [branch_some, bind_tc_ok]
  obtain ⟨a, e, k1, -⟩ := hp.kinds
  refine spec_bind (agrees_spec p label kp t (by simp [k1])) fun b hb => ?_
  split
  swap
  · simp
  refine spec_ok _ |>.2 ?_
  rintro _ ⟨⟩
  exact ⟨hp, ht t rfl, hb ‹_›, deref_val kp.codes ▸ hks⟩

end Refine.Aggregate.Load.Sys
