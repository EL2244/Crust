import Refine.ChainBoard.Proof.Service

/-! # A set-up of the service under three calls -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Refine.Seed varve

namespace Founds
variable [varve.Ext]

theorem capsules (h : ∀ k, ext.kem_key_valid k ⦃ y => y = true → k.length = 1568 ⦄) (ls : Slice setup.Listing)
    (hn : ls.length ≤ 128) :
    setup.encapsulation_keys ls ⦃ r => r.isSome → ∀ l ∈ ls.val, l.encapsulation.val.length = 1568 ⦄ := by
  have big := usize_big
  unfold setup.encapsulation_keys setup.encapsulation_keys_loop
  refine span_loop stepsSize _ (fun k (out : alloc.vec.Vec (alloc.vec.Vec U8)) =>
    (∀ l ∈ ls.val.take k, l.encapsulation.val.length = 1568) ∧ out.val.length = k) _ _ _ _ ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' out - hi e ⟨a, b⟩
    have hi' : i.val < ls.val.length := by simpa using hi
    unfold setup.encapsulation_keys_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨l, hl⟩
    refine spec_bind (h _) fun y hy => ?_
    split
    · step as ⟨l', hl'⟩
      simp only [vec_clone, bind_tc_ok]
      step as ⟨o, ho⟩
      refine .inl ⟨_, rfl, ?_, by simp [ho, b]⟩
      rw [List.take_succ_eq_append_getElem hi', List.forall_mem_append, List.forall_mem_singleton, ← hl]
      exact ⟨a, by simpa using hy ‹_›⟩
    · exact ret (.inr ⟨_, rfl, nofun⟩)
  · rintro it it' out e ⟨a, -⟩
    unfold setup.encapsulation_keys_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at a
    exact ret ⟨_, rfl, fun _ => a⟩

def Expands (l : setup.Listing) (k : mldsa.verify.PublicKey) : Prop :=
  ∃ pk : Slice U8, pk.val = l.verifying.val ∧ ext.lasting_key pk = ok (some k)

theorem ring (h : ∀ b, ext.lasting_key b ⦃ r => ∀ k ∈ r, b.length = 1952 ∧ Log.PublicOk k ⦄) (ls : Slice setup.Listing)
    (hn : ls.length ≤ 128) : setup.signature_keys ls ⦃ r => ∀ v ∈ r, (∀ l ∈ ls.val, l.verifying.val.length = 1952) ∧
      nats v.parties.val = List.range' 1 ls.val.length ∧ Log.KeysOk v ∧ List.Forall₂ Expands ls.val v.keys.val ⦄ := by
  have big := usize_big
  unfold setup.signature_keys setup.signature_keys_loop
  apply spec_bind Log.Proof.new_spec
  rintro k0 ⟨p0, q0⟩
  refine span_loop stepsSize _ (fun k (out : setup.Keyring) => (∀ l ∈ ls.val.take k, l.verifying.val.length = 1952) ∧
    nats out.parties.val = List.range' 1 k ∧ out.keys.val.length = k ∧ (∀ x ∈ out.keys.val, Log.PublicOk x) ∧
      List.Forall₂ Expands (ls.val.take k) out.keys.val) _ _ _ _
    ⟨by simp, by simp [p0, nats], by simp [q0], by simp [q0], by simp [q0]⟩ ?_ ?_
  · rintro i it it' out - hi e ⟨a, b, lb, d, x⟩
    have hi' : i.val < ls.val.length := by simpa using hi
    have c : (UScalar.cast .U16 i).val = i.val := by simp; scalar_tac
    have la : out.parties.val.length = i.val := by simpa using congrArg List.length b
    unfold setup.signature_keys_loop.body
    simp only [e, lift, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨l, hl⟩
    obtain ⟨o, eo, ho⟩ := spec_imp_exists (h (alloc.vec.Vec.deref l.verifying))
    rw [eo, bind_tc_ok]
    rcases o with _ | y
    · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
      exact .inr ⟨_, rfl, nofun⟩
    · simp only [branch_some, bind_tc_ok]
      apply spec_bind (Setup.Proof.add_spec out j y (by scalar_tac) (by scalar_tac))
      rintro r ⟨r1, r2⟩
      refine ret (.inl ⟨_, rfl, ?_, ?_, by simp [r2, lb], ?_, ?_⟩)
      · rw [List.take_succ_eq_append_getElem hi', List.forall_mem_append, List.forall_mem_singleton, ← hl]
        exact ⟨a, by simpa using (ho y rfl).1⟩
      · rw [r1, nats_append, b, List.range'_concat]; simp [nats, hj, c]; omega
      · rw [r2, List.forall_mem_append, List.forall_mem_singleton]
        exact ⟨d, (ho y rfl).2⟩
      · rw [r2, List.take_succ_eq_append_getElem hi', ← hl]
        exact List.rel_append x (.cons ⟨_, deref_val _, eo⟩ .nil)
  · rintro it it' out e ⟨a, b, lb, d, x⟩
    unfold setup.signature_keys_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at a x
    refine ret ⟨_, rfl, ?_⟩
    rintro _ ⟨⟩
    have la := congrArg List.length b
    exact ⟨a, by simpa using b, ⟨by simpa [lb] using la, d⟩, x⟩

theorem made (h1 : ∀ x y, hash.sid x y ⦃ _ => True ⦄)
    (h2 : ∀ k, ext.kem_key_valid k ⦃ y => y = true → k.length = 1568 ⦄)
    (h3 : ∀ b, ext.lasting_key b ⦃ r => ∀ k ∈ r, b.length = 1952 ∧ Log.PublicOk k ⦄) (caller pl) (ls : Slice setup.Listing) :
    setup.Setup.new caller pl ls ⦃ r => ∀ st ∈ r, SetUp st ∧ Ring st ∧
      List.Forall₂ Expands ls.val st.keys.keys.val ⦄ := by
  have m : setup.MAX_PARTIES.val = 128 := by unfold setup.MAX_PARTIES; rfl
  unfold setup.Setup.new
  dsimp only
  split
  · exact ret nofun
  split
  · exact ret nofun
  have n4 : 4 ≤ ls.val.length := by scalar_tac
  have n128 : ls.val.length ≤ 128 := by scalar_tac
  refine spec_bind (Refine.Seed.Proof.plans.2.1 pl) fun b hb => ?_
  split
  swap
  · exact ret nofun
  apply spec_bind (capsules h2 ls n128)
  rintro (_ | enc) e1
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact nofun
  simp only [branch_some, bind_tc_ok]
  apply spec_bind (ring h3 ls n128)
  rintro (_ | keys) s1
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact nofun
  obtain ⟨s1, s2, s3, s4⟩ := s1 _ rfl
  simp only [branch_some, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨f, hf⟩
  refine spec_bind (Setup.Proof.described_spec pl ls n128 fun l hl => ⟨s1 l hl, e1 rfl l hl⟩) fun v _ => ?_
  refine spec_bind (h1 _ _) fun a _ => ?_
  step as ⟨t, ht⟩
  rintro _ ⟨⟩
  refine ⟨⟨⟨?_, ?_, ?_, ?_, hb.1 ‹_›⟩, s3⟩, by simpa [Ring] using s2, s4⟩ <;> dsimp only <;> scalar_tac

end Founds

theorem founds [chain_prepared.Ext] : Founds := by
  intro h1 h2 h3 pl domain epoch ls
  unfold chain_prepared.service.setup
  dsimp only
  step as ⟨s, back, hs1, hs2, hs3⟩
  step as ⟨s1, g1⟩
  step as ⟨s2, g2⟩
  step as ⟨s3, back1, g3, g4, g5⟩
  simp only [lift, bind_tc_ok]
  step as ⟨s5, g6⟩
  refine spec_bind (Service.split_spec ls) ?_
  rintro (_ | v) ⟨-, hv⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact nofun
  simp only [branch_some, bind_tc_ok]
  refine spec_mono (Founds.made h1 h2 h3 _ pl _) fun r h st hs => ⟨(h st hs).1, (h st hs).2.1, ?_⟩
  have x := (h st hs).2.2
  have e := hv v rfl
  rw [deref_val] at x
  have len : v.val.length = ls.val.length := by simpa using congrArg List.length e
  refine List.forall₂_iff_get.2 ⟨len ▸ x.length_eq, fun i g1 g2 => ?_⟩
  obtain ⟨pk, a, b⟩ := (List.forall₂_iff_get.1 x).2 i (by omega) g2
  refine ⟨pk, ?_, b⟩
  have := congrArg (fun l => (l[i]?).map Prod.fst) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem g1, List.getElem?_eq_getElem (len ▸ g1 : i < v.val.length),
    Option.map_some, Option.some.injEq, Setup.listed, Session.octets, nats, ← List.map_take] at this
  rw [a]
  exact List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) this

end Refine.ChainBoard.Proof
