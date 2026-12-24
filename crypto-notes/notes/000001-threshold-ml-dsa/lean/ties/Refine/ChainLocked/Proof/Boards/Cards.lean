import Refine.ChainLocked.Proof.Boards.Parts
/-! # Cards with their vouches, and the client -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest ascii faults quorum epochOf IsLast)
open Refine.Chain (dig num toHeader toCommittee toProposal Formed)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be numberAt readTerms readCard newMembers vouchBody)
open Refine.RangeKeys (Wide Gives A64 sto sfrom srange vext aext sidx)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps
variable {S : Suite} {O : Oracles} {R : Relay} [X : Ext]

theorem vouched_spec (U : Runs X S O R) (K : chain_core.committee.Committee) (h : Formed K.members.val) (d : A48) (e : U64)
    (c : Usize) (hc : c.val ≤ K.members.val.length) (x : Slice U8) (hx : Small x.val) : record.vouched K d e c x ⦃ r =>
      r.map (fun y => (y.1.val, y.2.val)) = vouched S O (toCommittee K) (dig d) e.val c.val (bytesOf x) ∧
        ∀ y ∈ r, y.1.val ≤ x.val.length ⦄ := by
  have hw := U.wide
  have hx' := hx
  unfold Wide at hw; unfold Small at hx'
  unfold record.vouched vouched
  step as ⟨n, hn⟩
  have ln : K.members.val.length = n.val := by simp [hn, toCommittee]
  rw [← hn]
  step with setting_new_spec as ⟨r, hr⟩
  by_cases ok' : (⟨n.val⟩ : Setting).Ok
  swap
  · rw [if_neg ok'] at hr
    simp only [hr, result_err, branch_none, bind_tc_ok, from_residual_eq]
    refine (spec_ok _).2 ⟨?_, by simp⟩
    cases (readTerms ⟨n.val⟩ (bytesOf x) 64).toOption <;> cases members O ⟨n.val⟩ (toCommittee K) (dig d) <;> simp [ok']
  rw [if_pos ok'] at hr
  obtain ⟨y, rfl, hy⟩ := hr
  simp only [result_ok, branch_some, bind_tc_ok]
  step with terms_decode_spec U.wide hy x 64#usize hx.short as ⟨r, hr⟩
  rcases r with ⟨τ, a⟩ | k
  swap
  · rw [show readTerms _ (bytes x.val) 64 = _ from hr]
    simp [result_err, Except.toOption]
  obtain ⟨h1, h2, h3, h4⟩ := hr
  rw [show readTerms _ (bytes x.val) 64 = _ from h1]
  simp only [result_ok, branch_some, bind_tc_ok] at h2 h3 h4 ⊢
  step with list_len_spec hy c (by simp only; omega) as ⟨l, hl⟩
  have ll : l.val < 2 ^ 30 := by have := ok'.2; simp only [hl, Setting.listLen] at *; omega
  step as ⟨z, hz⟩
  step with members_spec U hy K h d as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | m
  · simp [Except.toOption]
  simp only [branch_some, bind_tc_ok]
  step with tab_of_spec as ⟨t, ht⟩
  rw [tabOf, if_neg (by simp; scalar_tac)] at ht
  rcases t with _ | t
  · cases ht
  have ht : bytes t.val = (bytesOf x).take 64 := Option.some.inj ht
  have sz := h2.sizes ok'
  have k1 := h2.2.1
  have k2 := h2.2.2.2
  generalize (termsOf τ).count = cnt at sz k2
  simp only [termsOf, bytes_length] at k1 k2
  simp only [branch_some, bind_tc_ok]
  step with vouch_body_spec U.wide m t τ (by omega) as ⟨b, hb, lb⟩
  step with note_spec as ⟨v, hv, _⟩
  rw [Refine.Nilas.vec_eq, bind_tc_ok]
  have nv : (termsOf τ).note = note (dig d) e.val ↔ τ.note.val = v.val := by rw [← hv]; simp [termsOf]
  have f1 : (termsOf τ).first = 1 ↔ τ.first = 1#u64 := by simp [termsOf, UScalar.eq_equiv]
  have named : ∃ g : Bool, (if decide (τ.note.val = v.val) = true then if τ.first = 1#u64 then ok (decide (c > y.f)) else ok false
      else ok false) = ok g ∧ (g = true ↔ (termsOf τ).note = note (dig d) e.val ∧ (termsOf τ).first = 1 ∧ Setting.f ⟨n.val⟩ < c.val) := by
    rw [nv, f1, ← hy.f]
    by_cases p : τ.note.val = v.val <;> by_cases q : τ.first = 1#u64 <;> simp [p, q]
  obtain ⟨g, eg, hg⟩ := named
  simp only [eg, bind_tc_ok, Except.toOption, Option.map_some, Option.bind_eq_bind, Option.bind_some, ← hl, ← hz, bytes_length]
  split
  · have hg := hg.1 ‹_›
    split
    · step with Refine.Freshet.part x a z l.val hz (by scalar_tac) as ⟨u, hu, _⟩
      step with Refine.Chain.list_check_spec U.chain K d b.deref c u h (by simp; omega) as ⟨p, hp, _⟩
      rw [deref_val, hb, ht, hu, Refine.RangeKeys.bytes_cut] at hp
      split
      · exact (spec_ok _).2 ⟨by rw [if_pos ⟨ok', hg.1, hg.2.1, hg.2.2, by scalar_tac, hp.1 ‹_›⟩]; rfl, by simpa using h4⟩
      · exact (spec_ok _).2 ⟨by rw [if_neg fun w => ‹¬ p = true› (hp.2 w.2.2.2.2.2)]; rfl, by simp⟩
    · exact (spec_ok _).2 ⟨by rw [if_neg fun w => by have := w.2.2.2.2.1; scalar_tac]; rfl, by simp⟩
  · exact (spec_ok _).2 ⟨by rw [if_neg fun w => ‹¬ g = true› (hg.2 ⟨w.2.1, w.2.2.1, w.2.2.2.1⟩)]; rfl, by simp⟩

omit X in
theorem vouched_ok {K d e c x r} (h : vouched S O K d e c x = some r) : (⟨K.length⟩ : Setting).Ok := by
  unfold vouched at h
  by_contra n
  cases h1 : (readTerms ⟨K.length⟩ x 64).toOption <;> cases h2 : members O ⟨K.length⟩ K d <;> simp [h1, h2, n] at h

theorem keys_new_spec (U : Runs X S O R) (K : chain_core.committee.Committee) (h : Formed K.members.val) (d : A48) (e : U64)
    (x : Slice U8) (hx : Small x.val) : client.Keys.new K d e x ⦃ r =>
      r.map (cardedOf ·.carded) = keys S O (toCommittee K) (dig d) e.val (bytesOf x) ∧
        ∀ k ∈ r, k.domain = d ∧ k.epoch = e ∧ CardedGood ⟨K.members.val.length⟩ k.carded ⦄ := by
  have h1 := h.1
  have h2 := h.2.1
  have := usize_big
  unfold client.Keys.new keys
  step as ⟨n, hn⟩
  have ln : K.members.val.length = n.val := by simp [hn, toCommittee]
  step as ⟨f, hf⟩
  have : f.val < n.val := by rw [hf, faults]; omega
  step as ⟨c, hc⟩
  step with vouched_spec U K h d e c (by omega) x hx as ⟨o, ho, _⟩
  rw [← hn, ← hf, ← hc, ← ho, ln]
  rcases o with _ | ⟨a, z⟩
  · simp
  have ok' := vouched_ok ho.symm
  simp only [branch_some, bind_tc_ok]
  step as ⟨n', hn'⟩
  obtain rfl : n' = n := UScalar.eq_of_val_eq (by omega)
  step with setting_new_spec as ⟨r, hr⟩
  rw [if_pos (hn ▸ ok')] at hr
  obtain ⟨y, rfl, hy⟩ := hr
  simp only [result_ok, branch_some, bind_tc_ok]
  step with card_read_spec U.wide hy x hx.short as ⟨r, hr⟩
  rcases r with ⟨k, a'⟩ | k
  swap
  · rw [show readCard _ (bytes x.val) = _ from hr]
    simp [result_err, Except.toOption]
  obtain ⟨e1, e2, -⟩ := hr
  rw [show readCard _ (bytes x.val) = _ from e1]
  simp only [result_ok, branch_some, bind_tc_ok, uncurry_apply_pair]
  by_cases q : z.val = x.val.length
  · rw [if_pos (by scalar_tac)]; simp [Except.toOption, q]; exact e2
  · rw [if_neg (by scalar_tac)]; simp [Except.toOption, q]

omit X in
theorem CardedGood.four {s k} (h : CardedGood s k) : CardedGood ⟨4⟩ k := by
  refine ⟨⟨h.1.1, h.1.2.1, ?_, h.1.2.2.2⟩, h.2⟩
  have c := h.1.2.2.1
  have : s.span ≤ Setting.span ⟨4⟩ := by
    rw [show Setting.span ⟨4⟩ = 1024 from rfl, Setting.span]; split_ifs <;> omega
  unfold Refine.Freshet.Spec.keyCount at c ⊢
  split at c
  · cases c
  · rw [if_neg (by omega)]; exact c

theorem is_final_spec (U : Runs X S O R) (k : client.Keys) {s} (L : U64) (h : chain_core.header.Header) (view parent : U64)
    (hk : CardedGood s k.carded) (x : Slice U8) : k.is_final L h view parent x ⦃ b => b = true ↔
    IsFinal S L.val (dig k.domain) (num k.epoch) (cardedOf k.carded) (toHeader h) (num view) (num parent) (bytesOf x) ⦄ := by
  unfold client.Keys.is_final IsFinal
  step with Refine.Chain.header_digest_spec U.chain as ⟨a, ha⟩
  simp only [lift, bind_tc_ok, to_vec_eq]
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun w => by have := w.1; scalar_tac⟩
  have l2 : 2 ≤ L.val := by scalar_tac
  step as ⟨b, hb⟩
  split
  · exact (spec_ok _).2 ⟨nofun, fun w => absurd (hb.1 ‹_›) w.2.1⟩
  step as ⟨b1, hb1⟩
  split
  · exact (spec_ok _).2 ⟨nofun, fun w => absurd (hb1.1 ‹_›) w.2.2.1⟩
  rw [array_eq, bind_tc_ok]
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun w => absurd (decide_eq_true (Std.Array.ext _ _ (dig_inj.1 w.2.2.2.1))) ‹_›⟩
  step as ⟨i, hi⟩
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun w => absurd (UScalar.eq_of_val_eq (hi.trans w.2.2.2.2.1)) ‹_›⟩
  step with message_spec U.wide k.domain ⟨k.epoch, view, parent, ⟨a.to_slice⟩⟩ (by simp [Small]) as ⟨m, hm, lm⟩
  refine spec_mono (card_verify_spec U.wide (s := ⟨4⟩) ⟨by simp, by simp⟩ k.carded m.deref x (CardedGood.four hk)
    (by simp [Short] at lm ⊢; omega)) fun r hr => ?_
  rw [hr, deref_val, show bytes m.val = _ from hm, ← ha]
  refine ⟨fun w => ⟨l2, mt hb.2 ‹_›, mt hb1.2 ‹_›, congrArg dig (of_decide_eq_true ‹decide (h.domain = k.domain) = true›), ?_, by simpa [toProposal, dig] using w⟩,
    fun w => by simpa [toProposal, dig] using w.2.2.2.2.2⟩
  exact hi.symm.trans (congrArg (·.val) ‹i = k.epoch›)

end Refine.ChainLocked
