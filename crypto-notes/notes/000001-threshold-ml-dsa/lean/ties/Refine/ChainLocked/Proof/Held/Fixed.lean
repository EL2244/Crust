import Refine.ChainLocked.Proof.Held.Gather
noncomputable section
namespace Refine.ChainLocked.Holder
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest quorum)
open Refine.Chain (dig toProposal SignedBy encodeList)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be)
open Refine.RangeKeys (Wide)
open Refine.Maps

variable [Lock] {O : Oracles} {S : Suite} {C : Scope} [X : Ext] {y : freshet.setting.Setting}
theorem fixed_spec (U : Under X.toFreshet O y C.s) {κ} {i : ext.Keys κ} {k sign} (hk : KeysAre i k S C.K C.d sign) (g)
    (hg : GatherGood O C.s g) (head : Slice U8) (who : Slice Usize) (h : ∀ i ∈ nats who.val, 1 ≤ i ∧ i ≤ C.s.n) :
    held.Gather.fixed i g k y head who ⦃ r => r.map openedOf = (gatherOf g).fixed S O C (bytesOf head) (nats who.val) ∧
      ∀ o ∈ r, OpenedGood C.s.n o ⦄ := by
  have hn := U.setting.ok.2
  have hf := U.setting.ok.sizes.2.1
  have := usize_big
  have hm := hg.message
  have N := notarizations O C.s _ U
  unfold held.Gather.fixed
  refine spec_bind (N.1 g.message.deref head (by simp only [Short, deref_val]; omega)).1 fun r c => ?_
  simp only [deref_val] at c
  rcases r with c' | e
  · obtain ⟨c, red, cn⟩ := c
    have shape : (claimOf c').message = bytes g.message.val ∧ (claimOf c').tab.length ≤ 64 := by
      unfold Refine.Freshet.Spec.readClaim at c
      split_ifs at c
      rcases e : Refine.Freshet.Spec.readElems (bytes head.val) 64 (C.s.f + 1) with _ | p <;> rw [e] at c <;> cases e' : claimOf c' <;>
        rw [e'] at c <;> cases c
      exact ⟨rfl, by simp⟩
    have lm : c'.message.val.length = g.message.val.length := by simpa [claimOf] using congrArg List.length shape.1
    let P (a : ℕ) : Prop := ∃ σ ∈ (sigs g.signed.val)[a - 1]!, SignedBy S C.K C.d ((claimOf c').body O a) (a - 1) σ
    have one (a : Usize) (ha : 1 ≤ a.val ∧ a.val ≤ C.s.n) : held.Gather.signs i g k c' a ⦃ b => b = true ↔ P a.val ⦄ := by
      unfold held.Gather.signs
      step as ⟨p, hp⟩
      have lp : p.val < g.signed.val.length := by rw [hg.signed.1]; omega
      have e : (sigs g.signed.val)[a.val - 1]! = g.signed.val[p.val].map bytesOf := by simp [sigs, ← hp, lp]
      rw [at_vec' (List.getElem?_eq_getElem lp), bind_tc_ok]
      rcases e' : g.signed.val[p.val] with _ | σ
      · simp only [P, e, e', spec_ok]; simp
      · simp only
        step as ⟨q, hq⟩
        refine spec_bind ((N.2.1 c').2 a ha.2 red (by unfold Short; omega)) fun v hv => ?_
        simp only [chain_scheme.keys.Signature.Insts.CoreConvertAsRefSliceU8.as_ref,
          bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
        have lv : v.val.length ≤ 97 + g.message.val.length := by
          rw [← bytes_length, hv]
          have := shape.2
          simp [Refine.Freshet.Spec.Claim.body, Refine.Freshet.Spec.statement, Refine.Freshet.Spec.check,
            Refine.Freshet.Spec.bytesG, Refine.Nilas.first, shape.1]
          omega
        refine spec_mono (hk.verify q v.deref σ (by omega) (by simp only [Short, deref_val]; omega)) fun b hb => ?_
        simp only [hb, P, e, e', bytesOf, deref_val, hv, hq]; simp
    simp only [core.result.Result.ok, bind_tc_ok, branch_some]
    have loop : held.Gather.fixed_loop i g.message g.rows g.signed g.shares g.kinds k y who c' true 0#usize ⦃ b =>
        b = true ↔ ∀ a ∈ (nats who.val).take (C.s.f + 1), P a ⦄ := by
      unfold held.Gather.fixed_loop
      refine loop.spec_decr_nat (fun x => who.val.length - x.2.val) (fun x => x.2.val ≤ who.val.length ∧ x.2.val ≤ C.s.f + 1 ∧
        (x.1 = true ↔ ∀ a ∈ (nats who.val).take x.2.val, P a)) _ _ _ ?_ (by simp)
      rintro ⟨good, j⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      simp only [held.Gather.fixed_loop.body]
      split
      · split
        · have hl : j.val < who.val.length := by scalar_tac
          have f := U.setting.f
          step as ⟨m, hm⟩
          split
          · rw [at_slice (List.getElem?_eq_getElem hl), bind_tc_ok]
            refine spec_bind (one _ (h _ (List.mem_map_of_mem (List.getElem_mem hl)))) fun b hb => ?_
            step as ⟨j', hj'⟩
            refine ⟨by omega, by scalar_tac, ?_, by omega⟩
            rw [hj', List.take_add_one, show (nats who.val)[j.val]? = some who.val[j.val].val by simp [nats, hl], hb]
            simp only [Option.toList_some, List.mem_append, List.mem_singleton]
            exact ⟨fun p a ha => ha.elim (h3.1 ‹_› a) (· ▸ p), fun p => p _ (.inr rfl)⟩
          · refine (spec_ok _).2 ?_
            rw [show C.s.f + 1 = j.val by scalar_tac]; simpa using h3.1 ‹_›
        · refine (spec_ok _).2 ⟨fun _ a ha => h3.1 ‹_› a ?_, fun _ => rfl⟩
          rw [List.take_of_length_le (by simp; scalar_tac)]; exact List.mem_of_mem_take ha
      · refine (spec_ok _).2 ⟨fun e => (by cases e), fun p => absurd (h3.2 fun a ha => p a ?_) ‹_›⟩
        exact (List.take_subset_take_left _ h2) ha
    refine spec_bind loop fun b hb => ?_
    have e : (gatherOf g).fixed S O C (bytesOf head) (nats who.val) = if b then some (claimOf c').accept else none := by
      have c : Refine.Freshet.Spec.readClaim O C.s (gatherOf g).message (bytesOf head) = .ok (claimOf c') := c
      simp only [Gather.fixed, c, Except.toOption, Option.filter_some, decide_eq_true_eq]
      split_ifs with p q q
      · rfl
      · exact absurd (hb.2 p) q
      · exact absurd (hb.1 q) p
      · rfl
    rw [e]
    split
    · refine spec_bind (N.2.1 c').1 fun o ⟨o1, o2⟩ => (spec_ok _).2 ⟨by simp [o1], ?_⟩
      rintro _ ⟨⟩
      have : o.message.val.length = c'.message.val.length := by
        simpa [openedOf, claimOf, Refine.Freshet.Spec.Claim.accept] using congrArg (·.message.length) o1
      exact ⟨o2 ▸ cn, by unfold Short; omega⟩
    · simp
  · simp only [Refine.RangeKeys.Gives] at c
    simp [core.result.Result.ok, Gather.fixed, gatherOf, c, Except.toOption]

end Refine.ChainLocked.Holder
