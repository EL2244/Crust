import Refine.NilasRoot.Proof.Encoding
import Refine.Nilas.Proof.Commit
/-! # The plain format and the free contexts -/
namespace Refine.NilasRoot
open Aeneas Aeneas.Std Result Common Rust nilas nilas_root Refine.Nilas Classical
open _root_.NilasRoot (Fields certContext formatted)

@[step] theorem string_spec (k : certificate.Certified) (h : k.terms.note.val.length + 81 + k.pk.val.length ≤ Usize.max) :
    plain.string k ⦃ s => bytes s.val = bytes k.list.val ++ bytes k.pk.val ++ (terms k.terms).bytes ⦄ := by
  have l0 : k.list.val.length = 64 := k.list.property
  unfold plain.string
  step as ⟨s, hs⟩
  step as ⟨o, ho⟩
  have lo : o.val.length = 64 := by simp [ho, hs]
  step as ⟨o1, h1⟩
  · rw [deref_val]; omega
  step as ⟨v, hv, lv⟩
  step as ⟨r, hr⟩
  · simp only [h1, deref_val, List.length_append]; omega
  rw [hr, h1, ho, hs, deref_val, deref_val, bytes_append, bytes_append, hv, to_slice_val]

@[step] theorem credential_spec (s σ : Slice U8) (h : s.val.length + σ.val.length ≤ Usize.max) :
    plain.credential s σ ⦃ c => bytes c.val = bytes s.val ++ bytes σ.val ⦄ := by
  unfold plain.credential
  step as ⟨o, ho⟩
  step as ⟨r, hr⟩
  rw [hr, ho, bytes_append]

theorem reserved_eq : bytes plain.RESERVED.val = label "nilas-root/" := by unfold plain.RESERVED; decide
theorem reserved_spec (ctx : Slice U8) : plain.reserved ctx ⦃ b => b = true ↔ label "nilas-root/" <+: bytes ctx.val ⦄ := by
  have hR : (label "nilas-root/").length = 11 := by decide
  unfold plain.reserved
  dsimp only
  split
  · have c : 11 ≤ ctx.val.length := by scalar_tac
    step as ⟨s, hs, ls⟩
    have e1 : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
        plain.RESERVED () = ok plain.RESERVED.to_slice := rfl
    rw [e1, bind_tc_ok, slice_eq]
    refine (WP.spec_ok _).2 ?_
    rw [decide_eq_true_iff, List.prefix_iff_eq_take, hR, ← reserved_eq, ← bytes_take, hs, to_slice_val]
    have sl : List.slice 0 11 ctx.val = ctx.val.take 11 := by simp [List.slice]
    rw [sl, bytes_inj]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · have c : ¬ 11 ≤ ctx.val.length := by scalar_tac
    refine (WP.spec_ok _).2 ⟨nofun, fun h => absurd ?_ c⟩
    have := h.length_le
    rw [hR, bytes_length] at this
    exact this
theorem context_reserved : label "nilas-root/" <+: certContext := by rw [← context_eq]; unfold plain.CONTEXT; decide

/-- The plain test under any context. -/
theorem check_under_spec {X : nilas_root.Ext} {O : Oracles} (hr : Runs X.toExt O) (ctx : Slice U8) (s : mldsa.params.Set)
    (root x : Slice U8) (hl : x.val.length + 256 ≤ Usize.max) :
    @plain.check_under X ctx s root x ⦃ r => let c := bytes x.val
      if ¬ label "nilas-root/" <+: bytes ctx.val then r = .Err .Malformed else match termsOf (c.drop 2016) with
      | none => r = .Err .Malformed
      | some (τ, n) => if (c.drop 64).take 1952 = bytes root.val then r = .Err .Malformed
        else if ctx.val.length ≤ 255 ∧ O.verify (setNo s) (bytes root.val)
          (formatted (bytes ctx.val) (c.take (2016 + n))) (c.drop (2016 + n))
        then ∃ k, r = .Ok k ∧ k.signers.val = [] ∧ bytes k.list.val = c.take 64 ∧ bytes k.pk.val = (c.drop 64).take 1952 ∧
          terms k.terms = τ ∧ (τ.notBefore ≤ τ.notAfter → ∃ f : Fields, f.bytes = c.take (2016 + n) ∧
            List.ofFn f.h = bytes k.list.val ∧ keyBytes f = bytes k.pk.val ∧ f.terms = τ)
        else r = .Err .Vouch ⦄ := by
  have hp : suite.PK_LEN.val = 1952 := by unfold suite.PK_LEN; rfl
  have := usize_big
  unfold plain.check_under
  apply WP.spec_bind (reserved_spec ctx)
  intro b₀ h₀
  split
  swap
  · next c => exact (WP.spec_ok _).2 (by dsimp only; rw [if_pos fun d => c (h₀.2 d)])
  simp only [if_neg (not_not.2 (h₀.1 ‹_›))]
  clear h₀
  step as ⟨i, hi⟩
  have h0 : i.val = 2016 := by omega
  step with decode_fields_spec as ⟨r, h⟩
  simp only [termsOf_drop, bytes_length]
  rw [h0] at h
  split at h
  · subst h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    refine (WP.spec_ok _).2 ?_
    rw [if_pos ‹_›]; rfl
  obtain ⟨τ, e, rfl, he, hτ, h2, hn⟩ := h
  have h3 : e.val ≤ x.val.length := by omega
  have hb := termsAt_bytes (bytes x.val) 2016 (by rw [bytes_length]; omega)
  rw [if_neg ‹_›, ← he, ← hτ] at *
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, show 2016 + (e.val - 2016) = e.val by omega]
  step as ⟨j, hj⟩
  step as ⟨p, hp', lp⟩
  step as ⟨pk, hpk⟩
  have ek : bytes pk.val = ((bytes x.val).drop 64).take 1952 := by rw [hpk, hp', bytes_slice, hj, hp]
  rw [slice_eq, bind_tc_ok, deref_val]
  by_cases own : pk.val = root.val
  · rw [if_pos (decide_eq_true own)]
    exact (WP.spec_ok _).2 (by rw [if_pos (by rw [← ek, own])])
  have other : ¬ ((bytes x.val).drop 64).take 1952 = bytes root.val := by rw [← ek, bytes_inj]; exact own
  rw [if_neg (by simpa using own)]
  simp only [if_neg other]
  step as ⟨m, hm⟩
  step as ⟨σ, hσ⟩
  step with ext_verify_spec hr as ⟨b, hv⟩
  rw [hm, hσ, bytes_slice, bytes_drop, List.drop_zero, Nat.sub_zero] at hv
  rw [show @formatted = @Nilas.formatted from rfl]
  by_cases c : ctx.val.length ≤ 255 ∧ O.verify (setNo s) (bytes root.val)
      (Nilas.formatted (bytes ctx.val) ((bytes x.val).take e.val)) ((bytes x.val).drop e.val) = true
  swap
  · have : b = false := by
      rw [hv]; cases h : decide (ctx.val.length ≤ 255) <;> simp_all
    subst this
    simp only [Bool.false_eq_true, if_false, WP.spec_ok, if_neg c]
  have : b = true := by rw [hv, decide_eq_true c.1, c.2]; rfl
  subst this
  simp only [if_pos c, if_true]
  step as ⟨d, hd⟩
  have ed : bytes d.val = (bytes x.val).take 64 := by
    rw [← ofFn_fixed 64 _ d.property, hd, List.drop_zero, ← fix_of_take, ofFn_fix _ _ (by simp; omega)]
  have lk : (bytes pk.val).length = 1952 := by rw [ek]; simp; omega
  refine ⟨_, rfl, by simp, ed, ek, rfl, fun o => ⟨⟨Rust.fixed 64 d.val, fix 32 (bytes pk.val),
    fun i => .ofNat 1024 (field 10 ((bytes pk.val).drop 32) i), terms τ, o, τ.not_after.hBounds,
    by simpa [terms] using hn⟩, ?_, ofFn_fixed 64 _ d.property, encode_read _ lk 0, rfl⟩⟩
  obtain ⟨f, hf⟩ : ∃ f, e.val = 64 + (1952 + f) := ⟨e.val - 2016, by omega⟩
  simp only [Fields.bytes]
  rw [encode_read _ lk, ofFn_fixed 64 _ d.property, ed, ek, hb, hf, show 64 + (1952 + f) - 2016 = f by omega,
    List.take_add, List.take_add]
  simp

theorem plainFormat (O : Oracles) : Plain O := by
  refine ⟨string_spec, credential_spec, fun X s root x hr hl => ?_⟩
  unfold plain.check
  simp only [lift, bind_tc_ok]
  refine WP.spec_mono (check_under_spec hr _ s root x hl) fun r h => ?_
  have ec : bytes (Array.to_slice plain.CONTEXT).val = certContext := by rw [to_slice_val]; exact context_eq
  have lc : (Array.to_slice plain.CONTEXT).val.length ≤ 255 := by simp
  dsimp only at h ⊢
  rw [ec, if_neg (not_not.2 context_reserved)] at h
  rcases e : termsOf (List.drop 2016 (bytes x.val)) with _ | ⟨τ, n⟩ <;> rw [e] at h
  · exact h
  · simpa only [lc, true_and] using h

@[step] theorem free_spec (ctx : Slice U8) :
    free ctx ⦃ b => b = true ↔ ctx.val.length ≤ 255 ∧ bytes ctx.val ≠ [] ∧ ¬ label "nilas-root/" <+: bytes ctx.val ⦄ := by
  have e0 : bytes ctx.val = [] ↔ ctx.length = 0 := by rw [← List.length_eq_zero_iff, bytes_length]
  unfold free
  step as ⟨b, hb⟩
  split
  · exact (WP.spec_ok _).2 ⟨nofun, fun h => absurd (e0.2 (hb ▸ ‹b = true›)) h.2.1⟩
  have n0 : bytes ctx.val ≠ [] := fun h => ‹¬ b = true› (hb ▸ e0.1 h)
  clear e0 hb
  split
  swap
  · exact (WP.spec_ok _).2 ⟨nofun, fun h => by have := h.1; scalar_tac⟩
  have l : ctx.val.length ≤ 255 := by scalar_tac
  apply WP.spec_bind (reserved_spec ctx)
  intro reserved hres
  refine (WP.spec_ok _).2 ?_
  cases reserved <;> simp_all

end Refine.NilasRoot
