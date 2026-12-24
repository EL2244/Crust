import Sylvanite.Proof.Impl.Pw.Hashing
import Sylvanite.Gen.Pw.Envelope
/-! stretch.rs and envelope.rs of code/pw. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw

@[step] theorem stretch_bytes_spec (c : stretch.Stretch) :
    stretch.Stretch.bytes c ⦃ v => bV v = (stretchV c).bytes ∧ v.length = 12 ⦄ := by
  unfold stretch.Stretch.bytes
  have : (alloc.vec.Vec.new U8).length = 0 := rfl
  step as ⟨a, a1, a2⟩
  step as ⟨b, b1, b2⟩
  step as ⟨d, d1, d2⟩
  exact ⟨by rw [d1, b1, a1]; rfl, by omega⟩

@[step] theorem stretch_new_spec (a b c : U32) : stretch.Stretch.new a b c ⦃ r =>
    r = if (⟨a.val, b.val, c.val⟩ : Stretch).ok then .Ok ⟨a, b, c⟩ else .Err .Malformed ⦄ := by
  unfold stretch.Stretch.new
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hi : i.val = a.val := by scalar_tac
  have hj : j.val = b.val := by scalar_tac
  have : i.val * j.val ≤ U64.max := by
    have : a.val * b.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
    rw [hi, hj]; scalar_tac
  step as ⟨w, hw⟩
  rw [hi, hj] at hw
  simp only [Stretch.ok, ← hw, decide_eq_true_eq]
  step as ⟨k, hk⟩
  have hk : k.val = 19 * 2 ^ 10 := by scalar_tac
  by_cases h1 : a ≥ k
  swap
  · simp only [h1, if_false, bind_tc_ok, Bool.false_eq_true, WP.spec_ok]
    rw [if_neg (by scalar_tac)]
  simp only [h1, if_true, bind_assoc_eq, bind_tc_ok]
  step*
  all_goals first | (rw [if_pos (by scalar_tac)]) | (rw [if_neg (by scalar_tac)])

theorem stretch_read_spec (b : Str) : Reads (stretch.Stretch.read b) b Stretch.read stretchV := by
  have g (b : Str) := get32_spec b
  unfold Reads at g
  unfold Reads stretch.Stretch.read Stretch.read
  simp only [parser_bind]
  step with g as ⟨r1, h1, s1⟩
  rcases r1 with ⟨x, b1⟩ | e
  swap
  · obtain ⟨e', k1, k2⟩ := resV_err_eq h1; simp [k1, k2, Except.bind]
  simp only [branch_ok, bind_tc_ok]
  step with g as ⟨r2, h2, s2⟩
  have h1 := (Option.some.inj h1).symm
  rcases r2 with ⟨y, b2⟩ | e
  swap
  · obtain ⟨e', k1, k2⟩ := resV_err_eq h2; simp [h1, k1, k2, Except.bind]
  simp only [branch_ok, bind_tc_ok]
  step with g as ⟨r3, h3, s3⟩
  have h2 := (Option.some.inj h2).symm
  rcases r3 with ⟨z, b3⟩ | e
  swap
  · obtain ⟨e', k1, k2⟩ := resV_err_eq h3; simp [h1, h2, k1, k2, Except.bind]
  simp only [branch_ok, bind_tc_ok]
  have h3 := (Option.some.inj h3).symm
  step as ⟨r, hr⟩
  have := (s3 _ rfl).trans ((s2 _ rfl).trans (s1 _ rfl))
  by_cases ok : (⟨x.val, y.val, z.val⟩ : Stretch).ok <;>
    simp [hr, ok, h1, h2, h3, Except.bind, stretchV, parser_pure', parser_throw, errV]
  exact this

@[step] theorem stretch_same_spec (a b : stretch.Stretch) :
    stretch.Stretch.same a b ⦃ r => r = decide (stretchV a = stretchV b) ⦄ := by
  unfold stretch.Stretch.same
  simp only [stretchV, Stretch.mk.injEq, UScalar.val_eq_imp_iff.symm]
  split
  · split <;> simp [*]
  · simp [*]

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type} {I : host.Host η K St SK} (H : HostSpec I)

theorem deref_len {T} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).length = v.length :=
  congrArg List.length (deref_val v)
theorem deref_sV (v : Buf) : sV (alloc.vec.Vec.deref v) = bV v := congrArg bytesV (deref_val v)

theorem rw_spec (h : η) (c) (kref t x y : Str) (hk : Small kref.val) (ht : Small t.val) (hx : Small x.val)
    (hy : Small y.val) : H.Does (envelope.rw I h c kref t x y) h
      (Pw.rw (stretchV c) (sV kref) (sV t) (sV x) (sV y)) bV (·.length = num(digestBytes)) := by
  unfold HostSpec.Does envelope.rw sylvanite_core.params.DIGEST_BYTES
  step as ⟨s, hs⟩
  step with frame_spec s "salt" (by rw [hs]; decide +kernel) (by simp [hs]) as ⟨f, hf⟩
  step with put_spec _ _ _ _ _ hf as ⟨f1, h1⟩
  step with put_spec _ _ _ _ _ h1 as ⟨f2, h2⟩
  step with hash_spec _ _ _ _ _ h2 as ⟨salt, e1, l1⟩
  have := H.hard h c salt.deref y
  step with this as ⟨r, h', v, hr, hv, ev⟩
  subst hr
  simp only [branch_ok, bind_tc_ok]
  step as ⟨s2, hs2⟩
  step with frame_spec s2 "rw" (by rw [hs2]; decide +kernel) (by simp [hs2]) as ⟨f3, h3⟩
  step with put_spec _ _ _ _ _ h3 as ⟨f4, h4⟩
  step with put_spec _ _ _ _ _ h4 as ⟨f5, h5⟩
  step as ⟨cb, e2, l2⟩
  have := deref_len cb; have := deref_len salt; have := deref_len v
  step with put_spec _ _ _ _ _ h5 as ⟨f6, h6⟩
  step with put_spec _ _ _ _ _ h6 as ⟨f7, h7⟩
  step with put_spec _ _ _ _ _ h7 as ⟨f8, h8⟩
  step with put_spec _ _ _ _ _ h8 as ⟨f9, h9⟩
  step with put_spec _ _ _ _ _ h9 as ⟨f10, h10⟩
  step with hash_spec _ _ _ _ _ h10 as ⟨o, e3, l3⟩
  refine ⟨⟨_, rfl, ?_⟩, by rintro _ ⟨⟩; exact l3⟩
  simp only [deref_sV, e1, e2] at e3
  have ev : H.ans (.hard (stretchV c) (hashV 32 "salt" [sV kref, sV t]) (sV y)) h = (bV v, h') := by
    rw [ev, deref_sV, e1]; rfl
  simp [Pw.rw, ev, e3]

private theorem mac_spec (key head : Str) (ctx : Slice Buf) (hk : Small key.val) (hh : head.length < 2 ^ 21)
    (hc : ctx.length ≤ 4) (hc' : ∀ v ∈ ctx.val, v.length < 2 ^ 24) :
    envelope.mac key head ctx ⦃ v => bV v = hashV num(digestBytes) "envelope tag" (sV key :: sV head :: bsV ctx.val) ∧
      v.length = num(digestBytes) ⦄ := by
  unfold envelope.mac sylvanite_core.params.DIGEST_BYTES
  step as ⟨s, hs⟩
  step with frame_spec s "envelope tag" (by rw [hs]; decide +kernel) (by simp [hs]) as ⟨f, hf⟩
  step with put_spec _ _ _ _ _ hf as ⟨f1, h1⟩
  step with put_spec _ _ _ _ _ h1 as ⟨f2, h2⟩
  step with put_all_spec _ _ _ _ _ h2 (by scalar_tac) hc hc' as ⟨f3, h3⟩
  exact hash_spec _ _ _ _ num(digestBytes)#usize h3 (by scalar_tac) (by simp)

theorem enclose_spec (h : η) (key secret : Str) (ctx : Slice Buf) (hk : Small key.val) (hs : Small secret.val)
    (hc : ctx.length ≤ 4) (hc' : ∀ v ∈ ctx.val, v.length < 2 ^ 24) :
    H.Does (envelope.enclose I h key ctx secret) h (enclose (sV key) (bsV ctx.val) (sV secret)) bV
      (·.length = num(32 + digestBytes) + secret.length) := by
  unfold HostSpec.Does envelope.enclose
  have := H.rand h 32#usize (by simp)
  step with this as ⟨r, h', n, hr, hn, en⟩
  subst hr
  simp only [branch_ok, bind_tc_ok]
  step as ⟨s, hs⟩
  step with frame_spec s "envelope pad" (by rw [hs]; decide +kernel) (by simp [hs]) as ⟨f, hf⟩
  have := deref_len n
  step with put_spec _ _ _ _ _ hf as ⟨f1, h1⟩
  step with put_spec _ _ _ _ _ h1 as ⟨f2, h2⟩
  step with mask_spec _ _ _ _ _ h2 as ⟨m, em, lm⟩
  have := deref_len m
  step as ⟨head, eh⟩
  have lh : head.length = 32 + secret.length := by
    simp only [alloc.vec.Vec.length, eh, deref_val, List.length_append] at *; scalar_tac
  have := deref_len head
  step with mac_spec key head.deref ctx hk (by scalar_tac) hc hc' as ⟨t, et, lt⟩
  have := deref_len t
  step as ⟨o, eo⟩
  refine ⟨⟨_, rfl, ?_⟩, ?_⟩
  · have : bV head = bV n ++ bV m := by simp [bV, eh]
    have : bV o = bV head ++ bV t := by simp [bV, eo]
    simp only [deref_sV] at em et
    replace en : H.ans (.rand 32) h = (bV n, h') := en.symm
    simp [enclose, *]
  · rintro _ ⟨⟩
    simp only [alloc.vec.Vec.length, eo, deref_val, List.length_append] at *; scalar_tac

theorem disclose_spec (key e : Str) (ctx : Slice Buf) (hk : Small key.val)
    (hc : ctx.length ≤ 4) (hc' : ∀ v ∈ ctx.val, v.length < 2 ^ 24) :
    H.Gives (envelope.disclose key ctx e) (disclose (sV key) (bsV ctx.val) (sV e)) bV (·.length = 32) := by
  unfold HostSpec.Gives envelope.disclose
  step as ⟨r, hr⟩
  by_cases hl : e.val.length = num(64 + digestBytes)
  swap
  · have : ¬ e.len = envelope.ENVELOPE := by unfold envelope.ENVELOPE; scalar_tac
    simp [hr, this, disclose, hl, errV]
  have : e.len = envelope.ENVELOPE := by unfold envelope.ENVELOPE; scalar_tac
  simp only [hr, this, decide_true, if_true, branch_ok, bind_tc_ok]
  step as ⟨s, hs, ls⟩
  step with mac_spec key s ctx hk (by scalar_tac) hc hc' as ⟨t, et, lt⟩
  step as ⟨s2, hs2, _⟩
  step as ⟨b, hb⟩
  step as ⟨r1, hr1⟩
  simp only [sV, deref_val, hs, hs2, bytesV_slice, bytesV_drop, List.drop_zero, Nat.sub_zero] at et hb
  rw [show bytesV t.val = _ from et] at hb
  cases b
  · simp [hr1, disclose, hl, errV, sV, of_decide_eq_false hb.symm]
  simp only [hr1, if_true, branch_ok, bind_tc_ok]
  step as ⟨s3, hs3⟩
  step with frame_spec s3 "envelope pad" (by rw [hs3]; decide +kernel) (by simp [hs3]) as ⟨f, hf⟩
  step with put_spec _ _ _ _ _ hf as ⟨f1, h1⟩
  step as ⟨s4, hs4, _⟩
  step with put_spec _ _ _ _ _ h1 as ⟨f2, h2⟩
  step as ⟨s5, hs5, _⟩
  step with mask_spec _ _ _ _ _ h2 as ⟨m, em, lm⟩
  refine ⟨⟨_, rfl, ?_⟩, by rintro _ ⟨⟩; scalar_tac⟩
  have hb := of_decide_eq_true hb.symm
  clear h1 h2 hf hs3 et hr hr1
  simp [disclose, hl, sV, hb, em, hs4, hs5, bytesV_slice, bytesV_take]

end Sylvanite.Impl.Pw
