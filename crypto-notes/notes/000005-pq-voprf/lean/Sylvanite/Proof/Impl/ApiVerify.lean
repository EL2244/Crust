import Sylvanite.Spec.Code.ApiDefs
import Sylvanite.Proof.Impl.ProtoMain
import Sylvanite.Proof.Impl.Erase
import Sylvanite.Proof.Impl.ProtoEval
import Sylvanite.Gen.ServerCheck
/-! The check of an output with one verdict agrees with Evaluate. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash

theorem raw_point_spec {cx : params_ctx.Ctx} {P : Params} {C : Consts P} (h : Ctx.WF cx C) (kid)
    (info input : Slice U8) : server_check.raw_point cx kid info input ⦃ a =>
      Fp.Rep P.p a (pointOf C (digestV kid) (bytesV info.val) (bytesV input.val)) ⦄ := by
  unfold server_check.raw_point
  step with hstart_spec h as ⟨t, ht⟩
  step with Transcript.field_spec _ _ _ _ ht as ⟨t1, h1⟩
  apply WP.spec_mono (wide_spec h _ h1)
  intro x hx
  simpa [pointOf, tags.H1] using hx

/-- True exactly if the PRF has a value at the tag and input, and `out` is its encoding. -/
theorem server_check_spec (E : Env) {ek kid k} (hk : E.EkRep ek kid k) (info input out : Slice U8) :
    server_check.verify E.cx ek info input out ⦃ b => b = true ↔
      ∃ (tag : E.S.H.Tag) (x : Short) (d : Digest), bytesV info.val = tag.1.1 ∧ bytesV input.val = x.1 ∧
        (E.Z.lift (E.S.prf kid k tag x)).val E.H = some (some d) ∧ bytesV out.val = encD d ⦄ := by
  have h := E.wf
  have hl := hk.k.len
  obtain rfl := hk.kid
  unfold server_check.verify params.MAX_INPUT_LEN params.DIGEST_BYTES
  dsimp only
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨-, -, d, -, -, -, e⟩
    have := congrArg List.length e
    rw [length_bytesV, encD, length_bytes, List.length_ofFn] at this
    scalar_tac
  have lo : out.length = num(digestBytes) := by scalar_tac
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨-, x, -, -, e, -⟩
    have := x.2
    rw [← e, length_bytesV] at this
    scalar_tac
  have li : input.length < 65535 := by scalar_tac
  step with tweak_spec E as ⟨r, r1, r2⟩
  cases r with
  | Err e =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨tag, x, d, e1, -, e3, -⟩
    have := r2 tag e1
    replace e3 := (val_prf E _ k tag x).symm.trans e3
    split at this
    · simp at this
    · next hn => rw [hn] at e3; cases e3
  | Ok tw =>
    obtain ⟨tag, et⟩ := r1 tw rfl
    have uniq : ∀ tag' : E.S.H.Tag, bytesV info.val = tag'.1.1 → tag' = tag := fun t e =>
      Subtype.ext (Subtype.ext (e.symm.trans et))
    have := r2 tag et
    split at this; swap; · simp at this
    rename_i hv hh
    obtain ⟨_, c, ⟨y, hy, hy'⟩, -, -⟩ := this
    cases c
    dsimp only
    step with raw_point_spec h as ⟨a, ha⟩
    step as ⟨f, hf⟩
    have h0 := hk.k.rep 0 (by simp [hl])
    simp only [Fin.val_zero] at h0
    rw [← hf] at h0
    step with fp_add_spec h.fc h0 ha as ⟨z, hz⟩
    have hz1 := tag_key_spec h ek.k hk.k hv hy hy' hz
    step with hz1 as ⟨z1, h1⟩
    step with chi_spec h h1 as ⟨f1, hf1⟩
    step with output_spec h _ _ _ hf1 as ⟨o, ho⟩
    step as ⟨s, back, hs, hback⟩
    step as ⟨s1, hs1⟩
    step with fp_is_zero_spec h.fc ha as ⟨i2, hi2⟩
    step with fp_is_zero_spec h.fc h1 as ⟨i3, hi3⟩
    step as ⟨i4, hi4, hi4'⟩
    step as ⟨g, hg⟩
    step with differ_spec as ⟨i5, _, hi5⟩
    step as ⟨i6, hi6, hi6'⟩
    step as ⟨i7, hi7⟩
    have eg : encD (digestV g) = bytesV out.val := by
      rw [encD, hg, hback, hs1, Array.from_slice_val _ _ (by simpa using lo)]
    have z6 : i7 = 0#u64 ↔ i2.val = 0 ∧ i3.val = 0 ∧ i5 = 0#u64 := by
      rw [hi7, UScalar.eq_equiv, UScalar.eq_equiv, hi6, UScalar.val_or, hi4, UScalar.val_or]
      simp [Nat.or_eq_zero_iff, and_assoc]
    rw [decide_eq_true_iff, z6, hi2, hi3, hi5]
    constructor
    · rintro ⟨c1, c2, c3⟩
      refine ⟨tag, ⟨_, (length_bytesV input.val).trans_lt li⟩, digestV g, et, rfl, ?_, eg.symm⟩
      refine (val_prf E _ k tag _).trans ?_
      rw [hh, Option.bind_some, ← et, if_neg, ← c3, ho]
      rintro (c | c)
      · simp [c] at c1
      · simp [c] at c2
    · rintro ⟨t, x, d, e1, e2, e3, e4⟩
      obtain rfl := uniq t e1
      replace e3 := (val_prf E _ k t x).symm.trans e3
      rw [hh, Option.bind_some, ← e1, ← e2] at e3
      dsimp only at e3
      split at e3
      · cases e3
      · rename_i c
        rw [not_or] at c
        refine ⟨if_neg c.1, if_neg c.2, ?_⟩
        have : List.ofFn (digestV g) = List.ofFn d := bytes_injective (eg.trans e4)
        rw [List.ofFn_injective this, ho]
        exact Option.some.inj (Option.some.inj e3)

namespace Api

theorem verify_of {E : Env} (R : E.Refines) : ∀ ek x info out r, LoadedEk E.cx ek →
    server.evaluate E.cx ek info x = .ok r → api.Evaluator.verify ⟨E.cx, ek⟩ x info out ⦃ b =>
      b = true ↔ ∃ d, r = .Ok d ∧ bytesV out.val = digestBytes d ⦄ := by
  intro ek x info out r hl e
  obtain ⟨kid, k, hk⟩ := R.ekRep hl
  obtain ⟨h1, h2⟩ := spec_of_ok (R.evaluate ek kid k info x hk) e
  apply WP.spec_mono (server_check_spec E hk info x out)
  intro b hb
  rw [hb]
  constructor
  · rintro ⟨t, y, d, e1, e2, e3, e4⟩
    obtain ⟨a, rfl, rfl⟩ := (h2 t y e1 e2).of_some e3
    exact ⟨a, rfl, e4⟩
  · rintro ⟨d, rfl, e4⟩
    obtain ⟨t, y, e1, e2⟩ := h1 ⟨d, rfl⟩
    obtain ⟨b, e3, rfl⟩ := (h2 t y e1 e2).ok
    exact ⟨t, y, _, e1, e2, e3, e4⟩

end Api
end Sylvanite.Impl
