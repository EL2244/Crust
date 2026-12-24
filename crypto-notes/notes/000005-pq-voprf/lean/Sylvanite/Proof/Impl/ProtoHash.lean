import Sylvanite.Proof.Impl.ProtoCtx
import Sylvanite.Proof.Impl.ProtoWire
import Sylvanite.Proof.Impl.Transcript
import Sylvanite.Proof.Impl.SampleGauss
/-! phash.rs. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem or_add {a b k : ℕ} (hb : b < 2 ^ k) : 2 ^ k * a ||| b = 2 ^ k * a + b :=
  (Nat.two_pow_add_eq_or_of_lt hb a).symm

theorem tag_spec' (id kind : U8) (index : U32) :
    tags.tag id kind index ⦃ r => r.bv = tg id.val kind.val index.val ⦄ := by
  unfold tags.tag
  have h1 : id.val < 256 := by scalar_tac
  have h2 : kind.val < 256 := by scalar_tac
  have h3 : index.val < 2 ^ 32 := by scalar_tac
  step*
  apply BitVec.eq_of_toNat_eq
  have e : ((i6 ||| i7).bv).toNat = (i6 ||| i7).val := rfl
  have a1 : i1.val = id.val := by scalar_tac
  have a4 : i4.val = kind.val := by scalar_tac
  have a7 : i7.val = index.val := by scalar_tac
  have b0 : i.val = 2 ^ 48 * 21249 := by rw [i_post]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
  have b2 : i2.val = 2 ^ 40 * id.val := by
    rw [i2_post, a1]; simp only [U64.size, U64.numBits, Nat.shiftLeft_eq]; simp; omega
  have b5 : i5.val = 2 ^ 32 * kind.val := by
    rw [i5_post, a4]; simp only [U64.size, U64.numBits, Nat.shiftLeft_eq]; simp; omega
  have b3 : i3.val = 2 ^ 40 * (256 * 21249 + id.val) := by
    rw [i3_post, UScalar.val_or, b0, b2, or_add (by omega)]; ring
  have b6 : i6.val = 2 ^ 32 * (256 * (256 * 21249 + id.val) + kind.val) := by
    rw [i6_post, UScalar.val_or, b3, b5, or_add (by omega)]; ring
  rw [e, UScalar.val_or, b6, a7, or_add h3, tg, BitVec.toNat_ofNat]
  omega

theorem strm_word (C : Consts P) (O) (kind : ℕ) (seed : Digest) (sid : Word) {n : ℕ}
    (hn : n < 17 * C.B) : (C.strm O kind seed sid.toNat).word n = stream O (tg C.id kind 0) seed sid n := by
  have : n / 17 < C.B := by omega
  simp [Strm.word, flat, stream, Sampler.extend, this, Consts.strm]

theorem tag_spec (h : Ctx.WF cx C) (kind : U8) (index : U32) :
    tags.tag cx.s.id kind index ⦃ r => r.bv = tg C.id kind.val index.val ⦄ := by
  rw [← h.num.id]
  exact tag_spec' _ _ _

theorem coins_spec (h : Ctx.WF cx C) (kind : U8) (seed) (sid : U64) (n : Usize) (hn : n.val ≤ 2 ^ 18) :
    phash.coins cx kind seed sid n ⦃ r =>
      wordsV r.val = (C.strm hashFn kind.val (digestV seed) sid.val).take n.val ⦄ := by
  unfold phash.coins
  step with tag_spec h as ⟨t, ht⟩
  step as ⟨x, hx, hv⟩
  step with zeros_spec as ⟨o, ho, _⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  step with Xof.fill_spec _ _ hx as ⟨x', o', _, e, _⟩
  have hb := h.num.blocks.1
  have hl : o.slice.length = n.val := ho
  show wordsV o'.val = _
  rw [e]
  apply List.ext_getElem
  · simpa [Strm.take] using hl
  · intro i h1 h2
    have hi : i < n.val := by simpa only [Strm.take, List.length_ofFn] using h2
    simp only [List.getElem_map, List.getElem_range, Strm.take, List.getElem_ofFn]
    have := strm_word C hashFn kind.val (digestV seed) sid.bv (n := i) (by clear h1 h2; omega)
    rw [show sid.bv.toNat = sid.val from rfl] at this
    rw [this, ← show t.bv = _ from ht]
    exact congrFun hv i

theorem gaussians_spec (h : Ctx.WF cx C) (lad : params.Ladder) (kind : U8) (seed) (sid : U64)
    (n : Usize) (hl : lad.len.val ≤ 20) (hok : Sample.gaussOk (Sample.steps lad) n.val = true) :
    phash.gaussians cx lad kind seed sid n ⦃ r => r.length = n.val ∧ r.val.map (·.val) =
      C.gaussL (Sample.steps lad) n.val (C.strm hashFn kind.val (digestV seed) sid.val) ∧
      ∀ x ∈ r.val, |x.val| ≤ (Sample.steps lad).bound ⦄ := by
  unfold phash.gaussians
  step as ⟨st, h1, h2⟩
  have e : Sample.ladderOf st = Sample.steps lad := by
    simp [Sample.ladderOf, Sample.steps, h1, List.slice]
  have hlen : st.length = (Sample.steps lad).length := by rw [← e]; simp
  simp only [Sample.gaussOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hs : st.length ≤ 20 := by omega
  step with Sample.gauss_words_spec as ⟨w, hw⟩
  have hw' : w.val ≤ 2 ^ 18 := by rw [hw, e, gaussWords]; omega
  step with coins_spec h as ⟨c, hc⟩
  step as ⟨o, ho1, ho⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have hl' : o.slice.length = n.val := ho
  have hcl : c.deref.length = w.val := by
    have := congrArg List.length hc
    simpa [wordsV, Strm.take, alloc.vec.Vec.deref] using this
  step with Sample.gauss_spec as ⟨r, r1, r2, r3⟩
  rw [e] at r2 r3 hw
  refine ⟨r1.trans hl', ?_, r3⟩
  show r.val.map _ = _
  rw [r2, hl', deref_val, Consts.gaussL, ← hw, ← hc]; rfl

theorem wide_wordsV (l : List U64) : wide (wordsV l) = wordsVal l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [wordsV, wide, wordsVal, List.map_cons, List.foldr_cons, Nat.ofDigits_cons] at ih ⊢
    rw [ih]; rfl

theorem hstart_spec (h : Ctx.WF cx C) (kind : U8) (index : U32) (kid) (info : Slice U8) :
    phash.start cx kind index kid info ⦃ t => Transcript.Holds t (tg C.id kind.val index.val)
      [encD (digestV kid), bytesV info.val] ⦄ := by
  unfold phash.start
  step with tag_spec h as ⟨t, ht⟩
  step as ⟨t0, h0⟩
  step with Transcript.field_digest_spec _ _ _ _ h0 as ⟨t1, h1⟩
  apply WP.spec_mono (Transcript.field_spec _ _ _ _ h1)
  intro r hr
  rw [← ht]; exact hr

theorem wide_spec (h : Ctx.WF cx C) (t : transcript.Transcript) {kind index : ℕ} {fs}
    (ht : Transcript.Holds t (tg C.id kind index) fs) :
    phash.wide cx t ⦃ a => Fp.Rep P.p a (Consts.wideP P (C.hp hashFn kind index fs)) ⦄ := by
  unfold phash.wide params.FP_WORDS
  step with Transcript.block_spec _ _ _ ht as ⟨b, hb⟩
  step as ⟨s, h1, h2⟩
  apply WP.spec_mono (from_wide_spec h.fc s)
  intro a ha
  have : wordsV s.val = List.ofFn (C.hp hashFn kind index fs) := by
    apply List.ext_getElem (by simp [wordsV, h1, List.slice])
    intro i a1 a2
    have hi : i < 12 := by simpa using a2
    simp only [List.getElem_ofFn, Consts.hp, ← hb, blockV, wordsV, List.getElem_map, h1, List.slice,
      Fin.val_castLE]
    rw [getElem!_pos b.val i (by simp; omega)]
    simp
  rw [Consts.wideP, ← this, wide_wordsV]; exact ha

/-- The point that an input hashes to. -/
def pointOf (C : Consts P) (kid : Digest) (tag x : List Byte) : P.F :=
  Consts.wideP P (C.hp hashFn 1 0 [encD kid, tag, x])

theorem hpoint_spec (h : Ctx.WF cx C) (kid) (info input : Slice U8) :
    phash.point cx kid info input ⦃ r =>
      if input.length < 65535 ∧ pointOf C (digestV kid) (bytesV info.val) (bytesV input.val) ≠ 0 then
        ∃ a, r = .Ok a ∧ Fp.Rep P.p a (pointOf C (digestV kid) (bytesV info.val) (bytesV input.val))
      else ∃ e, r = .Err e ⦄ := by
  unfold phash.point params.MAX_INPUT_LEN
  dsimp only
  split
  · rw [WP.spec_ok, if_neg (by scalar_tac)]; simp
  · have hl : input.length < 65535 := by scalar_tac
    step with hstart_spec h as ⟨t, ht⟩
    step with Transcript.field_spec _ _ _ _ ht as ⟨t1, h1⟩
    step with wide_spec h _ h1 as ⟨x, hx⟩
    have hx' : Fp.Rep P.p x (pointOf C (digestV kid) (bytesV info.val) (bytesV input.val)) := by
      simpa [pointOf, tags.H1] using hx
    step with fp_is_zero_spec h.fc hx' as ⟨z, hz⟩
    step as ⟨z', hz'⟩
    subst hz'
    split
    · rw [WP.spec_ok, if_neg]; · simp
      rintro ⟨-, c⟩
      rw [if_neg c] at hz; scalar_tac
    · rw [WP.spec_ok, if_pos]; · simpa using hx'
      refine ⟨hl, fun c => ?_⟩
      rw [if_pos c] at hz; scalar_tac

theorem nsq_zpoly {d : ℕ} [NeZero d] (l : List I64) (hl : l.length = d) :
    Neg.nsq (zpoly d l) = (l.map fun x => x.val ^ 2).sum := by
  subst hl
  simp only [Neg.nsq, coeff_zpoly]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_map]
  rw [gi_get]

/-- What a tagged suite's `Tweak` holds for the value `x`. -/
structure TagRep (h : Ctx.WF cx C) (tw : phash.Tweak) (x : P.F) : Prop where
  val : Fp.Rep P.p tw.h x
  enc : bytesV tw.enc.val = encF x
  hh : Vals h.rg tw.hh.val fun _ : Fin 1 => P.red (P.incl (P.short x))

/-- Candidate number `c` for the tag value. -/
def tagOf (C : Consts P) (kid : Digest) (tag : List Byte) (c : ℕ) : P.F :=
  Consts.wideP P (C.hp hashFn 3 c [encD kid, tag])

theorem tag_try_spec (h : Ctx.WF cx C) (kid) (info : Slice U8) (c : U32) :
    phash.tag_try cx kid info c ⦃ r =>
      if Neg.nsq (P.short (tagOf C (digestV kid) (bytesV info.val) c.val)) ≤ P.Fh2 then
        ∃ tw, r = some tw ∧ TagRep h tw (tagOf C (digestV kid) (bytesV info.val) c.val)
      else r = none ⦄ := by
  unfold phash.tag_try
  simp only [sylvanite_ct.public_bool, bind_tc_ok, decide_eq_true_eq]
  step with hstart_spec h as ⟨t, ht⟩
  step with wide_spec h _ ht as ⟨x, hx⟩
  have hx' : Fp.Rep P.p x (tagOf C (digestV kid) (bytesV info.val) c.val) := by
    simpa [tagOf, tags.TAG_HASH] using hx
  step with round_lift_spec h.fc h.sl hx' as ⟨a, a1, a2, a3⟩
  have hd := h.sl.d_le
  have hl1 := h.sl.l1_le
  have la : a.deref.length = P.d := by simpa [deref_val] using a1
  have hb : ∀ y ∈ a.deref.val, |y.val| ≤ 2 ^ 47 := by
    intro y hy
    rw [deref_val] at hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have := a3 i (by omega)
    rw [gi_get]; omega
  step with norm_sq_spec _ (by omega) hb as ⟨n, hn⟩
  step as ⟨f, hf⟩
  have hf' : f.val = P.Fh2 := by rw [← h.num.fhSq]; scalar_tac
  rw [deref_val, ← nsq_zpoly _ a1, a2] at hn
  split
  · step with put_fp_spec h hx' as ⟨e, he⟩
    step with embed_spec h.rg _ _ h.num.s' la as ⟨v, hv⟩
    rw [if_pos (by rw [← hn, ← hf']; scalar_tac)]
    refine ⟨_, rfl, hx', by simpa [bytesV] using he, ?_⟩
    rwa [deref_val, a2] at hv
  · rw [WP.spec_ok, if_neg (by rw [← hn, ← hf']; scalar_tac)]

theorem tag_lift_spec (h : Ctx.WF cx C) (kid) (info : Slice U8) :
    phash.tag_lift cx kid info ⦃ r =>
      match Consts.firstShort P fun c => C.hp hashFn 3 c.val [encD (digestV kid), bytesV info.val] with
      | some x => ∃ tw, r = some tw ∧ TagRep h tw x
      | none => r = none ⦄ := by
  set f := tagOf C (digestV kid) (bytesV info.val) with hf
  set p : P.F → Bool := fun h => decide (Neg.nsq (P.short h) ≤ P.Fh2) with hp
  have e : (Consts.firstShort P fun c =>
      C.hp hashFn 3 c.val [encD (digestV kid), bytesV info.val]) =
      ((List.range' 0 (64 - 0)).map f).find? p := by
    unfold Consts.firstShort
    congr 1
  rw [e]
  generalize hL : ((List.range' 0 (64 - 0)).map f).find? p = o
  unfold phash.tag_lift phash.tag_lift_loop
  apply loop.spec_decr_nat (fun (x : Option phash.Tweak × U32) => 64 - x.2.val)
    (fun x => x.2.val ≤ 64 ∧ ((x.1 = none ∧ ((List.range' x.2.val (64 - x.2.val)).map f).find? p = o) ∨
      (x.2.val = 64 ∧ ∃ y tw, o = some y ∧ x.1 = some tw ∧ TagRep h tw y)))
  · rintro ⟨r, c⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold phash.tag_lift_loop.body params.MAX_TAG_TRIES
    split
    · have hc : c.val < 64 := by scalar_tac
      obtain ⟨rfl, h2⟩ | ⟨h2, -⟩ := h2; swap; · omega
      step with tag_try_spec h as ⟨t, ht⟩
      rw [show 64 - c.val = (64 - (c.val + 1)) + 1 by omega, List.range'_succ, List.map_cons,
        List.find?_cons] at h2
      split_ifs at ht with c1
      · obtain ⟨tw, rfl, ht⟩ := ht
        rw [show p (f c.val) = true from decide_eq_true c1] at h2
        simp only [WP.spec_ok]
        exact ⟨by simp, .inr ⟨rfl, _, _, h2.symm, rfl, ht⟩, by simp; omega⟩
      · subst ht
        rw [show p (f c.val) = false from decide_eq_false c1] at h2
        step as ⟨c1, hc1⟩
        exact ⟨by omega, .inl (by rw [hc1]; exact h2), by omega⟩
    · have hc : c.val = 64 := by scalar_tac
      simp only [WP.spec_ok]
      obtain ⟨rfl, h2⟩ | ⟨-, y, tw, rfl, rfl, h2⟩ := h2
      · rw [hc] at h2; cases h2; rfl
      · exact ⟨_, rfl, h2⟩
  · exact ⟨by simp, .inl ⟨rfl, hL⟩⟩

theorem tweak_spec (E : Env) (kid) (info : Slice U8) :
    phash.tweak E.cx kid info ⦃ r =>
      (∀ tw, r = .Ok tw → ∃ tag : E.S.H.Tag, bytesV info.val = tag.1.1) ∧
      ∀ tag : E.S.H.Tag, bytesV info.val = tag.1.1 →
        match E.S.H.toH (E.H (.inl (.inl (.ht (digestV kid) tag)))) with
        | some h => ∃ tw, r = .Ok tw ∧ E.TweakRep tw h
        | none => ∃ e, r = .Err e ⦄ := by
  have h := E.wf
  have ht := h.num.tau
  have he := h.num.small.2.2.2.2.1
  unfold phash.tweak params.MAX_INPUT_LEN
  dsimp only
  split
  · have e0 : E.P.e = 0 := by scalar_tac
    have : IsEmpty (Fin E.P.e) := by rw [e0]; infer_instance
    split
    · rw [WP.spec_ok]
      refine ⟨by simp, fun tag e => ?_⟩
      have := congrArg List.length e
      rw [tag.2 e0, length_bytesV] at this
      exfalso; simp at this; scalar_tac
    · have hl : info.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
      step with fp_zero_spec h.fc as ⟨z, hz⟩
      step with zeros_spec as ⟨v, v1, v2⟩
      refine ⟨fun _ _ => ⟨⟨⟨[], by simp⟩, fun _ => rfl⟩, by simp [hl, bytesV]⟩, fun tag _ => ?_⟩
      erw [E.eqs.ht (digestV kid) tag]
      show match Consts.toH E.P _ with | some h => _ | none => _
      rw [Consts.toH, if_pos (fun b => isEmptyElim b)]
      refine ⟨_, rfl, ⟨0, hz, fun b => isEmptyElim b⟩, ?_, 0, ⟨?_, ?_, fun i => ?_⟩,
        fun b => isEmptyElim b⟩
      · simp [bytesV, encFs, List.ofFn_eq_nil_iff.2 e0]
      · simpa [h.num.deg] using v1
      · intro i _; rw [v2]; exact E.P.primeq.out.pos
      · funext c; simp [blk, vw, v2]
  · have e1 : E.P.e = 1 := by scalar_tac
    split
    · rw [WP.spec_ok]
      refine ⟨by simp, fun tag e => ?_⟩
      have := tag.1.2
      rw [← e, length_bytesV] at this
      exfalso; scalar_tac
    · have hl : (bytesV info.val).length < 65535 := by rw [length_bytesV]; scalar_tac
      step with tag_lift_spec h as ⟨o, ho⟩
      have key : ∀ r, (r = match o with
          | none => core.result.Result.Err params_ctx.Error.InvalidInput
          | some t => core.result.Result.Ok t) → ∀ tag : E.S.H.Tag, bytesV info.val = tag.1.1 →
          match Consts.toH E.P fun _ c => E.C.hp hashFn 3 c.val [encD (digestV kid), tag.1.1] with
          | some h => ∃ tw, r = .Ok tw ∧ E.TweakRep tw h
          | none => ∃ e, r = .Err e := by
        intro r hr tag e
        rw [← e, Consts.toH]
        split at ho
        · next x hx =>
          obtain ⟨tw, rfl, t1, t2, t3⟩ := ho
          rw [if_pos (by simp [hx])]
          refine ⟨_, hr, ⟨x, t1, by simp [hx]⟩, ?_, _, t3, by simp [hx]⟩
          simp [t2, hx, encFs, e1]
        · next hx =>
          subst ho
          rw [if_neg (fun c => by simpa [hx] using c ⟨0, by omega⟩)]
          exact ⟨_, hr⟩
      cases o <;> rw [WP.spec_ok] <;>
        exact ⟨fun _ _ => ⟨⟨⟨_, hl⟩, fun c => by omega⟩, rfl⟩, fun tag e => by erw [E.eqs.ht (digestV kid) tag]; exact key _ rfl tag e⟩

theorem statement_spec (h : Ctx.WF cx C) (kid) (info : Slice U8) (tw : phash.Tweak) (ct : Slice U8) :
    phash.statement cx kid info tw ct ⦃ r => digestV r = C.hf hashFn 0x40 0
      [encD (digestV kid), bytesV info.val, bytesV tw.enc.val, bytesV ct.val] ⦄ := by
  unfold phash.statement
  step as ⟨i, hi⟩
  step with hstart_spec h as ⟨t, ht⟩
  step with Transcript.field_spec _ _ _ _ ht as ⟨t1, h1⟩
  step with Transcript.field_spec _ _ _ _ h1 as ⟨t2, h2⟩
  apply WP.spec_mono (Transcript.digest_spec _ _ _ h2)
  intro r hr
  have : i.val = 0x40 := by simp [hi, tags.SYS_CLIENT, tags.N_INIT]
  simpa [Consts.hf, this, deref_val] using hr

theorem check_spec (h : Ctx.WF cx C) (kid) (info ct yz : Slice U8) :
    phash.check cx kid info ct yz ⦃ r => digestV r = C.hf hashFn 4 0
      [encD (digestV kid), bytesV info.val, bytesV ct.val, bytesV yz.val] ⦄ := by
  unfold phash.check
  step with hstart_spec h as ⟨t, ht⟩
  step with Transcript.field_spec _ _ _ _ ht as ⟨t1, h1⟩
  step with Transcript.field_spec _ _ _ _ h1 as ⟨t2, h2⟩
  apply WP.spec_mono (Transcript.digest_spec _ _ _ h2)
  intro r hr
  simpa [Consts.hf, tags.CHECK] using hr

theorem output_spec (h : Ctx.WF cx C) (kid) (info input : Slice U8) {a} {x : P.F}
    (ha : Fp.Rep P.p a x) :
    phash.output cx kid info input a ⦃ r => digestV r = C.hf hashFn 2 0
      [encD (digestV kid), bytesV info.val, bytesV input.val, encF x] ⦄ := by
  unfold phash.output
  step with put_fp_spec h ha as ⟨e, he⟩
  step with hstart_spec h as ⟨t, ht⟩
  step with Transcript.field_spec _ _ _ _ ht as ⟨t1, h1⟩
  step with Transcript.field_spec _ _ _ _ h1 as ⟨t2, h2⟩
  apply WP.spec_mono (Transcript.digest_spec _ _ _ h2)
  intro r hr
  have he' : bytesV e.val = encF x := by simpa [bytesV] using he
  simpa [Consts.hf, tags.H2, deref_val, he'] using hr

theorem proof_digest_spec (h : Ctx.WF cx C) (pf : Slice U64) :
    phash.proof_digest cx pf ⦃ r => digestV r = hash hashFn (tg C.id 0 2) (wordsV pf.val) ⦄ := by
  unfold phash.proof_digest
  step with tag_spec h as ⟨t, ht⟩
  apply WP.spec_mono (Xof.hash_spec _ _)
  intro r hr
  simpa [ht, tags.KID] using hr

theorem key_id_spec (h : Ctx.WF cx C) (body : Slice U64) (d) :
    phash.key_id cx body d ⦃ r => digestV r = hash hashFn (tg C.id 0 0)
      (List.ofFn (hash hashFn (tg C.id 0 1) (wordsV body.val)) ++ List.ofFn (digestV d)) ⦄ := by
  unfold phash.key_id
  step with tag_spec h as ⟨t, ht⟩
  step as ⟨b, hb⟩
  step with tag_spec h as ⟨t0, ht0⟩
  simp only [lift, bind_tc_ok]
  apply WP.spec_mono (Xof.hash2_spec _ _ _)
  intro r hr
  simp only [Array.val_to_slice, wordsV_digest, hb, ht, ht0] at hr
  simpa [tags.KID] using hr

end Sylvanite.Impl
