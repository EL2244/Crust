import Sylvanite.Proof.Impl.ProtoKeys1
/-! keygen.rs: validate, shorten and load_short. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash Seeding
variable (E : Env)

theorem Env.toA_eq (ρ : Digest) :
    E.S.H.toA (induced E.H (.inl (.expA ρ))) = expandA E.C ρ :=
  congrArg E.C.toA (E.eqs.expA ρ)

theorem Env.kid_eq (pk π) : induced E.H (.inl (.kid pk π)) = E.kidOf pk (E.dProof π) := by
  show E.H (.inr (.kid0 _ _)) = _
  rw [E.eqs.kid0, E.eqs.kid1, E.eqs.kid2]; rfl

theorem val_checkKey_none {S : Suite} (H : ∀ q, S.R q) {pk π}
    (h : S.H.toA (H (.inl (.expA pk.seed))) = none) : (S.checkKey pk π).val H = some none := by
  simp only [Suite.checkKey, Comp.val_bind, Suite.val_hash, Option.bind_some, h]; rfl

theorem val_checkKey {S : Suite} (H : ∀ q, S.R q) {pk π A b}
    (h : S.H.toA (H (.inl (.expA pk.seed))) = some A)
    (hb : (S.pk.verify pk A π).val (fun q => H (.inr (.inr q))) = some b) :
    (S.checkKey pk π).val H =
      some (if b then some ⟨H (.inl (.kid pk π)), ⟨pk.mat, A⟩⟩ else none) := by
  simp only [Suite.checkKey, Comp.val_bind, Suite.val_hash, Option.bind_some, h,
    Suite.checkKeyWith, Suite.val_liftPk, hb]
  cases b <;> rfl

theorem Env.val_checkKey_none {pk : PubKey E.C.hashes} {π} (h : expandA E.C pk.seed = none) :
    (E.Z.lift (E.S.checkKey pk π)).val E.H = some none :=
  (val_lift _ _).trans (Impl.val_checkKey_none _ ((E.toA_eq _).trans h))

theorem Env.val_checkKey {pk : PubKey E.C.hashes} {π A b} (h : expandA E.C pk.seed = some A)
    (hb : (E.N.pk.verify pk A π).val (fun q => E.H (.inl (.inr (.inr q)))) = some b) :
    (E.Z.lift (E.S.checkKey pk π)).val E.H =
      some (if b then some ⟨E.kidOf pk (E.dProof π), ⟨pk.mat, A⟩⟩ else none) := by
  have := (val_lift E.H _).trans (Impl.val_checkKey (S := E.S) _ ((E.toA_eq _).trans h) hb)
  rw [E.kid_eq pk π] at this
  exact this

variable {E}
theorem Parsed.le {b t pk A} (h : Parsed E b t pk A) : bodyLen E.C ≤ t.1.val.length := by
  have := congrArg List.length h.take
  rw [length_bodyWords, List.length_take, length_wordsV] at this; omega

theorem Parsed.front {b t pk A} (h : Parsed E b t pk A) {s : List U64}
    (e : s = t.1.val.slice 0 (bodyLen E.C)) : wordsV s = E.C.bodyWords pk := by
  rw [e, ← h.take]; simp [wordsV, List.slice, List.map_take]

theorem Parsed.back {b t pk A} (h : Parsed E b t pk A) {s : List U64}
    (e : s = t.1.val.slice (bodyLen E.C) t.1.val.length) :
    bytesV b = E.C.encPk pk (wordsV s) := by
  have : wordsV s = (wordsV t.1.val).drop (bodyLen E.C) := by
    rw [e]; simp [wordsV, List.slice, List.map_drop, List.take_of_length_le]
  rw [h.bytes, this, Consts.encPk, ← h.take, List.take_append_drop]

theorem encPk_inj {pk pk' : PubKey E.C.hashes} {w w'} (e : E.C.encPk pk w = E.C.encPk pk' w') :
    pk = pk' ∧ w = w' := by
  have := List.append_inj (bytes_inj (List.append_cancel_left e))
    (by rw [length_bodyWords, length_bodyWords])
  exact ⟨bodyWords_inj E.wf this.1, this.2⟩

theorem key_length_bytes (w : List Word) : (bytes w).length = 8 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [bytes, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]; simp [Fips202.bytesOfLane]; omega

variable (E)
theorem validate_spec : E.ValidateSpec := by
  intro b
  unfold keygen.validate
  step with parse_spec E as ⟨o, p1, p2⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]
    refine ⟨fun ⟨_, h⟩ => (nomatch h), fun pk π _ e => ⟨none, E.val_checkKey_none ?_, trivial⟩⟩
    cases eA : expandA E.C pk.seed with
    | none => rfl
    | some A => cases p2 pk _ A e eA
  | some t =>
    obtain ⟨pk, A, hp⟩ := p1 t rfl
    obtain ⟨w, x, a⟩ := t
    have hl := hp.le
    dsimp only at hl ⊢
    step with body_words_spec E.wf as ⟨nb, hnb⟩
    step with alloc.vec.Vec.index_Range_spec as ⟨pf, hpf, _⟩
    step with alloc.vec.Vec.index_Range_spec as ⟨s1, hs1, _⟩
    have e1 := hp.front (s := s1.val) (by rw [hs1, hnb])
    have e2 := hp.back (s := pf.val) (by rw [hpf, hnb]; simp)
    step with verify_key_spec E a.deref x s1 pf (by rw [deref_val]; exact hp.a) hp.body e1 as ⟨v, hv⟩
    split
    · rename_i h1
      obtain ⟨π, wf, eπ, hπ⟩ := hv.1 h1
      step with proof_digest_spec E.wf as ⟨d, hd⟩
      step with key_id_spec E.wf as ⟨kid, hk⟩
      step with expand_key_spec E kid a x hp.a hp.body as ⟨k, hk'⟩
      refine ⟨fun _ => ⟨pk, π, wf, by rw [e2, eπ]; rfl⟩, fun pk' π' _ e => ?_⟩
      obtain ⟨rfl, e'⟩ := encPk_inj (e2.symm.trans e)
      obtain rfl := E.nz.injPk (eπ.symm.trans e')
      refine ⟨_, E.val_checkKey hp.exp hπ, ?_⟩
      rw [hk, hd, e1, eπ] at hk'
      exact hk'
    · rename_i h1
      simp only [WP.spec_ok]
      refine ⟨fun ⟨_, h⟩ => (nomatch h), fun pk' π wf e => ?_⟩
      obtain ⟨rfl, e'⟩ := encPk_inj (e2.symm.trans e)
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (E.nz.detVerPk pk A π)
      cases c
      · exact ⟨_, E.val_checkKey hp.exp hc, trivial⟩
      · exact absurd (hv.2 ⟨π, wf, e', hc⟩) h1

theorem shorten_sound (b : Slice U8) : keygen.shorten E.cx b ⦃ r => ∀ o, r = .Ok o →
    ∃ pk ws, bytesV b.val = E.C.encPk pk ws ∧ (E.matA pk).isSome ∧
      bytesV o.val = E.shortBytes pk (hash hashFn (tg E.C.id 0 2) ws) ⦄ := by
  unfold keygen.shorten
  step with parse_spec E as ⟨o, p1, p2⟩
  cases o with
  | none => simp only [WP.spec_ok]; intro _ h; cases h
  | some t =>
    obtain ⟨pk, A, hp⟩ := p1 t rfl
    obtain ⟨w, x, a⟩ := t
    have hl := hp.le
    have hb := bodyLen_le E.wf
    dsimp only at hl ⊢
    step with body_words_spec E.wf as ⟨nb, hnb⟩
    step with header_spec E.wf as ⟨o, ho⟩
    have lo : o.val.length = 2 := by rw [← length_bytesV, ho]; rfl
    step with alloc.vec.Vec.index_Range_spec as ⟨s1, hs1, ls1⟩
    have e1 := hp.front (s := s1.val) (by rw [hs1, hnb])
    step with words_to_bytes_spec' as ⟨o1, ho1⟩
    have lo1 : o1.val.length = 2 + 8 * bodyLen E.C := by
      rw [← length_bytesV, ho1, List.length_append, key_length_bytes, e1, length_bodyWords, length_bytesV, lo]
    step with alloc.vec.Vec.index_Range_spec as ⟨pf, hpf, _⟩
    have e2 := hp.back (s := pf.val) (by rw [hpf, hnb]; simp)
    step with proof_digest_spec E.wf as ⟨d, hd⟩
    simp only [Std.lift, bind_tc_ok]
    have ld : d.to_slice.length = num(digestWords) := by simp [Slice.length]
    step with words_to_bytes_spec' as ⟨o2, ho2⟩
    rintro _ ⟨⟩
    refine ⟨pk, _, e2, Option.isSome_iff_exists.2 ⟨A, (E.toA_eq _).trans hp.exp⟩, ?_⟩
    rw [ho2, ho1, ho, e1, key_slice_val, wordsV_digest, hd]
    simp [Env.shortBytes, Consts.encPk, bytes]

theorem load_short_sound (b : Slice U8) : keygen.load_short E.cx b ⦃ r => ∀ key, r = .Ok key →
    ∃ pk d A, bytesV b.val = E.shortBytes pk d ∧ E.matA pk = some A ∧
      E.KeyRep key ⟨E.kidOf pk d, ⟨pk.mat, A⟩⟩ ⦄ := by
  unfold keygen.load_short params.HW
  step with parse_spec E as ⟨o, p1, p2⟩
  cases o with
  | none => simp only [WP.spec_ok]; intro _ h; cases h
  | some t =>
    obtain ⟨pk, A, hp⟩ := p1 t rfl
    obtain ⟨w, x, a⟩ := t
    have hb := bodyLen_le E.wf
    dsimp only
    step with body_words_spec E.wf as ⟨nb, hnb⟩
    step as ⟨i1, hi1⟩
    split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · rename_i h1
      have hw : w.val.length = i1.val := by scalar_tac
      step with alloc.vec.Vec.index_Range_spec as ⟨s1, hs1, ls1⟩
      have e1 := hp.front (s := s1.val) (by rw [hs1, hnb])
      step with alloc.vec.Vec.index_Range_spec as ⟨pf, hpf, lpf⟩
      have e2 := hp.back (s := pf.val) (by rw [hpf, hnb, hw])
      have l6 : pf.val.length = num(digestWords) := by scalar_tac
      step with digest_at_spec as ⟨d, hd⟩
      rw [List.take_of_length_le (by rw [length_wordsV, l6])] at hd
      step with key_id_spec E.wf as ⟨kid, hk⟩
      step with expand_key_spec E kid a x hp.a hp.body as ⟨k, hk'⟩
      rintro _ ⟨⟩
      refine ⟨pk, digestV d, A, by rw [e2, ← hd]; rfl, (E.toA_eq _).trans hp.exp, ?_⟩
      rw [hk, e1] at hk'
      exact hk'

end Sylvanite.Impl
