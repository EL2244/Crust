import Sylvanite.Proof.Impl.ProtoKeys2
/-! The short form of a validated key loads to the same key. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash
variable (E : Env)

theorem shorten_ok (b : Slice U8) {pk ws A} (e : bytesV b.val = E.C.encPk pk ws)
    (eA : expandA E.C pk.seed = some A) : keygen.shorten E.cx b ⦃ r => IsOk r ⦄ := by
  unfold keygen.shorten
  step with parse_spec E as ⟨o, p1, p2⟩
  obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 (p2 pk ws A e eA)
  obtain ⟨pk', A', hp⟩ := p1 t rfl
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
    rw [← length_bytesV, ho1, List.length_append, key_length_bytes, e1, length_bodyWords,
      length_bytesV, lo]
  step with alloc.vec.Vec.index_Range_spec as ⟨pf, hpf, _⟩
  step with proof_digest_spec E.wf as ⟨d, hd⟩
  simp only [lift, bind_tc_ok]
  have ld : d.to_slice.length = num(digestWords) := by simp [Slice.length]
  step with words_to_bytes_spec' as ⟨o2, ho2⟩
  exact ⟨_, rfl⟩

theorem load_short_ok (b : Slice U8) {pk d A} (e : bytesV b.val = E.shortBytes pk d)
    (eA : expandA E.C pk.seed = some A) : keygen.load_short E.cx b ⦃ r => IsOk r ⦄ := by
  unfold keygen.load_short params.HW
  step with parse_spec E as ⟨o, p1, p2⟩
  obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 (p2 pk _ A e eA)
  obtain ⟨pk', A', hp⟩ := p1 t rfl
  obtain ⟨w, x, a⟩ := t
  have hb := bodyLen_le E.wf
  have lw : w.val.length = bodyLen E.C + num(digestWords) := by
    have := congrArg List.length (bytes_inj (List.append_cancel_left (hp.bytes.symm.trans e)))
    simpa [length_bodyWords] using this
  dsimp only
  step with body_words_spec E.wf as ⟨nb, hnb⟩
  step as ⟨i1, hi1⟩
  split
  · exfalso; scalar_tac
  · step with alloc.vec.Vec.index_Range_spec as ⟨s1, hs1, ls1⟩
    step with alloc.vec.Vec.index_Range_spec as ⟨pf, hpf, lpf⟩
    step with digest_at_spec as ⟨d, hd⟩
    step with key_id_spec E.wf as ⟨kid, hk⟩
    step with expand_key_spec E kid a x hp.a hp.body as ⟨k, hk'⟩
    exact ⟨_, rfl⟩

theorem shorten_spec : E.ShortenSpec := by
  intro b
  obtain ⟨r, er, h⟩ := WP.spec_imp_exists (shorten_sound E b)
  rw [er, WP.spec_ok]
  refine ⟨h, fun pk ws e hA => ?_⟩
  obtain ⟨A, eA⟩ := Option.isSome_iff_exists.1 hA
  have := shorten_ok E b e ((E.toA_eq _).symm.trans eA)
  rwa [er, WP.spec_ok] at this

theorem load_short_spec : E.LoadShortSpec := by
  intro b
  obtain ⟨r, er, h⟩ := WP.spec_imp_exists (load_short_sound E b)
  rw [er, WP.spec_ok]
  refine ⟨h, fun pk d e hA => ?_⟩
  obtain ⟨A, eA⟩ := Option.isSome_iff_exists.1 hA
  have := load_short_ok E b e ((E.toA_eq _).symm.trans eA)
  rwa [er, WP.spec_ok] at this

theorem short_agrees : E.ShortAgrees := by
  intro b key h
  have hv := validate_spec E b
  rw [h, WP.spec_ok] at hv
  obtain ⟨pk, π, wf, e⟩ := hv.1 ⟨_, rfl⟩
  obtain ⟨o, ho, hm⟩ := hv.2 pk π wf e
  cases eA : expandA E.C pk.seed with
  | none => cases ho.symm.trans (E.val_checkKey_none eA); exact hm.elim
  | some A =>
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (E.nz.detVerPk pk A π)
    obtain rfl := Option.some.inj (ho.symm.trans (E.val_checkKey eA hc))
    cases c
    · exact hm.elim
    obtain ⟨_, es, s, rfl⟩ := WP.spec_imp_exists (shorten_ok E b e eA)
    have hs := shorten_sound E b
    rw [es, WP.spec_ok] at hs
    have e2 : bytesV s.deref.val = E.shortBytes pk (E.dProof π) := by
      obtain ⟨pk', ws, e1, -, e3⟩ := hs s rfl
      obtain ⟨rfl, rfl⟩ := encPk_inj (e.symm.trans e1)
      rw [deref_val]; exact e3
    obtain ⟨_, el, key', rfl⟩ := WP.spec_imp_exists (load_short_ok E s.deref e2 eA)
    have hl := load_short_sound E s.deref
    rw [el, WP.spec_ok] at hl
    obtain ⟨pk', d, A', e3, eA', hk⟩ := hl key' rfl
    obtain ⟨rfl, ed⟩ := encPk_inj (e2.symm.trans e3)
    obtain rfl := List.ofFn_injective ed
    obtain rfl := Option.some.inj (eA.symm.trans ((E.toA_eq _).symm.trans eA'))
    exact ⟨s, key', _, es, el, hm, hk⟩

end Sylvanite.Impl
