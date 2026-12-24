import Sylvanite.Spec.Code.ProtoKeys
import Sylvanite.Proof.Impl.ProtoKeys2
/-! keygen.rs: key generation; server.rs: loading a secret key. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash
open Seeding hiding lift

theorem val_keyAttempt_none {S : Suite} {Z : Seeding S} (H : ∀ q, S.R q) {t}
    (h : S.H.toA (H (.inl (.expA (Z.rho t)))) = none) : (Z.keyAttempt t).val H = some none := by
  simp only [Seeding.keyAttempt, Comp.val_bind, Suite.val_hash, Option.bind_some, h]; rfl

open Classical in
theorem val_keyAttempt {S : Suite} {Z : Seeding S} (H : ∀ q, S.R q) {t A}
    (h : S.H.toA (H (.inl (.expA (Z.rho t)))) = some A)
    (hd : ∀ st A w m c, ((Z.provePk st A w m c).val fun q => H (.inr (.inr q))).isSome) :
    (Z.keyAttempt t).val H = some
      ((if S.cert (Z.keyCoins t).wit ∧ (Z.keyCoins t).K2 then (Z.keyProver t).bind fun r =>
        ((Z.provePk ⟨Z.rho t, (Z.keyCoins t).pub A⟩ A (Z.keyCoins t).wit (Z.keyMask t) r).val
          fun q => H (.inr (.inr q))).join else none).map fun π =>
        ⟨⟨Z.rho t, (Z.keyCoins t).pub A⟩, π, H (.inl (.kid ⟨Z.rho t, (Z.keyCoins t).pub A⟩ π)), A,
          Z.keyCoins t⟩) := by
  simp only [Seeding.keyAttempt, Comp.val_bind, Suite.val_hash, Option.bind_some, h]
  by_cases c : S.cert (Z.keyCoins t).wit ∧ (Z.keyCoins t).K2
  · rw [if_neg (not_not.2 c), if_pos c]
    cases Z.keyProver t with
    | none => rfl
    | some r =>
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1
        (hd ⟨Z.rho t, (Z.keyCoins t).pub A⟩ A (Z.keyCoins t).wit (Z.keyMask t) r)
      simp only [Comp.val_bind, Suite.val_liftPk, ho, Option.bind_some]
      cases o <;> rfl
  · rw [if_pos c, if_neg c]; rfl

theorem key_modList {q : ℕ} {y : List U64} {z : List ℤ} (h : Bd q y)
    (e : y.map (fun x => (x.val : ZMod q)) = z.map (Int.cast : ℤ → ZMod q)) : ModList q y z := by
  refine ⟨h, e.trans ?_⟩
  simp [List.map_eq_flatMap]

namespace Env
variable (E : Env)

open Classical in
/-- The key proof of the attempt with seed `σ`. -/
noncomputable def proofOf (σ : Digest) (A : E.P.MatA) : Option E.N.pk.Proof :=
  if E.N.cert (E.coinsOf σ).wit ∧ (E.coinsOf σ).K2 then
    (E.N.coinsPk.run (E.C.strm hashFn 0x87 σ 0).word).1.bind fun r =>
      ((E.N.provePk (E.pkOf σ A) A (E.coinsOf σ).wit
        (E.N.pkMask (E.C.gaussL E.C.ladG E.C.Jg (E.C.strm hashFn 0x13 σ 0))) r).val
          fun q => E.H (.inl (.inr (.inr q)))).join
  else none

/-- The key of the attempt with seed `σ`. -/
noncomputable def keyOf (σ : Digest) : Option E.S.ServerKey :=
  (expandA E.C (rhoOf E.C σ)).bind fun A => (E.proofOf σ A).map fun π =>
    ⟨E.pkOf σ A, π, E.kidOf (E.pkOf σ A) (E.dProof π), A, E.coinsOf σ⟩

theorem val_attempt (seed : Digest) (a) :
    (E.Z.keyAttempt (keyTapeOf E.H seed a)).val (induced E.H) = some (E.keyOf (E.sigmaOf seed a)) := by
  have e : keyTapeOf E.H seed a =
      (rhoOf E.C (E.sigmaOf seed a), E.C.keyTape hashFn (E.sigmaOf seed a)) := by
    refine (E.eqs.ktape _).trans ?_
    rw [E.eqs.kseed a seed |>.trans (rfl : _ = E.sigmaOf seed a)]; rfl
  rw [e, keyOf]
  generalize E.sigmaOf seed a = σ
  cases eA : expandA E.C (rhoOf E.C σ) with
  | none => exact val_keyAttempt_none _ ((E.toA_eq _).trans eA)
  | some A =>
    refine (val_keyAttempt (S := E.S) (Z := E.Z) (induced E.H) (A := A)
      (t := (rhoOf E.C σ, E.C.keyTape hashFn σ)) ((E.toA_eq _).trans eA) E.nz.detPk).trans ?_
    refine congrArg some ?_
    rw [Option.bind_some]
    refine congrArg₂ Option.map (funext fun π => ?_) rfl
    exact congrArg (fun k => (⟨E.pkOf σ A, π, k, A, E.coinsOf σ⟩ : E.S.ServerKey))
      (E.kid_eq (E.pkOf σ A) π)

theorem wf_proofOf {σ A π} (h : E.proofOf σ A = some π) : E.nz.wfPk π ∧ (E.coinsOf σ).K2 := by
  unfold proofOf at h
  split_ifs at h with c
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨E.nz.proveWfPk _ _ _ _ _ _ (Option.join_eq_some_iff.1 h), c.2⟩

end Env
variable (E : Env)

theorem prove_key_spec (σ) (d : keygen.Draw) (w : Slice U64) {A}
    (hd : E.DrawRep d (rhoOf E.C (digestV σ)) A (E.coinsOf (digestV σ)))
    (hw : wordsV w.val = E.C.bodyWords (E.pkOf (digestV σ) A)) :
    keygen.prove_key E.cx σ d w ⦃ r => (∀ pf ∈ r, pf.length ≤ 2 ^ 20) ∧
      r.map (fun pf => wordsV pf.val) = (E.proofOf (digestV σ) A).map E.nz.encPk ⦄ := by
  have n := E.wf.num
  have sm : SmallKey (E.coinsOf (digestV σ)) := smallKey_keyCoins _
  unfold keygen.prove_key
  step with k2_spec E d hd sm as ⟨b, hb⟩
  split
  · rename_i h1
    have ok : Sample.gaussOk (Sample.steps E.cx.s.pk.lad_g) E.cx.s.pk.jg.val = true := by
      have := n.samplers
      simp only [Sample.samplersOk, Bool.and_eq_true] at this
      tauto
    step with gaussians_spec E.wf _ _ σ _ _ n.ladG.1 ok as ⟨v, v1, v2, v3⟩
    step with vfrom_i64_spec E.wf.rg.zq as ⟨y, y1, y2, y3⟩
    step with cut_key_spec E.wf d.a.deref d.body (K := ⟨(E.pkOf (digestV σ) A).mat, A⟩)
      (by rw [deref_val]; exact hd.a) hd.body.b hd.body.u hd.body.v as ⟨st, hst⟩
    have hN : 0 < E.P.N := Nat.pos_of_ne_zero (NeZero.ne _)
    have dg := n.deg
    step as ⟨i1, hi1⟩
    have ei : i1.val = (witList (E.coinsOf (digestV σ)).wit).length := by
      rw [hi1, dg]
      have := hd.wit.len
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]
      rw [this, Nat.mul_div_cancel _ hN]
    step with pcut_spec E.wf d.wit.deref i1 E.cx.s.deg ei dg (by rw [deref_val]; exact hd.wit) as ⟨xs, hxs⟩
    have gx : (tags.X_GUARD).val = 0x13 := by unfold tags.X_GUARD; rfl
    rw [gx, n.ladG.2, n.jg] at v2
    have lv : v.val.length = E.C.Jg := by rw [← n.jg]; exact v1
    have my : ModList E.P.q y.deref.val (v.val.map (·.val)) := by
      rw [deref_val]
      simp only [Slice.length, deref_val] at y1 y3
      refine key_modList y2 (List.ext_getElem (by simpa using y1) fun i h1 h2 => ?_)
      have hi : i < v.val.length := by simpa using h2
      have := y3 i hi
      simp only [List.getElem_map]
      rw [vw_get, this, getElem!_pos v.val i hi]
    refine key_h0_spec E.wf w _ _ (E.pkOf (digestV σ) A) hw fun h0 e => ?_
    apply WP.spec_mono (E.nz.pk_prove st _ A _ xs.deref y.deref h0 σ _ hst e sm.wit
      (by rw [deref_val]; exact hxs) my (by simpa using lv))
    rintro r ⟨r1, r2⟩
    refine ⟨r1, r2.trans ?_⟩
    rw [v2, Env.proofOf]
    by_cases c : E.N.cert (E.coinsOf (digestV σ)).wit
    · rw [if_pos c, if_pos ⟨c, hb.1 h1⟩]; rfl
    · rw [if_neg c, if_neg fun h => c h.1]; rfl
  · rename_i h1
    simp only [WP.spec_ok]
    rw [Env.proofOf, if_neg fun h => h1 (hb.2 h.2)]
    simp

/-- The encodings of a key made in attempt `a`. -/
def KeyBytes (seed : Digest) (a : ℕ) (b : alloc.vec.Vec U8 × alloc.vec.Vec U8) (k : E.S.ServerKey) :
    Prop :=
  E.nz.wfPk k.π ∧ bytesV b.1.val = E.pkBytes k.pk k.π ∧ bytesV b.2.val = E.skBytes seed a k

theorem key_attempt_spec (seed) (a : U32) :
    keygen.attempt E.cx seed a ⦃ r => match E.keyOf (E.sigmaOf (digestV seed) a.val) with
      | some k => ∃ x, r = some x ∧ KeyBytes E (digestV seed) a.val x k
      | none => r = none ⦄ := by
  unfold keygen.attempt
  step with attempt_seed_spec E.wf as ⟨σ, hσ⟩
  rw [show E.sigmaOf (digestV seed) a.val = digestV σ from hσ.symm, Env.keyOf]
  step with draw_spec E as ⟨o, ho⟩
  cases eA : expandA E.C (rhoOf E.C (digestV σ)) with
  | none => rw [eA] at ho; subst ho; simp
  | some A =>
    rw [eA] at ho
    obtain ⟨d, rfl, hd⟩ := ho
    have hb := bodyLen_le E.wf
    step with put_body_spec E d.body hd.body as ⟨w, hw⟩
    have lw : w.val.length = bodyLen E.C := by rw [← length_wordsV, hw, length_bodyWords]
    step with prove_key_spec E σ d w.deref hd (by rw [deref_val]; exact hw) as ⟨o1, l1, h1⟩
    rw [Option.bind_some]
    cases o1 with
    | none =>
      have : E.proofOf (digestV σ) A = none := by simpa using h1.symm
      rw [this]; exact (WP.spec_ok _).2 rfl
    | some pf =>
      have lp := l1 pf rfl
      obtain ⟨π, eπ, hπ⟩ := Option.map_eq_some_iff.1 h1.symm
      dsimp only at hπ
      rw [eπ]
      step with header_spec E.wf as ⟨h, hh⟩
      have lh : h.val.length = 2 := by rw [← length_bytesV, hh]; rfl
      have lw' : w.deref.length = bodyLen E.C := by rw [Slice.length, deref_val, lw]
      have lp' : pf.deref.length ≤ 2 ^ 20 := by rw [Slice.length, deref_val]; exact lp
      step with words_to_bytes_spec' as ⟨p1, hp1⟩
      rw [deref_val, hw] at hp1
      have lp1 : p1.val.length = 2 + 8 * bodyLen E.C := by
        rw [← length_bytesV, hp1, List.length_append, key_length_bytes, length_bodyWords, length_bytesV, lh]
      step with words_to_bytes_spec' as ⟨p2, hp2⟩
      simp only [lift, bind_tc_ok]
      have l6 : ∀ x : Array U64 num(digestWords)#usize, x.to_slice.length = num(digestWords) := fun x => by simp [Slice.length]
      have ls := l6 seed
      step with words_to_bytes_spec' as ⟨s1, hs1⟩
      rw [key_slice_val, wordsV_digest] at hs1
      have ls1 : s1.val.length = num(digestBytes + 2) := by
        rw [← length_bytesV, hs1, List.length_append, key_length_bytes, length_bytesV, lh]; simp
      step as ⟨s2, hs2⟩
      have ls2 : s2.val.length = num(digestBytes + 3) := by rw [hs2]; simp [ls1]
      step with proof_digest_spec E.wf as ⟨dp, hdp⟩
      have ld := l6 dp
      step with words_to_bytes_spec' as ⟨s3, hs3⟩
      rw [key_slice_val, wordsV_digest] at hs3
      have ls3 : s3.val.length = num(2 * digestBytes + 3) := by
        rw [← length_bytesV, hs3, List.length_append, key_length_bytes, length_bytesV, ls2]; simp
      step with key_id_spec E.wf as ⟨kid, hk⟩
      have lk := l6 kid
      step with words_to_bytes_spec' as ⟨s4, hs4⟩
      rw [key_slice_val, wordsV_digest] at hs4
      rw [deref_val, ← hπ] at hdp hp2
      rw [deref_val, hw, hdp] at hk
      refine ⟨_, rfl, (E.wf_proofOf eπ).1, ?_, ?_⟩
      · rw [hp2, hp1, hh]; simp [Env.pkBytes, Consts.encPk, bytes, Env.pkOf, Env.coinsOf]
      · have ec : (UScalar.cast .U8 a).bv = BitVec.ofNat 8 a.val := by
          apply BitVec.eq_of_toNat_eq; simp
        have : bytesV s2.val = bytesV s1.val ++ [BitVec.ofNat 8 a.val] := by
          rw [hs2, ← ec]; simp [bytesV]
        rw [hs4, hs3, this, hs1, hh, hk, hdp]; rfl

theorem val_keyStep (seed : Digest) (a) :
    (Option.map (a, ·) <$> E.Z.keyAttempt (keyTapeOf E.H seed a)).val (induced E.H) =
      some ((E.keyOf (E.sigmaOf seed a)).map (a, ·)) := by
  rw [Comp.val_map, E.val_attempt]; rfl

theorem generate_spec : E.GenerateSpec := by
  intro seed
  have kt : E.S.P.keyTries = 256 := E.wf.num.tries.2
  have mx : params.MAX_KEYGEN_ATTEMPTS.val = 256 := by unfold params.MAX_KEYGEN_ATTEMPTS; rfl
  unfold keygen.generate keygen.generate_loop Computes
  rw [show (E.Z.keyGen (digestV seed)).val E.H = _ from val_keyGen (Z := E.Z) E.H (digestV seed)]
  set c := fun a => Option.map (a, ·) <$> E.Z.keyAttempt (keyTapeOf E.H (digestV seed) a) with hc
  apply loop.spec_decr_nat (fun (p : _ × U32) => 256 - p.2.val)
    (fun p => p.2.val ≤ 256 ∧
      ((p.1 = .Err .KeyGen ∧ (firstSome c (List.finRange _)).val (induced E.H) =
        (firstSome c ((List.finRange _).drop p.2.val)).val (induced E.H)) ∨
      (p.2.val = 256 ∧ ∃ o, (firstSome c (List.finRange _)).val (induced E.H) = some o ∧
        Matches (fun b k => KeyBytes E (digestV seed) k.1 b k.2) p.1 o)))
  · rintro ⟨r, a⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold keygen.generate_loop.body
    split
    · rename_i hlt
      have ha : a.val < 256 := by scalar_tac
      obtain ⟨rfl, h3⟩ := h2.resolve_right fun h => by omega
      clear h2; have h2 := h3; clear h3
      have ha' : a.val < (List.finRange E.S.P.keyTries).length := by simp; omega
      rw [List.drop_eq_getElem_cons ha', List.getElem_finRange] at h2
      have hv := val_keyStep E (digestV seed) ⟨a.val, by omega⟩
      step with key_attempt_spec E as ⟨o, ho⟩
      dsimp only at hv
      cases ek : E.keyOf (E.sigmaOf (digestV seed) a.val) with
      | none =>
        rw [ek] at ho hv; subst ho
        step as ⟨a1, ha1⟩
        refine ⟨by omega, .inl ?_, by omega⟩
        rw [h2, ha1]; exact val_firstSome_none hv
      | some k =>
        rw [ek] at ho hv
        obtain ⟨x, rfl, hx⟩ := ho
        simp only [WP.spec_ok]
        exact ⟨by omega, .inr ⟨mx, _, h2.trans (val_firstSome_some hv), hx⟩, by omega⟩
    · rename_i hlt
      have ha : a.val = 256 := by scalar_tac
      simp only [WP.spec_ok]
      rcases h2 with ⟨rfl, h2⟩ | ⟨-, h2⟩
      · rw [List.drop_of_length_le (by simp; omega)] at h2
        exact ⟨none, h2, trivial⟩
      · exact h2
  · exact ⟨by simp, .inl ⟨rfl, rfl⟩⟩

theorem keyOf_of_keyGen {seed : Digest} {a k} (h : (E.Z.keyGen seed).val E.H = some (some (a, k))) :
    E.keyOf (E.sigmaOf seed a) = some k := by
  obtain ⟨t, -, h⟩ := mem_of_val_firstSome ((val_keyGen (Z := E.Z) E.H seed).symm.trans h)
  obtain ⟨k', e, h⟩ := Option.map_eq_some_iff.1 (Option.some.inj ((val_keyStep E seed t).symm.trans h))
  cases h; exact e

/-- `r` holds the `digestWords` words of `s`. -/
def SixWords (s : Slice U8) (r : Option (alloc.vec.Vec U64)) : Prop :=
  ∃ w, r = some w ∧ w.val.length = num(digestWords) ∧ bytes (wordsV w.val) = bytesV s.val

theorem read_digest (s : Slice U8) (hs : s.length = num(digestBytes)) :
    pack.bytes_to_words s ⦃ r => SixWords s r ⦄ := by
  have e := Pack.bytes_to_words_spec s
  obtain ⟨r, er, h⟩ := WP.spec_imp_exists e
  obtain ⟨r', er', h', -⟩ := WP.spec_imp_exists (bytes_to_words_spec' s)
  obtain rfl : r = r' := by rw [er] at er'; simpa using er'
  rw [er, WP.spec_ok]
  cases r with
  | none => simp [bytesToWords, Slice.length] at h hs; omega
  | some w =>
    have := h' w rfl
    refine ⟨w, rfl, ?_, this⟩
    have l := congrArg List.length this
    rw [key_length_bytes, length_wordsV, length_bytesV] at l
    simp only [Slice.length] at hs; omega

theorem digest_at6 (w : alloc.vec.Vec U64) (s : List U8) (hl : w.val.length = num(digestWords))
    (e : bytes (wordsV w.val) = bytesV s) :
    wire.digest_at w.deref ⦃ d => encD (digestV d) = bytesV s ⦄ := by
  apply WP.spec_mono (digest_at_spec _ (by rw [Slice.length, deref_val, hl]))
  intro d hd
  rw [deref_val, List.take_of_length_le (by rw [length_wordsV, hl])] at hd
  rw [encD, hd, e]

theorem key_encD_inj {a b : Digest} (e : encD a = encD b) : a = b :=
  List.ofFn_injective (bytes_inj e)

theorem split_sk (b : List U8) (h : b.length = num(3 * digestBytes + 3)) :
    bytesV b = (bytesV b).take 2 ++ bytesV (b.slice 2 num(digestBytes + 2)) ++ [(b[num(digestBytes + 2)]).bv] ++ bytesV (b.slice num(digestBytes + 3) num(2 * digestBytes + 3)) ++
      bytesV (b.slice num(2 * digestBytes + 3) num(3 * digestBytes + 3)) := by
  have e1 : b = b.take 2 ++ b.slice 2 num(digestBytes + 2) ++ [b[num(digestBytes + 2)]] ++ b.slice num(digestBytes + 3) num(2 * digestBytes + 3) ++ b.slice num(2 * digestBytes + 3) num(3 * digestBytes + 3) := by
    apply List.ext_getElem (by simp [List.slice, h])
    intro i h1 h2
    simp only [List.slice, List.getElem_append, List.length_append, List.length_take,
      List.length_drop, h, List.getElem_take, List.getElem_drop, List.length_singleton,
      List.getElem_singleton]
    split_ifs <;> congr 1 <;> omega
  conv_lhs => rw [e1]
  simp [bytesV, List.map_take]

/-- `b` holds a seed, an attempt that gives `k` with (K2), a digest and the id of `k` under it. -/
def SkForm (b : List Byte) (k : E.S.ServerKey) : Prop := ∃ seed a d, a < 256 ∧ b = E.C.encSk seed a d k.kid ∧
  expandA E.C (rhoOf E.C (E.sigmaOf seed a)) = some k.A ∧ (E.coinsOf (E.sigmaOf seed a)).K2 ∧
  k = ⟨E.pkOf (E.sigmaOf seed a) k.A, k.π, E.kidOf (E.pkOf (E.sigmaOf seed a) k.A) d, k.A, E.coinsOf (E.sigmaOf seed a)⟩

theorem load_sk_form (b : Slice U8) : server.load_sk E.cx b ⦃ r =>
    (∀ srv, r = .Ok srv → ∃ k, E.ServerRep srv k ∧ k.coins.K2 ∧ k.pk.mat = k.coins.pub k.A ∧
      E.SkEncodes (bytesV b.val) k) ∧ ∀ k, SkForm E (bytesV b.val) k → ∃ srv, r = .Ok srv ∧ E.ServerRep srv k ⦄ := by
  have lsk : ∀ seed a d kid, (E.C.encSk seed a d kid).length = num(3 * digestBytes + 3) := fun seed a d kid => by
    simp [Consts.encSk, Consts.header, length_encD d, length_encD seed, length_encD kid]
  unfold server.load_sk params.SK_BYTES params.DIGEST_BYTES
  dsimp only
  split
  · rename_i h1
    simp only [WP.spec_ok]
    refine ⟨fun _ h => (nomatch h), ?_⟩
    rintro k ⟨seed, a, d, -, e, -⟩
    have := (congrArg List.length e).trans (lsk seed a d _)
    rw [length_bytesV] at this
    exfalso; scalar_tac
  rename_i h1
  have hl : b.val.length = num(3 * digestBytes + 3) := by scalar_tac
  step with header_ok_spec E.wf as ⟨o, ho⟩
  split
  swap
  · rename_i h2
    simp only [WP.spec_ok]
    refine ⟨fun _ h => (nomatch h), fun k ⟨seed, a, d, _, e, _⟩ => absurd (ho.2 ?_) h2⟩
    rw [e]; simp [Consts.encSk, Consts.header]
  rename_i h2
  rw [add_lit num(digestBytes + 2)#usize (by simp), bind_tc_ok, sub_lit num(2 * digestBytes + 3)#usize (by simp), bind_tc_ok]
  step as ⟨s, hs, ls⟩
  step with read_digest s (by simpa using ls) as ⟨o1, six1⟩
  obtain ⟨w1, rfl, lw1, hw1⟩ := six1
  dsimp only
  rw [add_lit num(digestBytes + 3)#usize (by simp), bind_tc_ok]
  step as ⟨s1, hs1, ls1⟩
  step with read_digest s1 (by simpa using ls1) as ⟨o2, six2⟩
  obtain ⟨w2, rfl, lw2, hw2⟩ := six2
  step as ⟨s2, hs2, ls2⟩
  step with read_digest s2 (by simpa using ls2) as ⟨o3, six3⟩
  obtain ⟨w3, rfl, lw3, hw3⟩ := six3
  step with digest_at6 w1 _ lw1 hw1 as ⟨sd, hsd⟩
  step as ⟨i1, hi1⟩
  simp only [lift, bind_tc_ok]
  step with attempt_seed_spec E.wf as ⟨σ, hσ⟩
  have eσ : digestV σ = E.sigmaOf (digestV sd) i1.val := by rw [hσ]; simp [Env.sigmaOf]
  have sp := split_sk b.val hl
  rw [ho.1 h2, ← show s.val = b.val.slice 2 num(digestBytes + 2) from hs, ← show s1.val = b.val.slice num(digestBytes + 3) num(2 * digestBytes + 3) from hs1,
    ← show s2.val = b.val.slice num(2 * digestBytes + 3) num(3 * digestBytes + 3) from hs2, ← show i1 = b.val[num(digestBytes + 2)] from hi1, ← hsd] at sp
  have key : ∀ k, SkForm E (bytesV b.val) k → ∃ d, expandA E.C (rhoOf E.C (digestV σ)) = some k.A ∧
      (E.coinsOf (digestV σ)).K2 ∧ bytesV s1.val = encD d ∧ bytesV s2.val = encD k.kid ∧
      k = ⟨E.pkOf (digestV σ) k.A, k.π, E.kidOf (E.pkOf (digestV σ) k.A) d, k.A, E.coinsOf (digestV σ)⟩ := by
    rintro k ⟨seed, a, d, ha, e, hA, h2, hk⟩
    have e' := sp.symm.trans e
    have l2 : (bytesV s2.val).length = num(digestBytes) := by rw [length_bytesV]; simpa using ls2
    have l1 : (bytesV s1.val).length = num(digestBytes) := by rw [length_bytesV]; simpa using ls1
    obtain ⟨e', c3⟩ := List.append_inj' e' (by rw [l2]; exact (length_encD _).symm)
    obtain ⟨e', c2⟩ := List.append_inj' e' (by rw [l1, length_encD])
    obtain ⟨e', c1⟩ := List.append_inj' e' rfl
    obtain rfl := key_encD_inj (List.append_cancel_left e')
    have : i1.val = a := by
      have := congrArg BitVec.toNat (List.singleton_injective c1)
      simpa [Nat.mod_eq_of_lt ha] using this
    rw [eσ, this]
    exact ⟨d, hA, h2, c2, c3, hk⟩
  step with draw_spec E as ⟨od, hd⟩
  cases eA : expandA E.C (rhoOf E.C (digestV σ)) with
  | none =>
    rw [eA] at hd; subst hd
    simp only [WP.spec_ok]
    refine ⟨fun _ h => (nomatch h), fun k f => ?_⟩
    obtain ⟨_, this, -⟩ := key k f
    rw [eA] at this; cases this
  | some A =>
    rw [eA] at hd
    obtain ⟨d, rfl, hd⟩ := hd
    have key' : ∀ k, SkForm E (bytesV b.val) k → ∃ π dp, (E.coinsOf (digestV σ)).K2 ∧
        k = ⟨E.pkOf (digestV σ) A, π, E.kidOf (E.pkOf (digestV σ) A) dp, A, E.coinsOf (digestV σ)⟩ ∧
        bytesV s1.val = encD dp ∧ bytesV s2.val = encD (E.kidOf (E.pkOf (digestV σ) A) dp) := by
      intro k f
      obtain ⟨dp, k1, k2, k3, k4, k5⟩ := key k f
      obtain rfl := Option.some.inj (eA.symm.trans k1)
      exact ⟨k.π, dp, k2, k5, k3, k4.trans (congrArg (fun x => encD x.kid) k5)⟩
    step with put_body_spec E d.body hd.body as ⟨w, hw⟩
    step with digest_at6 w2 _ lw2 hw2 as ⟨dp, hdp⟩
    step with key_id_spec E.wf as ⟨kid, hk⟩
    have ek : digestV kid = E.kidOf (E.pkOf (digestV σ) A) (digestV dp) := by
      rw [hk, deref_val, hw]; rfl
    step with digest_at6 w3 _ lw3 hw3 as ⟨kd, hkd⟩
    step with digest_eq_spec as ⟨b1, hb1⟩
    split
    swap
    · rename_i h3
      simp only [WP.spec_ok]
      refine ⟨fun _ h => (nomatch h), fun k f => absurd (hb1.2 ?_) h3⟩
      obtain ⟨π, _, -, -, c1, c2⟩ := key' k f
      rw [ek, key_encD_inj (hdp.trans c1), key_encD_inj (hkd.trans c2)]
    rename_i h3
    step with k2_spec E d hd (smallKey_keyCoins _) as ⟨b2, hb2⟩
    split
    swap
    · rename_i h4
      simp only [WP.spec_ok]
      refine ⟨fun _ h => (nomatch h), fun k f => absurd (hb2.2 ?_) h4⟩
      obtain ⟨π, _, c, -⟩ := key' k f
      exact c
    rename_i h4
    step with expand_key_spec E kid d.a d.body hd.a hd.body as ⟨k, hk'⟩
    have rep : ∀ π, E.ServerRep ⟨k, d.st, ⟨kid, d.k⟩⟩
        ⟨E.pkOf (digestV σ) A, π, digestV kid, A, E.coinsOf (digestV σ)⟩ :=
      fun π => ⟨hk', hd.st, rfl, hd.k⟩
    refine ⟨?_, fun k f => ⟨_, rfl, ?_⟩⟩
    · rintro _ ⟨⟩
      obtain ⟨π⟩ := E.nz.nePk
      have ha : i1.val < E.S.P.keyTries := by
        have : E.S.P.keyTries = 256 := E.wf.num.tries.2
        scalar_tac
      have es : E.H (.inr (.kseed ⟨i1.val, ha⟩ (digestV sd))) = digestV σ :=
        (E.eqs.kseed _ _).trans eσ.symm
      refine ⟨_, rep π, hb2.1 h4, rfl, digestV sd, ⟨i1.val, ha⟩, digestV dp, ?_, ?_, ?_,
        (E.toA_eq _).trans eA, ek⟩
      · rw [sp, ← hdp, ← hkd, ← hb1.1 h3]
        simp [Consts.encSk]
      · rw [es]; exact (congrArg E.Z.rho (E.eqs.ktape (digestV σ))).symm
      · rw [es]; exact (congrArg E.Z.keyCoins (E.eqs.ktape (digestV σ))).symm
    · obtain ⟨π, _, -, rfl, c1, -⟩ := key' k f
      rw [← key_encD_inj (hdp.trans c1), ← ek]
      exact rep π

theorem load_sk_spec : E.LoadSkSpec := fun b => WP.spec_mono (load_sk_form E b) fun r ⟨h1, h2⟩ => by
  have tries : E.S.P.keyTries = 256 := E.wf.num.tries.2
  refine ⟨h1, fun seed a k hg e => h2 k ⟨seed, a, _, tries ▸ a.2, e, ?_⟩,
    fun k k2 mat ⟨seed, a, d, e, hs, hc, hA, hk⟩ => h2 k ⟨seed, a, d, tries ▸ a.2, e, ?_⟩⟩
  · obtain ⟨A, eA, h⟩ := Option.bind_eq_some_iff.1 (keyOf_of_keyGen E hg)
    obtain ⟨π, e1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨eA, (E.wf_proofOf e1).2, rfl⟩
  · rw [show E.H (.inr (.kseed a seed)) = E.sigmaOf seed a from E.eqs.kseed _ _] at hs hc
    generalize E.sigmaOf seed a = σ at hs hc ⊢
    replace hs : k.pk.seed = rhoOf E.C σ := hs.trans (congrArg E.Z.rho (E.eqs.ktape σ))
    replace hc : k.coins = E.coinsOf σ := 
      hc.trans ((congrArg E.Z.keyCoins (E.eqs.ktape σ)).trans (by unfold Env.coinsOf; rfl))
    have hp : k.pk = E.pkOf σ k.A := by unfold Env.pkOf; rw [← hs, ← hc]; exact congrArg (PubKey.mk _) mat
    exact ⟨hs ▸ (E.toA_eq _).symm.trans hA, hc ▸ k2, by rw [← hp, ← hk, ← hc]⟩

end Sylvanite.Impl
