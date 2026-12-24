import Meta.Num
import Sylvanite.Proof.Leak.Code.KeysDraw
import Sylvanite.Proof.Leak.Code.Wire
import Sylvanite.Proof.Impl.ProtoEval
import Sylvanite.Proof.Math.Leak.Results
/-! What generating and loading keys declassify. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Params Hash Words Classical Seeding
open Leak (upTo firstL)
open Leak.Of.sylvanite_core
variable (E : Env) (L : E.N.Shows)

/-- What the test (K2) and the prover show. -/
noncomputable def proveShown (σ : Digest) (A : E.P.MatA) : Words :=
  let c := E.coinsOf σ
  let s := (E.C.strm hashFn 0x87 σ 0).word
  bit (¬ c.K2) ++ if c.K2 then L.coinsPk s ++ (E.N.coinsPk.run s).1.elim [] fun r =>
    bit (E.N.cert c.wit) ++ if E.N.cert c.wit then wordsOf (fun q => E.H (.inl (.inr (.inr q))))
      (L.provePk (E.pkOf σ A) A c.wit (E.N.pkMask (E.C.gaussL E.C.ladG E.C.Jg (E.C.strm hashFn 0x13 σ 0))) r)
    else [] else []

noncomputable def attemptShown (σ : Digest) : Words :=
  drawShown E σ ++ (expandA E.C (rhoOf E.C σ)).elim [] (proveShown E L σ)

variable {L}

theorem prove_key_dec (hz : NizkShows E.nz L) (σ) (d : keygen.Draw) (w : Slice U64) {A}
    (hd : E.DrawRep d (rhoOf E.C (digestV σ)) A (E.coinsOf (digestV σ)))
    (hw : wordsV w.val = E.C.bodyWords (E.pkOf (digestV σ) A)) :
    keygen.prove_key.dec E.cx σ d w ⦃ r => r = proveShown E L (digestV σ) A ⦄ := by
  have n := E.wf.num
  have sm : SmallKey (E.coinsOf (digestV σ)) := smallKey_keyCoins _
  unfold keygen.prove_key.dec proveShown
  step with k2_dec E d hd sm as ⟨d1, hd1⟩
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
    obtain ⟨r, e1, hr⟩ := WP.spec_imp_exists (hz.pk_prove st _ A _ xs.deref y.deref h0 σ _ hst e sm.wit
      (by rw [deref_val]; exact hxs) my (by simpa using lv))
    obtain ⟨pp, e2, e3⟩ := Leak.bind_eq_ok e1
    simp only [e2, e3, bind_tc_ok, WP.spec_ok]
    rw [hd1, hr, v2, if_pos (hb.1 h1)]; rfl
  · rename_i h1
    simp only [WP.spec_ok]
    rw [hd1, if_neg fun h => h1 (hb.2 h), List.append_nil]

theorem key_attempt_dec (hz : NizkShows E.nz L) (seed) (a : U32) :
    keygen.attempt.dec E.cx seed a ⦃ r => r = attemptShown E L (E.sigmaOf (digestV seed) a.val) ⦄ := by
  unfold keygen.attempt.dec
  step with attempt_seed_spec E.wf as ⟨σ, hσ⟩
  rw [show E.sigmaOf (digestV seed) a.val = digestV σ from hσ.symm, attemptShown]
  step with draw_dec E as ⟨d0, hd0⟩
  step with draw_spec E as ⟨o, ho⟩
  cases eA : expandA E.C (rhoOf E.C (digestV σ)) with
  | none => rw [eA] at ho; subst ho; simp [hd0]
  | some A =>
    rw [eA] at ho
    obtain ⟨d, rfl, hd⟩ := ho
    step with put_body_spec E d.body hd.body as ⟨w, hw⟩
    step with prove_key_dec E hz σ d w.deref hd (by rw [deref_val]; exact hw) as ⟨d2, h2⟩
    rw [hd0, h2]; rfl

theorem val_attemptL (hL : L.Ok) (seed : Digest) (a) :
    (Leak.keyAttempt L (keyTapeOf E.H seed a)).val (induced E.H) =
      some (attemptShown E L (E.sigmaOf seed a), E.keyOf (E.sigmaOf seed a)) := by
  have h2 := E.val_attempt seed a
  erw [← Leak.snd_keyAttempt hL, Comp.val_map] at h2
  suffices ((Leak.keyAttempt L (keyTapeOf E.H seed a)).val (induced E.H)).map Prod.fst =
      some (attemptShown E L (E.sigmaOf seed a)) by
    generalize Comp.val _ _ = o at h2 this
    rcases o with _ | ⟨l, k⟩
    · cases this
    · cases this; cases h2; rfl
  clear h2
  have e : keyTapeOf E.H seed a =
      (rhoOf E.C (E.sigmaOf seed a), E.C.keyTape hashFn (E.sigmaOf seed a)) := by
    refine (E.eqs.ktape _).trans ?_
    rw [E.eqs.kseed a seed |>.trans (rfl : _ = E.sigmaOf seed a)]; rfl
  rw [e]
  generalize E.sigmaOf seed a = σ
  have er : induced E.H (.inl (.expA (rhoOf E.C σ))) = E.raw (rhoOf E.C σ) := E.eqs.expA _
  have eA' : E.C.toA (E.raw (rhoOf E.C σ)) = expandA E.C (rhoOf E.C σ) := rfl
  simp only [Leak.keyAttempt, Comp.val_bind, Suite.val_hash, er, attemptShown, drawShown]
  erw [Option.bind_some]
  rw [eA']
  cases expandA E.C (rhoOf E.C σ) with
  | none => simp
  | some A =>
    simp only [Option.elim_some, proveShown, Env.coinsOf]
    by_cases k : (E.C.keyCoins (E.C.keyTape hashFn σ)).K2
    swap
    · simp [k]
    rw [if_neg (not_not.2 k)]; erw [if_pos k]
    have ep : (E.C.seeding E.N).keyProver (rhoOf E.C σ, E.C.keyTape hashFn σ) =
      (E.N.coinsPk.run (E.C.strm hashFn 0x87 σ 0).word).1 := rfl
    rw [ep]
    cases (E.N.coinsPk.run (E.C.strm hashFn 0x87 σ 0).word).1 with
    | none => simp; rfl
    | some r =>
      simp only [Option.elim_some]
      by_cases c : E.N.cert (E.C.keyCoins (E.C.keyTape hashFn σ)).wit
      swap
      · simp [c]; rfl
      rw [if_neg (not_not.2 c)]; erw [if_pos c]
      have dt := E.nz.detPk (E.pkOf σ A) A (E.coinsOf σ).wit
        (E.N.pkMask (E.C.gaussL E.C.ladG E.C.Jg (E.C.strm hashFn 0x13 σ 0))) r
      erw [← hL.pk, Comp.val_map, Option.isSome_map] at dt
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 dt
      erw [Comp.val_bind, Suite.val_liftPk, ho, wordsOf, ho]
      rcases o with ⟨l, _ | π⟩ <;> simp only [List.append_assoc] <;> rfl

theorem val_keyTapes {S : Suite} {Z : Seeding S} (H : ∀ q, Z.R q) (seed : Z.Sd) :
    (Z.keyTapes seed).val H = some (keyTapeOf H seed) := by
  rw [keyTapes, Comp.val_bind, Suite.val_forFin fun a => val_extra H (.kseed a seed), Option.bind_some]
  exact Suite.val_forFin fun _ => rfl

theorem val_firstL_key {Q : Type} {R : Q → Type} {T α : Type} {H : ∀ q, R q} {c : T → Comp Q R (Words × Option α)}
    {f : T → Words} {g : T → Option α} (h : ∀ t, (c t).val H = some (f t, g t)) (ts : List T) :
    ∃ o, (firstL c ts).val H = some o ∧ o.1.2 = upTo f (fun t => (g t).isSome) ts := by
  induction ts with
  | nil => exact ⟨_, rfl, rfl⟩
  | cons t ts ih =>
    obtain ⟨o, e, ho⟩ := ih
    rw [firstL, Comp.val_bind, h, upTo]
    cases g t with
    | none => exact ⟨_, by simp only [Option.bind_some, Comp.val_map, e]; rfl, by simp [ho]⟩
    | some a => exact ⟨_, rfl, by simp⟩

theorem generateShows (hz : NizkShows E.nz L) (hL : L.Ok) : GenerateShows E L := by
  intro seed
  have kt : E.P.keyTries = 256 := E.wf.num.tries.2
  have mx : params.MAX_KEYGEN_ATTEMPTS.val = 256 := by unfold params.MAX_KEYGEN_ATTEMPTS; rfl
  let f := fun a : ℕ => attemptShown E L (E.sigmaOf (digestV seed) a)
  let bad := fun a : ℕ => (E.keyOf (E.sigmaOf (digestV seed) a)).isSome = true
  obtain ⟨o, e, ho⟩ := val_firstL_key (H := induced E.H)
    (c := fun a => Prod.map id (Option.map (a, ·)) <$> Leak.keyAttempt L (keyTapeOf E.H (digestV seed) a))
    (f := fun a => f a.val) (g := fun a => (E.keyOf (E.sigmaOf (digestV seed) a.val)).map (a, ·))
    (fun a => by rw [Comp.val_map]; erw [val_attemptL E hL]; rfl) (List.finRange _)
  simp only [Option.isSome_map] at ho
  rw [upTo_comp Fin.val f bad, List.map_coe_finRange_eq_range] at ho
  suffices keygen.generate.dec E.cx seed ⦃ d => d = upTo f bad ((List.range 256).drop 0) ⦄ from
    WP.spec_mono this fun d hd => ⟨o, by
      erw [Leak.keyGen, Comp.val_bind, val_keyTapes (Z := E.Z), Option.bind_some, Leak.keyGenOn, val_lift]; exact e,
      by rw [hd, ho]; erw [kt]; rfl⟩
  unfold keygen.generate.dec keygen.generate_loop.dec
  apply Leak.Dec.loop_spec (fun (p : _ × U32) => 256 - p.2.val) (fun p => p.2.val ≤ 256)
    (fun p => upTo f bad ((List.range 256).drop p.2.val))
  · rintro ⟨r, a⟩ h1
    dsimp only at h1 ⊢
    unfold keygen.generate_loop.body.dec keygen.generate_loop.body
    split
    · have ha : a.val < 256 := by scalar_tac
      apply WP.spec_mono (key_attempt_dec E hz seed a)
      rintro _ rfl
      rw [List.drop_eq_getElem_cons (by simpa using ha), List.getElem_range, upTo]
      step with key_attempt_spec E as ⟨o, ho⟩
      cases ek : E.keyOf (E.sigmaOf (digestV seed) a.val) with
      | none =>
        rw [ek] at ho; subst ho
        step as ⟨a1, ha1⟩
        exact ⟨by omega, by omega, by rw [if_neg (by simp [bad, ek]), ha1]⟩
      | some k =>
        rw [ek] at ho
        obtain ⟨x, rfl, -⟩ := ho
        simp only [WP.spec_ok]
        exact ⟨by omega, by omega, by
          rw [if_pos (by simp [bad, ek]), mx, List.drop_of_length_le (by simp)]; rfl⟩
    · simp only [WP.spec_ok]
      rw [List.drop_of_length_le (by simp; scalar_tac)]; rfl
  · simp

omit L in
theorem loadSkShows : LoadSkShows E := by
  intro b seed a k hg e
  have hl : b.val.length = num(3 * digestBytes + 3) := by
    have := length_encD k.kid
    rw [← length_bytesV, e]
    simp [Env.skBytes, Consts.encSk, Consts.header, length_encD (E.dProof k.π), length_encD seed, this]
  have hh : (bytesV b.val).take 2 = E.C.header := by rw [e]; simp [Env.skBytes, Consts.encSk, Consts.header]
  unfold server.load_sk.dec params.SK_BYTES params.DIGEST_BYTES
  dsimp only
  rw [if_neg (by scalar_tac)]
  step with header_ok_dec E.wf as ⟨d0, hd0⟩
  rw [if_neg (by scalar_tac), bit, if_pos hh] at hd0
  step with header_ok_spec E.wf as ⟨o, ho⟩
  rw [if_pos (ho.2 hh)]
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
  simp only [Std.lift, bind_tc_ok]
  step with attempt_seed_spec E.wf as ⟨σ, hσ⟩
  have eσ : digestV σ = E.sigmaOf (digestV sd) i1.val := by rw [hσ]; simp [Env.sigmaOf]
  have sp := split_sk b.val hl
  rw [hh, ← show s.val = b.val.slice 2 num(digestBytes + 2) from hs, ← show s1.val = b.val.slice num(digestBytes + 3) num(2 * digestBytes + 3) from hs1,
    ← show s2.val = b.val.slice num(2 * digestBytes + 3) num(3 * digestBytes + 3) from hs2, ← show i1 = b.val[num(digestBytes + 2)] from hi1, ← hsd] at sp
  have e' := sp.symm.trans e
  have l2 : (bytesV s2.val).length = num(digestBytes) := by rw [length_bytesV]; simpa using ls2
  have l1 : (bytesV s1.val).length = num(digestBytes) := by rw [length_bytesV]; simpa using ls1
  obtain ⟨e', c3⟩ := List.append_inj' e' (by rw [l2]; exact (length_encD _).symm)
  obtain ⟨e', c2⟩ := List.append_inj' e' (by rw [l1, length_encD])
  obtain ⟨e', c1⟩ := List.append_inj' e' rfl
  obtain rfl := key_encD_inj (List.append_cancel_left e')
  have ha : a.val < 256 := E.wf.num.tries.2 ▸ a.2
  have : i1.val = a.val := by
    have := congrArg BitVec.toNat (List.singleton_injective c1)
    simpa [Nat.mod_eq_of_lt ha] using this
  have k1 : E.keyOf (digestV σ) = some k := by rw [eσ, this]; exact keyOf_of_keyGen E hg
  rw [Env.keyOf] at k1
  obtain ⟨A, eA, k1⟩ := Option.bind_eq_some_iff.1 k1
  obtain ⟨π, e1, rfl⟩ := Option.map_eq_some_iff.1 k1
  step with draw_dec E as ⟨d1, hd1⟩
  step with draw_spec E as ⟨od, hd⟩
  rw [eA] at hd
  obtain ⟨d, rfl, hd⟩ := hd
  step with put_body_spec E d.body hd.body as ⟨w, hw⟩
  step with digest_at6 w2 _ lw2 hw2 as ⟨dp, hdp⟩
  step with key_id_spec E.wf as ⟨kid, hk⟩
  have ek : digestV kid = E.kidOf (E.pkOf (digestV σ) A) (digestV dp) := by
    rw [hk, deref_val, hw]; rfl
  step with digest_at6 w3 _ lw3 hw3 as ⟨kd, hkd⟩
  have eq : digestV kid = digestV kd := by
    rw [ek, key_encD_inj (hdp.trans c2), key_encD_inj (hkd.trans c3)]
  step with digest_eq_dec as ⟨d3, hd3⟩
  step with digest_eq_spec as ⟨b1, hb1⟩
  rw [if_pos (hb1.2 eq)]
  step with k2_dec E d hd (smallKey_keyCoins _) as ⟨d4, hd4⟩
  have k2 : (E.C.keyCoins (E.C.keyTape hashFn (digestV σ))).K2 := (E.wf_proofOf e1).2
  rw [bit, if_neg (not_not.2 eq)] at hd3
  rw [bit, if_neg (not_not.2 k2)] at hd4
  rw [drawShown, eA, show E.raw _ = induced E.H (.inl (.expA (rhoOf E.C (digestV σ)))) from (E.eqs.expA _).symm] at hd1
  rw [hd0, hd1, hd3, hd4, val_lift]
  refine (Comp.val_map ..).trans ?_
  simp only [List.append_assoc]
  rfl

theorem elements_encFs {cx P C} (h : Ctx.WF cx (P := P) C) {n : ℕ} (x : Fin n → P.F) :
    Leak.elements P n (encFs x) = List.replicate n [0] := by
  have : ∀ l : List ℕ, ∀ big : ℕ → Prop, (∀ i ∈ l, ¬ big i) →
      upTo (fun i => bit (big i)) big l = List.replicate l.length [0] := fun l big hb => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [upTo, if_neg (hb a (by simp)), ih fun i hi => hb i (by simp [hi]), bit, if_neg (hb a (by simp))]; rfl
  rw [Leak.elements, this, List.length_range]
  intro i hi
  have e : bytesV ((encF (x ⟨i, by simpa using hi⟩)).map fun b => (⟨b⟩ : U8)) = encF (x ⟨i, by simpa using hi⟩) := by
    simp [bytesV, Function.comp_def]
  have := bytesVal_of_encF h.p_le e
  rw [encFs_chunk x ⟨i, by simpa using hi⟩, ← e, bytesV, List.map_map]
  exact not_le.2 (this ▸ ZMod.val_lt _ : bytesVal _ < _)

omit L in
theorem loadEkShows : LoadEkShows E := by
  intro b kid k e
  have h := E.wf
  have he := h.num.small.2.2.2.2.1
  have ht := h.num.tau
  have lb : b.val.length = num(2 + digestBytes) + num(fpBytes) * (E.P.e + 1) := by
    rw [← length_bytesV, e]
    simp only [Consts.encEk, List.length_append, length_header, length_encD, Impl.length_encFs]
  have hh : (bytesV b.val).take 2 = E.C.header := by rw [e]; simp [Consts.encEk, Consts.header]
  unfold server.load_ek.dec params.DIGEST_BYTES params.FP_BYTES
  step as ⟨o, ho⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  rw [if_neg (by scalar_tac)]
  step with header_ok_dec h as ⟨d0, hd0⟩
  rw [if_neg (by scalar_tac), bit, if_pos hh] at hd0
  step with header_ok_spec h as ⟨c, hc⟩
  rw [if_pos (hc.2 hh)]
  step as ⟨s, s1, s2⟩
  step with read_digest s (by scalar_tac) as ⟨o1, six⟩
  obtain ⟨w, rfl, -⟩ := six
  dsimp only
  step as ⟨s', t1, t2⟩
  have es' : bytesV s'.val = encFs k := by
    rw [show bytesV s'.val = (bytesV b.val).drop num(digestBytes + 2) by
      simp [t1, bytesV, List.slice, ho, List.map_take, List.map_drop, lb], e, Consts.encEk,
      List.drop_left' (by simp [length_header, length_encD])]
  step with get_fps_dec h s' E.cx.s.tau (by scalar_tac) as ⟨d1, hd1⟩
  rw [hd0, hd1, es', ht, elements_encFs h]; rfl

end Sylvanite.LeakCode
