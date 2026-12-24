import Meta.Num
import Sylvanite.Proof.Impl.ProtoAttempt
import Sylvanite.Spec.Code.ProtoSpec
import Sylvanite.Proof.Impl.Refuse
/-! client.rs: Blind. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Blind
open Params Hash
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem inverse_points_spec (h : Ctx.WF cx C) (kid) (info : Slice U8)
    (inputs : Slice (alloc.vec.Vec U8)) :
    client.inverse_points cx kid info inputs ⦃ r =>
      if ∀ v ∈ inputs.val, v.val.length < 65535 ∧
        pointOf C (digestV kid) (bytesV info.val) (bytesV v.val) ≠ 0 then
        ∃ o, r = some o ∧ Fps P.p o.val fun i : Fin inputs.val.length =>
          (pointOf C (digestV kid) (bytesV info.val) (bytesV inputs.val[i].val))⁻¹
      else r = none ⦄ := by
  unfold client.inverse_points client.inverse_points_loop
  set good := fun v : alloc.vec.Vec U8 => v.val.length < 65535 ∧
    pointOf C (digestV kid) (bytesV info.val) (bytesV v.val) ≠ 0 with hgood
  have key : loop (fun (p : alloc.vec.Vec (fp.Fp num(limbs)#usize) × Bool × Usize) =>
      client.inverse_points_loop.body cx kid info inputs p.1 p.2.1 p.2.2)
      (alloc.vec.Vec.new _, true, 0#usize) ⦃ o b =>
      if b then (∀ v ∈ inputs.val, good v) ∧ Fps P.p o.val fun i : Fin inputs.val.length =>
          (pointOf C (digestV kid) (bytesV info.val) (bytesV inputs.val[i].val))⁻¹
      else ¬ ∀ v ∈ inputs.val, good v ⦄ := by
    apply loop.spec_decr_nat (fun p => inputs.val.length - p.2.2.val)
      (fun p => p.2.2.val ≤ inputs.val.length ∧ if p.2.1 then p.1.val.length = p.2.2.val ∧
        ∀ i (h1 : i < inputs.val.length) (h2 : i < p.1.val.length), good inputs.val[i] ∧
          Fp.Rep P.p p.1.val[i] (pointOf C (digestV kid) (bytesV info.val) (bytesV inputs.val[i].val))⁻¹
        else p.2.2.val = inputs.val.length ∧ ¬ ∀ v ∈ inputs.val, good v)
    · rintro ⟨o, b, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold client.inverse_points_loop.body
      dsimp only
      split
      · have hi : i.val < inputs.val.length := by scalar_tac
        cases b
        · simp only [Bool.false_eq_true, if_false] at h2; omega
        simp only [if_true] at h2
        step as ⟨v, hv⟩
        step with hpoint_spec h as ⟨r, hr⟩
        simp only [Slice.length, deref_val] at hr
        split_ifs at hr with c
        · obtain ⟨a, rfl, ha⟩ := hr
          dsimp only
          step with fp_inv_spec h.fc ha as ⟨f, hf⟩
          have := inputs.property
          step as ⟨o1, ho1⟩
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by omega⟩
          simp only [if_true, ho1]
          refine ⟨by simp; omega, fun j j1 j2 => ?_⟩
          by_cases e : j < o.val.length
          · rw [List.getElem_append_left e]; exact h2.2 j j1 e
          · obtain rfl : j = i.val := by simp at j2; omega
            rw [List.getElem_append_right (by omega)]
            subst hv
            exact ⟨c, by simpa using hf⟩
        · obtain ⟨e, rfl⟩ := hr
          simp only [WP.spec_ok, Bool.false_eq_true, if_false]
          refine ⟨by simp, ⟨by simp, fun all => c ?_⟩, by simp; omega⟩
          exact all _ (hv ▸ List.getElem_mem hi)
      · have hi : i.val = inputs.val.length := by scalar_tac
        simp only [WP.spec_ok]
        cases b
        · exact h2.2
        · simp only [if_true] at h2
          refine ⟨fun v hv => ?_, by omega, fun j hj => (h2.2 j j.2 hj).2⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          exact (h2.2 j hj (by omega)).1
    · simp
  step with key as ⟨o, b, hb⟩
  cases b
  · simp only [Bool.false_eq_true, if_false] at hb ⊢
    rw [WP.spec_ok, if_neg hb]
  · simp only [if_true] at hb ⊢
    rw [WP.spec_ok, if_pos hb.1]; exact ⟨o, rfl, hb.2⟩

theorem hedge_spec (h : Ctx.WF cx C) (rnd kid) (info : Slice U8) (inputs : Slice (alloc.vec.Vec U8)) :
    client.hedge cx rnd kid info inputs ⦃ r => digestV r = C.hf hashFn 7 0
      ([encD (digestV rnd), encD (digestV kid), bytesV info.val] ++
        inputs.val.map fun v => bytesV v.val) ⦄ := by
  unfold client.hedge
  step with tag_spec h as ⟨tg', htg⟩
  step as ⟨t, ht⟩
  step with Transcript.field_digest_spec _ _ _ _ ht as ⟨t1, ht1⟩
  step with Transcript.field_digest_spec _ _ _ _ ht1 as ⟨t2, ht2⟩
  step with Transcript.field_spec _ _ _ _ ht2 as ⟨t3, ht3⟩
  have key : client.hedge_loop inputs t3 0#usize ⦃ t4 => Transcript.Holds t4 tg'.bv
      ([encD (digestV rnd), encD (digestV kid), bytesV info.val] ++
        inputs.val.map fun v => bytesV v.val) ⦄ := by
    unfold client.hedge_loop
    apply loop.spec_decr_nat (fun (p : transcript.Transcript × Usize) => inputs.val.length - p.2.val)
      (fun p => p.2.val ≤ inputs.val.length ∧ Transcript.Holds p.1 tg'.bv
        ([encD (digestV rnd), encD (digestV kid), bytesV info.val] ++
          (inputs.val.take p.2.val).map fun v => bytesV v.val))
    · rintro ⟨s, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold client.hedge_loop.body
      dsimp only
      split
      · have hi : i.val < inputs.val.length := by scalar_tac
        step as ⟨v, hv⟩
        step with Transcript.field_spec _ _ _ _ h2 as ⟨s1, hs1⟩
        step as ⟨i2, hi2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi2, List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, ← List.append_assoc,
          ← hv]
        rwa [deref_val] at hs1
      · have hi : i.val = inputs.val.length := by scalar_tac
        simp only [WP.spec_ok]
        rwa [hi, List.take_length] at h2
    · exact ⟨by simp, by simpa [encD] using ht3⟩
  step with key as ⟨t4, ht4⟩
  step with Transcript.digest_spec _ _ _ ht4 as ⟨r, hr⟩
  rw [hr, htg]; simp [Consts.hf, tags.BLIND_HEDGE]

theorem attempts_spec (E : Env) {key} {kid : Digest} {K : E.P.FullKey} (hk : E.KeyRep key ⟨kid, K⟩)
    (info : Slice U8) {tag : E.S.H.Tag} (ht : bytesV info.val = tag.1.1) (xs : E.S.Inputs) {tw h}
    (htw : E.TweakRep tw h) (xinv : Slice _) {x : Fin E.P.nMain → E.P.F}
    (hx : Fps E.P.p xinv.val fun i => (x i)⁻¹) (seed) (ts : List E.Z.BT) (hl : ts.length = 32)
    (hts : ∀ a (ha : a < ts.length), ts[a] = E.C.blindTape hashFn
      (hash hashFn (tg E.C.id 8 a) (List.ofFn (digestV seed)))) :
    client.attempts E.cx key info tw xinv seed ⦃ r => ∃ o,
      (Seeding.firstSome (E.Z.blindAttempt ⟨kid, K⟩ tag xs h x) ts).val
        (fun q => E.H (.inl (.inr (.inl q)))) = some o ∧ Option.Rel (E.AttRep kid tag xs) r o ⦄ := by
  unfold client.attempts client.attempts_loop
  set c := E.Z.blindAttempt ⟨kid, K⟩ tag xs h x
  set H : ∀ q, E.S.cl.R q := fun q => E.H (.inl (.inr (.inl q)))
  have M : params.MAX_BLIND_ATTEMPTS.val = 32 := by simp [params.MAX_BLIND_ATTEMPTS]
  apply loop.spec_decr_nat (fun (p : Option client.Attempt × U32) => 32 - p.2.val)
    (fun p => p.2.val ≤ 32 ∧ ((p.1 = none ∧ (Seeding.firstSome c ts).val H =
      (Seeding.firstSome c (ts.drop p.2.val)).val H) ∨ (p.2.val = 32 ∧ ∃ o,
        (Seeding.firstSome c ts).val H = some o ∧ Option.Rel (E.AttRep kid tag xs) p.1 o)))
  · rintro ⟨r, a⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold client.attempts_loop.body
    split
    · have ha : a.val < 32 := by scalar_tac
      replace h2 := h2.resolve_right fun c => by omega
      obtain ⟨rfl, h2⟩ := h2
      step with tag_spec E.wf as ⟨tg', htg⟩
      step as ⟨s, hs⟩
      step as ⟨σ, hσ⟩
      step with attempt_spec E hk info ht xs htw xinv hx σ as ⟨o, o', ho, hrel⟩
      have e : E.C.blindTape hashFn (digestV σ) = ts[a.val] := by
        rw [hts, hσ, htg, hs, ← wordsV_digest]; simp [tags.BLIND_SEED]
      rw [e] at ho
      rw [List.drop_eq_getElem_cons (by omega)] at h2
      cases hrel with
      | none =>
        step as ⟨a2, ha2⟩
        refine ⟨by omega, .inl ?_, by omega⟩
        rw [h2, ha2]; exact Seeding.val_firstSome_none ho
      | some hr =>
        simp only [WP.spec_ok]
        exact ⟨by omega, .inr ⟨M, _, h2.trans (Seeding.val_firstSome_some ho), .some hr⟩, by omega⟩
    · have ha : a.val = 32 := by scalar_tac
      simp only [WP.spec_ok]
      rcases h2 with ⟨rfl, h2⟩ | ⟨-, h2⟩
      · rw [ha, List.drop_of_length_le (by omega)] at h2
        exact ⟨none, h2, .none⟩
      · exact h2
  · simp

theorem val_blind_none {S : Suite} {Z : Seeding S} (H : ∀ q, Z.R q) (ck : S.ClientKey) (tag xs rnd)
    (hh : S.H.toH (H (.inl (.inl (.ht ck.kid tag)))) = none) :
    (Z.blind ck tag xs rnd).val H = some none := by
  have hh' : S.H.toH (Seeding.induced H (.inl (.ht ck.kid tag))) = none := hh
  rw [Seeding.blind, Comp.val_map, Seeding.val_blindN, Seeding.blindOn, Comp.val_bind, Suite.val_hash,
    Option.bind_some, hh']
  rfl

open Classical in
theorem val_blind_some {S : Suite} {Z : Seeding S} (H : ∀ q, Z.R q) (ck : S.ClientKey) (tag xs rnd)
    {h x} (hh : S.H.toH (H (.inl (.inl (.ht ck.kid tag)))) = some h)
    (hx : ∀ i, S.H.toX (H (.inl (.inl (.h1 ck.kid tag (xs i))))) = x i) :
    (Z.blind ck tag xs rnd).val H = if ∃ i, x i = 0 then some none else
      (Seeding.firstSome (Z.blindAttempt ck tag xs h x)
        (List.ofFn (Seeding.blindTapeOf H rnd ck.kid tag xs))).val
        fun q => H (.inl (.inr (.inl q))) := by
  have hh' : S.H.toH (Seeding.induced H (.inl (.ht ck.kid tag))) = some h := hh
  rw [Seeding.blind, Comp.val_map, Seeding.val_blindN, Seeding.blindOn, Comp.val_bind, Suite.val_hash,
    Option.bind_some, hh']
  dsimp only
  rw [Comp.val_bind, Suite.val_forFin (v := x), Option.bind_some]
  · split_ifs
    · rfl
    · rw [Suite.val_liftCl, Seeding.val_firstSomeN_snd]; rfl
  · intro i
    rw [Comp.val_map, Suite.val_hash, Option.map_some]
    exact congrArg some (hx i)

theorem len_bytes (l : List Word) : (bytes l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [bytes, List.flatMap_cons, List.length_append, ← bytes, ih]
    simp [Fips202.bytesOfLane]; omega

theorem toX_eq (E : Env) (kid : Digest) (tag : E.S.H.Tag) (xs : E.S.Inputs) (i) :
    E.S.H.toX (E.H (.inl (.inl (.h1 kid tag (xs i))))) = pointOf E.C kid tag.1.1 (xs i).1 :=
  congrArg (Consts.wideP E.P) (E.eqs.h1 _ _ _)

theorem all_short_spec (inputs : Slice (alloc.vec.Vec U8)) :
    client.all_short inputs ⦃ b => b = true ↔ ∀ v ∈ inputs.val, v.val.length < 65535 ⦄ := by
  have mx : params.MAX_INPUT_LEN.val = 65535 := by unfold params.MAX_INPUT_LEN; rfl
  unfold client.all_short client.all_short_loop
  apply loop.spec_decr_nat (fun p : Bool × Usize => inputs.val.length - p.2.val)
    (fun p => p.2.val ≤ inputs.val.length ∧
      (p.1 = true ↔ ∀ v ∈ inputs.val.take p.2.val, v.val.length < 65535))
  · rintro ⟨b, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold client.all_short_loop.body
    dsimp only
    split
    · have hi : i.val < inputs.val.length := by scalar_tac
      have := inputs.property
      step as ⟨v, hv⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hj, List.take_succ_eq_append_getElem hi, ← hv, List.forall_mem_append, ← h2,
        Bool.and_eq_true, decide_eq_true_eq, List.forall_mem_singleton]
      exact and_congr_right fun _ => by scalar_tac
    · have hi : i.val = inputs.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rwa [hi, List.take_length] at h2
  · simp

theorem blind_spec (E : Env) : E.BlindSpec := by
  rintro key ⟨kid, K⟩ info inputs rnd hk
  have W := E.wf
  have A := W.num
  have hkid : digestV key.kid = kid := hk.kid
  have inLen : ∀ {xs}, E.InputsRep inputs.val xs → inputs.val.length = E.P.nMain := fun h => by
    have := congrArg List.length h
    rwa [List.length_map, List.length_ofFn] at this
  have inGet : ∀ {xs}, E.InputsRep inputs.val xs → ∀ (i : Fin E.P.nMain) (hi : i.val < inputs.val.length),
      bytesV inputs.val[i.val].val = (xs i).1 := fun {xs} h i hi => by
    have := congrArg (·[i.val]?) h
    simp [hi, List.getElem?_ofFn] at this
    exact this.2
  have no : ∀ {α} {e}, ¬ IsOk (α := α) (.Err e) := fun ⟨_, h⟩ => by cases h
  unfold client.blind
  simp only [refuse_eq]
  split
  · rename_i c
    refine (WP.spec_ok _).2 ⟨fun h => (no h).elim, fun tag xs _ hx => ?_⟩
    have := inLen hx; have := A.nMain
    exfalso; scalar_tac
  rename_i c
  have hn : inputs.val.length = E.P.nMain := by have := A.nMain; scalar_tac
  have lt : ∀ i : Fin E.P.nMain, i.val < inputs.val.length := fun i => i.2.trans_eq hn.symm
  step with all_short_spec as ⟨b, hb⟩
  split
  swap
  · rename_i long
    refine (WP.spec_ok _).2 ⟨fun h => (no h).elim, fun tag xs _ hx => (long (hb.2 fun v hv => ?_)).elim⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (deref_val inputs ▸ hv)
    have := (xs ⟨j, hj.trans_eq hn⟩).2
    erw [← inGet hx ⟨j, hj.trans_eq hn⟩ hj] at this; simpa [bytesV] using this
  step with tweak_spec E as ⟨r, r1, r2⟩
  rw [hkid] at r2
  cases r with
  | Err e =>
    refine (WP.spec_ok _).2 ⟨fun h => (no h).elim, fun tag xs ht _ => ⟨none, ?_, trivial⟩⟩
    have := r2 tag ht
    split at this
    · obtain ⟨_, h, _⟩ := this; cases h
    · exact val_blind_none E.H ⟨kid, K⟩ tag xs _ ‹_›
  | Ok tw =>
    obtain ⟨tag, ht⟩ := r1 tw rfl
    have tagU : ∀ tag' : E.S.H.Tag, bytesV info.val = tag'.1.1 → tag' = tag := fun t h =>
      Subtype.ext (Subtype.ext (h.symm.trans ht))
    have := r2 tag ht
    obtain ⟨h, hh, htw⟩ : ∃ h, E.S.H.toH (E.H (.inl (.inl (.ht kid tag)))) = some h ∧
        E.TweakRep tw h := by
      split at this
      · obtain ⟨_, e, h⟩ := this; cases e; exact ⟨_, ‹_›, h⟩
      · obtain ⟨_, e⟩ := this; cases e
    dsimp only
    step with inverse_points_spec W as ⟨o, ho⟩
    simp only [deref_val, hkid, ht] at ho
    split_ifs at ho with good
    swap
    · subst ho
      refine (WP.spec_ok _).2 ⟨fun h => (no h).elim, fun tag' xs ht' hx => ⟨none, ?_, trivial⟩⟩
      obtain rfl := tagU _ ht'
      refine (val_blind_some E.H ⟨kid, K⟩ _ xs _ hh (toX_eq E kid _ xs)).trans (if_pos ?_)
      by_contra nz
      refine good fun v hv => ?_
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have e := inGet hx ⟨j, hj.trans_eq hn⟩ hj
      refine ⟨?_, fun z => nz ⟨⟨j, hj.trans_eq hn⟩, e ▸ z⟩⟩
      have := (xs ⟨j, hj.trans_eq hn⟩).2
      erw [← e] at this; simpa [bytesV] using this
    obtain ⟨xinv, rfl, hxinv⟩ := ho
    let xs : E.S.Inputs := fun i => ⟨bytesV (inputs.val[i.val]'(lt i)).val, by
      simpa [bytesV] using (good _ (List.getElem_mem _)).1⟩
    have hxs : E.InputsRep inputs.val xs := by
      apply List.ext_getElem (by rw [List.length_map, List.length_ofFn]; exact hn)
      intro i h1 h2; simp [xs]
    have xsU : ∀ xs', E.InputsRep inputs.val xs' → xs' = xs := fun xs' h =>
      funext fun i => Subtype.ext (inGet h i (lt i)).symm
    have hx : Fps E.P.p xinv.deref.val fun i => (pointOf E.C kid tag.1.1 (xs i).1)⁻¹ := by
      rw [deref_val]
      refine ⟨hxinv.len.trans (deref_val inputs ▸ hn), fun i hi => ?_⟩
      have := hxinv.rep ⟨i.val, deref_val inputs ▸ lt i⟩ hi
      simpa only [deref_val, Fin.getElem_fin] using this
    dsimp only
    step with hedge_spec W as ⟨seed, hseed⟩
    rw [deref_val, hkid, ht, hxs] at hseed
    have tries : E.P.blindTries = 32 := A.tries.1
    step with attempts_spec E hk info ht xs htw _ hx seed
      (List.ofFn (Seeding.blindTapeOf E.H (digestV rnd) kid tag xs)) (List.length_ofFn.trans tries)
      (fun a ha => by
        rw [List.getElem_ofFn, hseed]
        unfold Seeding.blindTapeOf
        erw [E.eqs.btape, E.eqs.bseed]
        exact congrArg (fun d : Digest => E.C.blindTape hashFn
          (hash hashFn (tg E.C.id 8 a) (List.ofFn d))) (E.eqs.hedge _ _ _ _))
      as ⟨o, r, ho, hrel⟩
    have hval : (E.Z.blind ⟨kid, K⟩ tag xs (digestV rnd)).val E.H = some o := by
      refine (val_blind_some E.H ⟨kid, K⟩ _ xs _ hh (toX_eq E kid _ xs)).trans ((if_neg ?_).trans ho)
      rintro ⟨i, hi⟩
      exact (good _ (List.getElem_mem _)).2 hi
    cases hrel with
    | none =>
      refine (WP.spec_ok _).2 ⟨fun h => (no h).elim, fun tag' xs' ht' hx' => ?_⟩
      obtain rfl := tagU _ ht'; obtain rfl := xsU _ hx'
      exact ⟨none, hval, trivial⟩
    | @some a b hr =>
      dsimp only
      have hc : alloc.vec.CloneVec.clone core.clone.CloneU8 a.ct ⦃ r => r.val = a.ct.val ⦄ := by
        unfold alloc.vec.CloneVec.clone
        step*
        rw [← s_post]
      step with hc as ⟨req, hreq⟩
      have l1 : a.ct.val.length = 8 * ctLen E.P := by
        have := congrArg List.length hr.ct
        rw [Ct.enc, len_bytes, length_ctWords] at this
        rw [bytesV, List.length_map] at this; exact this
      have l2 := ctLen_le W
      have l3 := hr.len
      have := umax
      step with words_to_bytes_spec' a.proof.deref req (by
        simp only [Slice.length, alloc.vec.Vec.length, deref_val, hreq] at l3 ⊢; omega) as ⟨req1, hreq1⟩
      step as ⟨v, hv⟩
      refine ⟨fun _ => ⟨tag, xs, ht, hxs⟩, fun tag' xs' ht' hx' => ?_⟩
      obtain rfl := tagU _ ht'; obtain rfl := xsU _ hx'
      refine ⟨_, hval, hr.wf, ?_, ?_⟩
      · rw [hreq1, hreq, hr.ct, deref_val, hr.proof]; rfl
      · rw [hr.st]
        exact ⟨hkid, by rw [← ht', hv]; rfl, hxs, hr.src, hr.blind, hr.ct⟩

end Sylvanite.Impl.Blind
