import Refine.Freshet.Proof.Finalization.Sift
import Refine.Freshet.Proof.Table
import Refine.Nilas.Proof.PublicKey
import Refine.Mldsa.Proof.Verify
import Fips204.Proof.Derived.Values
/-! # From e + 1 shares to a signature -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical ControlFlow
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers shuffled blend inner subVals)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (mem_upto get_set! nats_get rowsOf_row fq_get vidx sidx vget sget vpush sto vfrom times more vfill
  push_loop list_ext! blend_spec add_q sub_q red_of_get)
open Refine.Nilas (nat signs)

theorem add_power_spec (z : Words) (g : Usize) (hz : Red z.val) : finalization.add_power z g ⦃ r => Red r.val ∧
    ∀ k : Fin 256, ((r.val[k.val]!).val : Fq) = (z.val[k.val]!).val + power g.val k ⦄ := by
  have lz : z.val.length = 256 := z.property
  have key (u : U32) (h1 : u.val < q) (h2 : (u.val : Fq) = (z.val[g.val % 256]!).val + if 256 ≤ g.val then -1 else 1) :
      (do let i ← g % 256#usize
          Array.update z i u) ⦃ r => Red r.val ∧ ∀ k : Fin 256, ((r.val[k.val]!).val : Fq) = (z.val[k.val]!).val + power g.val k ⦄ := by
    step as ⟨i, hi⟩
    step as ⟨r, hr⟩
    rw [hr, Array.set_val_eq]
    refine ⟨hz.set _ h1, fun k => ?_⟩
    rw [get_set! _ _ _ _ (by omega), power, hi]
    split
    · rw [h2, ‹k.val = _›]
    · rw [add_zero]
  unfold finalization.add_power
  refine spec_bind (Pₘ := fun u : U32 => u.val < q ∧ (u.val : Fq) = (z.val[g.val % 256]!).val + if 256 ≤ g.val then -1 else 1) ?_
    fun u h => key u h.1 h.2
  split
  all_goals
    rename_i c
    step as ⟨i, hi⟩
    step as ⟨a, ha⟩
    have ea : a = z.val[g.val % 256]! := hi ▸ ha
  · refine spec_mono (sub_q a 1#u32 (ea ▸ hz.get _) (by decide)) fun u h => ⟨h.1, ?_⟩
    rw [h.2, ea, if_pos (by scalar_tac), sub_eq_add_neg]; rfl
  · refine spec_mono (add_q a 1#u32 (ea ▸ hz.get _) (by decide)) fun u h => ⟨h.1, ?_⟩
    rw [h.2, ea, if_neg (by scalar_tac)]; rfl

theorem vmut_to {T : Type} (v : alloc.vec.Vec T) (b : Usize) (h : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨b⟩ ⦃ a back => a.val.length = b.val ∧
      ∀ y : Slice T, y.val.length = b.val → (back y).val = y.val ++ v.val.drop b.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  apply spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨b⟩ v.slice h)
  rintro ⟨a, back⟩ ⟨-, h2, h3⟩
  refine (spec_ok _).2 ⟨h2, fun y hy => ?_⟩
  rw [vec_mk_val, h3, List.setSlice!, show v.slice.val = v.val from rfl]
  simp [hy, h]
theorem vmut_from {T : Type} (v : alloc.vec.Vec T) (b : Usize) (h : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨b⟩ ⦃ a back =>
      a.val.length = v.val.length - b.val ∧
      ∀ y : Slice T, y.val.length = v.val.length - b.val → (back y).val = v.val.take b.val ++ y.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  apply spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨b⟩ v.slice h)
  rintro ⟨a, back⟩ ⟨-, h2, h3⟩
  refine (spec_ok _).2 ⟨h2, fun y hy => ?_⟩
  rw [vec_mk_val, h3, List.setSlice!, show v.slice.val = v.val from rfl]
  simp [← hy, List.drop_eq_nil_of_le (show v.val.length ≤ b.val + y.val.length by omega)]

open Fips204 Refine.Mldsa in
/-- Assembly under an expanded key of ML-DSA-65, in the terms of the specification. -/
theorem assemble_65 (key : mldsa.verify.PublicKey) {pk : Bytes} (hs : key.set = .MlDsa65) (hk : IsPublic key pk)
    {ch : notarization.Challenge} (hc : ChallengeGood ch) (z : Std.Array Words 5#usize) (hz : Within Common.q 5 z.val) (sig : Slice U8)
    (hl : sig.val.length = 3309) : ∃ A, expandA ml65 real used (pkDecode ml65 pk).1 = some A ∧
      key.assemble_for ch.c ch.c_tilde.to_slice z.to_slice ch.entry.w1.to_slice sig ⦃ b r =>
        assembleOn ml65 A (Vector.ofFn (signs ch.c)) pk ((bytes ch.c_tilde.val).take 48) (ofVec (modQ 5 z.val))
          (ofVec fun i => (((entryOf ch.entry).w1 i).val : ℤ)) = (if b then some (bytes r.val) else none) ∧
        r.val.length = 3309 ⦄ := by
  obtain ⟨set, a, t, tr⟩ := key
  obtain rfl : set = .MlDsa65 := hs
  obtain ⟨A, hA, on⟩ := (isPublic_iff _ _).1 hk
  have lct : ch.c_tilde.val.length = 64 := ch.c_tilde.property
  have red : Refine.Mldsa.Red ch.c := fun j hj => by
    have := hc.2 ⟨j, hj⟩
    have := Int.emod_lt_of_pos (signs ch.c ⟨j, hj⟩) (show (0 : ℤ) < Common.q by decide)
    unfold Refine.Nilas.coeffs at *
    dsimp only at *
    omega
  have ec : rq ch.c = toRq (Vector.ofFn (signs ch.c)) := Vector.ext fun k hk => by
    have := congrArg (Int.cast : ℤ → Fq) (hc.2 ⟨k, hk⟩)
    rw [ZMod.intCast_mod, Int.cast_natCast] at this
    simp only [rq, toRq, Vector.getElem_ofFn, Vector.getElem_map]
    exact this
  have ew : vi ch.entry.w1.val 6 = ofVec fun i => (((entryOf ch.entry).w1 i).val : ℤ) :=
    congrArg Vector.ofFn (funext fun i => congrArg Vector.ofFn (funext fun k => by
      have e : (finProdFinEquiv (i, k)).val = k.val + 256 * i.val := rfl
      have := k.isLt
      have := i.isLt
      dsimp only [entryOf]
      rw [ZMod.val_natCast, e, Nat.mod_eq_of_lt (hc.1 _ (by omega)), nat,
        show (k.val + 256 * i.val) / 256 = i.val by omega, show (k.val + 256 * i.val) % 256 = k.val by omega]))
  refine ⟨A, hA, spec_mono (assemble_for_spec _ A ch.c ch.c_tilde.to_slice z.to_slice ch.entry.w1.to_slice sig on red) ?_⟩
  rintro ⟨b, r⟩ ⟨a1, a2, a3⟩
  simp only [to_slice_val, assembleOn_centre1 A ec] at a1 a3
  rw [← Refine.Nilas.toVec_vq, Derived.ofVec_toVec, ← ew]
  cases b
  · refine ⟨Option.not_isSome_iff_eq_none.1 fun c => Bool.noConfusion (a1.2 ⟨by rw [lct]; decide, hl,
      Refine.Nilas.allRed_of_within (n := 5) (by simp) hz, by simp [par, ml65], c⟩), by rw [a2 rfl, hl]⟩
  · refine ⟨a3 rfl, ?_⟩
    have e := a3 rfl
    unfold assembleOn at e
    dsimp only at e
    split at e
    · rw [← bytes_length, ← Option.some.inj e]
      simp only [Fips204.sigEncode, List.length_append, Fips204.hintBitPack_length, List.length_flatMap,
        Fips204.bitPack_length, List.map_const', List.sum_replicate, Vector.length_toList, List.length_take, bytes_length, lct]
      decide
    · cases e

variable [Lock]
/-- The five ring elements that the shares of the points J give at the slots. -/
theorem response_spec (h : SettingIs x s) (y : Shares) (P : Slice U32) (rows : alloc.vec.Vec (alloc.vec.Vec U32))
    (z : Std.Array Words 5#usize) (hn : (nats P.val).Nodup) (hP : nats P.val ⊆ s.parties) (hl : s.degree + 1 ≤ P.val.length)
    (hr : rowsOf rows.val = ((nats P.val).take (s.degree + 1)).map (y.values[· - 1]!))
    (hv : ∀ v ∈ rows.val, Red v.val ∧ v.val.length = s.width) :
    finalization.Shares.sign_loop1 ⟨0#usize, 5#usize⟩ P x.n x.f x.t x.slots x.degree x.groups x.bits x.span x.nonce_second
      x.inverses rows z ⦃ r => ∀ i < 5, Red (r.val[i]!).val ∧
        ∀ (hi : i < 5) (k : Fin 256), (((r.val[i]!).val[k.val]!).val : Fq) = y.response s (nats P.val) (finProdFinEquiv (⟨i, hi⟩, k)) ⦄ := by
  obtain ⟨-, f42, -, -, -, s2, s5, -, d1, -, -, -, g5, -⟩ := h.ok.sizes
  have big := usize_big
  have hd := h.degree
  have hs := h.slots
  have lr : rows.val.length = s.degree + 1 := by simpa [rowsOf, hl] using congrArg List.length hr
  unfold finalization.Shares.sign_loop1
  refine spec_mono (fill_loop _ (fun i (v : Words) => Red v.val ∧ ∀ (hi : i < 5) (k : Fin 256),
    ((v.val[k.val]!).val : Fq) = y.response s (nats P.val) (finProdFinEquiv (⟨i, hi⟩, k))) 0#usize 5#usize z (by simp) (by simp) ?_ ?_)
    fun r hr i hi => hr.1 i (by simp) (by simpa using hi)
  · intro i it it' z _ hi e _ _
    have i5 : i.val < 5 := by simpa using hi
    obtain ⟨d, ed, hd'⟩ := more x.degree (by omega)
    unfold finalization.Shares.sign_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, ed]
    apply spec_bind (sto P d (by omega))
    rintro J ⟨j1, j2⟩
    step as ⟨u, hu⟩
    apply spec_bind (slot_spec h u (by rw [hu, hs]; exact Nat.mod_lt _ (by omega)))
    rintro a ⟨a1, a2⟩
    have eJ : nats J.val = (nats P.val).take (s.degree + 1) := by rw [j1, nats_take, hd', hd]
    apply spec_bind (weights_spec h J a (eJ ▸ hn.sublist (List.take_sublist ..))
      (eJ ▸ fun j hj => hP (List.mem_of_mem_take hj)) a1)
    rintro w ⟨w1, w2, w3⟩
    step as ⟨p, back, _, hp⟩
    step as ⟨c, back', c0, hc⟩
    step as ⟨g, hg⟩
    have lg : g.val < s.groups := by
      rw [hg, hs]; exact Nat.div_lt_of_lt_mul (by omega)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, g3, -⟩ := h.ok.sizes
    obtain ⟨b, eb, hb⟩ := times 256#usize 256 g (by omega)
    rw [eb, bind_tc_ok]
    apply spec_bind (blend_spec rows.deref w.deref b 256#usize (by rw [deref_val]; exact fun v m => (hv v m).1) (by rwa [deref_val])
      (by rw [deref_val]; omega) (by rw [deref_val, deref_val]; omega) fun j hj => ?_)
    swap
    · rw [deref_val] at hj ⊢
      rw [getElem!_pos rows.val j (by omega), (hv _ (List.getElem_mem _)).2]
      unfold Setting.width
      simp only [UScalar.ofNatCore_val_eq]
      omega
    rintro v ⟨v1, v2⟩
    have lv : v.deref.val.length = 256 := by simpa using congrArg List.length v2
    have l0 : c.length = v.deref.length := by rw [Slice.length, Slice.length, c0, lv]; exact p.property
    step as ⟨u', hu'⟩
    refine ⟨back' u', ?_, fun _ k => ?_, by rw [hp]⟩ <;> rw [hc, hu', Array.from_slice_val _ _ lv, deref_val]
    · exact v1
    · rw [← fq_get, v2, deref_val, deref_val, hr, w3, eJ, a2, hu, hb, hg, hs]
      unfold Shares.response
      simp only [finProdFinEquiv_apply_val, Fin.coe_divNat, Fin.coe_modNat,
        show (k.val + 256 * i.val) / 256 = i.val by omega, show (k.val + 256 * i.val) % 256 = k.val by omega]
      rfl
  · intro it it' z e
    unfold finalization.Shares.sign_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

/-- What one call to assemble holds fixed. -/
def taskOf (T : table.Table) (o : notarization.Opened) (ch : notarization.Challenge) (coins : Bytes) : Task :=
  ⟨tableOf T, bytes o.salt.val, challengeOf ch, coins⟩
/-- The table keeps its invariant at the setting s, and the challenge is one for a view of the table. -/
structure Poised (s : Setting) (T : table.Table) (ch : notarization.Challenge) : Prop where
  (table : TableGood T) (setting : (tableOf T).s = s) (challenge : ChallengeGood ch) (place : ch.place.val < T.terms.views.val)
omit [Lock] in
theorem Poised.sizes {T : table.Table} {ch : notarization.Challenge} (h : Poised s T ch) : SettingIs T.setting s :=
  h.setting ▸ h.table.setting

theorem final_sign_spec {T : table.Table} {ch : notarization.Challenge} (hT : Poised s T ch) {y : finalization.Shares}
    (hy : SharesGood O s y) (o : notarization.Opened) (coins : Bytes) (P : Slice U32) (hn : (nats P.val).Nodup)
    (hP : ∀ i ∈ nats P.val, (tallyOf y.tally).Has i) (hl : s.degree + 1 ≤ P.val.length) :
    y.sign T o ch P ⦃ r => r.map (bytes ·.val) = (sharesOf y).sign (taskOf T o ch coins) (nats P.val) ⦄ := by
  have h := hT.sizes
  obtain ⟨-, f42, -, -, -, -, s5, -, d1, -⟩ := h.ok.sizes
  obtain ⟨-, sp, -, -, -, -, hk⟩ := hT.table.ok.1.sizes hT.table.setting.ok
  have big := usize_big
  have hd := h.degree
  have lv := hy.values
  obtain ⟨d, ed, hd'⟩ := more T.setting.degree (by omega)
  unfold finalization.Shares.sign finalization.Shares.sign_loop0
  rw [ed, bind_tc_ok]
  apply spec_bind (push_loop _ (fun k (v : alloc.vec.Vec U32) => v = y.values.val[(P.val[k]!).val - 1]!) d _ rfl ?_ ?_)
  rotate_left
  · intro k it it' u hi e lu
    have lk : k.val < P.val.length := by omega
    obtain ⟨p1, p2⟩ := mem_upto.1 (hy.tally.party (hP _ (word_mem lk)))
    obtain ⟨j, ej, hj⟩ := word_place _ p1
    unfold finalization.Shares.sign_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget P rfl lk, lift, ej, vget y.values hj (by omega),
      clone_vec core.clone.CloneU32 fun _ => rfl]
    apply spec_bind (vpush u _ (by omega))
    rintro u' ⟨p1, -⟩
    exact (spec_ok _).2 ⟨_, _, rfl, p1, rfl⟩
  · intro it it' u e
    unfold finalization.Shares.sign_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  rintro rows ⟨r1, r2⟩
  apply spec_bind (response_spec h (sharesOf y) P rows _ hn (fun i hi => hy.tally.party (hP i hi)) hl ?_ fun v hv => ?_)
  rotate_left
  · refine list_ext! (by simp [rowsOf]; omega) fun i hi => ?_
    have hi' : i < d.val := by simpa [rowsOf, r1] using hi
    rw [rowsOf_row, r2 i hi', ← rowsOf_row, getElem!_pos (List.map _ _) i (by simp; omega), getElem!_pos P.val i (by omega)]
    simp [nats, sharesOf]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    rw [← getElem!_pos rows.val i hi, r2 i (by omega)]
    exact hy.share (hP _ (word_mem (by omega)))
  intro z hz
  have l5 : z.val.length = 5 := z.property
  have cs : (UScalar.cast .Usize ch.entry.shift).val = ch.entry.shift.val := by scalar_tac
  step as ⟨a, back, ha, hb⟩
  simp only [lift, bind_tc_ok]
  step as ⟨g, hg⟩
  have ea : a = z.val[0]! := by rw [ha, getElem!_pos z.val 0 (by omega)]
  apply spec_bind (add_power_spec a g (ea ▸ (hz 0 (by omega)).1))
  rintro a' ⟨a1, a2⟩
  step as ⟨b, back', hb1, hb'⟩
  step as ⟨g', hg'⟩
  have eb : b = z.val[1]! := by
    rw [hb1, ← getElem!_pos (back a').val 1 (by simp), hb, Array.set_val_eq, get_set! _ _ _ _ (by simp)]; simp
  apply spec_bind (add_power_spec b g' (eb ▸ (hz 1 (by omega)).1))
  rintro b' ⟨b1, b2⟩
  have row (i : ℕ) : (back' b').val[i]! = if i = 1 then b' else if i = 0 then a' else z.val[i]! := by
    rw [hb', Array.set_val_eq, get_set! _ _ _ _ (by simp), hb, Array.set_val_eq, get_set! _ _ _ _ (by simp)]; rfl
  have red : Within q 5 (back' b').val := fun i hi => by
    rw [nat, row]
    split_ifs
    exacts [b1.get _, a1.get _, (hz _ (by omega)).1.get _]
  have ez : modQ 5 (back' b').val = (sharesOf y).response s (nats P.val) + shiftOf ch.entry.shift.val := funext fun i => by
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    have := k.isLt
    have e1 : (finProdFinEquiv (i, k)).divNat = i := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, k))
    have e2 : (finProdFinEquiv (i, k)).modNat = k := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, k))
    rw [Pi.add_apply, ← (hz i i.isLt).2 i.isLt k, modQ, nat, finProdFinEquiv_apply_val, shiftOf, e1, e2]
    dsimp only
    rw [show (k.val + 256 * i.val) / 256 = i.val by omega, show (k.val + 256 * i.val) % 256 = k.val by omega, row]
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
    split_ifs with c1 c2 c3
    · omega
    · rw [b2, eb, c1, hg', cs]
    · rw [a2, ea, c3, hg, cs]
    · rw [add_zero]
  have sp' : 1 ≤ T.terms.span.val := sp
  step as ⟨j, hj⟩
  have lj : j.val < T.keys.val.length := by rw [hT.table.keys.1, hj]; exact hk _ hT.place
  obtain ⟨k1, k2⟩ := hT.table.keys.2 j.val _ (List.getElem?_eq_getElem lj)
  let _ : Inhabited mldsa.verify.PublicKey := ⟨T.keys.val[j.val]⟩
  step as ⟨key, hkey⟩
  rw [← getElem!_pos T.keys.val _ lj, ← hkey] at k1 k2
  have e48 : SALT_LEN.val = 48 := by simp [SALT_LEN]
  have fin : FINAL_LEN ⦃ r => r.val = 3357 ⦄ := by
    unfold FINAL_LEN
    simp only [SALT_LEN, nilas.suite.SIG_LEN]
    step*
  apply spec_bind fin
  intro n hn'
  apply spec_bind (vfill _ 0#u8 n rfl)
  intro out ho
  have lo : out.val.length = 3357 := by rw [ho, List.length_replicate, hn']
  apply spec_bind (vmut_to out SALT_LEN (by omega))
  rintro ⟨u, put⟩ ⟨u1, u2⟩
  have ls : o.salt.to_slice.val.length = 48 := Refine.RangeKeys.alen o.salt
  simp only [uncurry_apply_pair]
  step as ⟨v, hv⟩
  have v1 := u2 v (by rw [hv, ls, e48])
  rw [hv, to_slice_val] at v1
  rw [to_slice_val] at ls
  have lv1 : (put v).val.length = 3357 := by rw [hv, v1, List.length_append, List.length_drop]; omega
  apply spec_bind (vmut_from (put v) SALT_LEN (by omega))
  rintro ⟨w, put'⟩ ⟨w1, w2⟩
  obtain ⟨A, hA, spec⟩ := assemble_65 key k1 k2 hT.challenge (back' b') red w (by omega)
  simp only [uncurry_apply_pair]
  apply spec_bind spec
  rintro ⟨made, r⟩ ⟨m1, m2⟩
  have ek : (taskOf T o ch coins).T.terms.keyFor (taskOf T o ch coins).ch.place = keyAt (tableOf T).terms.keys j.val := by
    rw [hj]; rfl
  unfold Shares.sign signed
  rw [ek, hA, show (taskOf T o ch coins).T.s = s from hT.setting]
  rw [ez] at m1
  simp only [uncurry_apply_pair, Option.bind_eq_bind, Option.bind_some]
  erw [m1]
  split
  swap
  · exact (spec_ok _).2 rfl
  have er := w2 r (by omega)
  rw [hv, v1, e48, List.take_left' ls] at er
  apply spec_bind (vfrom _ SALT_LEN (by rw [er, List.length_append]; omega))
  rintro σ ⟨h1, -⟩
  rw [er, e48, List.drop_left' ls] at h1
  apply spec_bind (Refine.Mldsa.verify_mu_spec key ch.mu σ k2)
  intro ok' hok
  rw [k1, h1] at hok
  split
  · exact (spec_ok _).2 (by rw [Option.bind_some, if_pos (by exact hok.1 ‹_›), Option.map_some, Option.map_some, er, bytes_append]; rfl)
  · exact (spec_ok _).2 (by rw [Option.bind_some, if_neg (by exact fun c => ‹¬ _› (hok.2 c))]; rfl)

end Refine.Freshet
