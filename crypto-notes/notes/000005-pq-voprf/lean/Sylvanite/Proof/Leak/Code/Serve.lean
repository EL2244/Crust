import Meta.Num
import Sylvanite.Proof.Leak.Code.Tweak
import Sylvanite.Proof.Leak.Code.Wire
import Sylvanite.Proof.Impl.ProtoFinal
import Sylvanite.Proof.Impl.ApiVerify
import Sylvanite.Spec.Lemmas.Eqns.Spec.Leak.Protocol
/-! Finalize, direct evaluation and the test of an output. -/
open Aeneas Aeneas.Std sylvanite_core Function
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Params Hash Words Classical Sylvanite.Comp Seeding Suite

theorem exists_encD (l : List U8) (h : l.length = num(digestBytes)) : ∃ d, encD d = bytesV l := by
  obtain ⟨d, -, e⟩ := WP.spec_imp_exists (Transcript.digest_from_bytes_spec (.make num(digestBytes)#usize l h))
  exact ⟨digestV d, e.trans (congrArg bytesV (Array.make_val ..))⟩

theorem check_ok_dec (E : Env) (st : client.State) {cs} (hs : E.StateRep st cs) (f : Slice _)
    (resp : Slice U8) {y : Fin E.P.nMain → E.P.F} (hf : Fps E.P.p f.val (E.S.unblind cs y))
    (hl : resp.length = num(fpBytes) * E.P.nMain + num(digestBytes)) (hy : (bytesV resp.val).take (num(fpBytes) * E.P.nMain) = encFs y) :
    Leak.Of.sylvanite_core.client.check_ok.dec E.cx st f resp ⦃ d => d = bit (bytesV resp.val ≠ encFs y ++
      encD (E.H (.inl (.inl (.hc cs.kid cs.tag cs.ct y (E.S.expected cs y)))))) ⦄ := by
  have h := E.wf
  have hsm := h.num.small
  have h1 := h.num.nMain
  unfold Leak.Of.sylvanite_core.client.check_ok.dec params.FP_BYTES
  step as ⟨ny, hny⟩
  have e : ny.val = num(fpBytes) * E.P.nMain := by scalar_tac
  step as ⟨s, hs1, ls1⟩
  step as ⟨yz, hyz⟩
  have e1 : bytesV yz.val = encFs y := by
    rw [← hy, ← e, show yz.val = s.val by rw [hyz]; rfl, hs1]
    simp [bytesV, List.slice, List.map_take]
  have l1 := congrArg List.length e1
  rw [length_bytesV, Impl.length_encFs] at l1
  obtain ⟨v, ev, g, hg1, hg2⟩ := WP.spec_imp_exists
    (selected_spec E f st.src.deref hf (by rw [deref_val]; exact hs.src))
  rw [ev, bind_tc_ok]
  step with expected_spec h st.blind.deref v.deref yz (by rw [deref_val]; exact hs.blind)
    (by rw [deref_val]; exact hg1) (by scalar_tac) as ⟨yz1, hyz1⟩
  step as ⟨s4, hs4, ls4⟩
  have sp : bytesV resp.val = encFs y ++ bytesV s4.val := by
    rw [← hy, hs4, e]
    simp [bytesV, List.slice, List.map_drop, List.take_of_length_le]
  have l4 : s4.val.length = num(digestBytes) := by
    have := congrArg List.length sp
    rw [List.length_append, length_bytesV, length_bytesV, Impl.length_encFs] at this
    simp only [Slice.length] at hl
    omega
  step with bytes_to_words_spec' as ⟨o, ho1, ho2⟩
  cases o with
  | none =>
    obtain ⟨d, hd⟩ := exists_encD _ l4
    obtain ⟨w, hw, -⟩ := ho2 _ hd.symm
    cases hw
  | some hc =>
  have hw := ho1 hc rfl
  have l2 := congrArg List.length hw
  rw [length_bytes, length_wordsV, length_bytesV] at l2
  have l3 : hc.val.length = num(digestWords) := by omega
  dsimp only
  step with check_spec h as ⟨a, ha⟩
  step with digest_at_spec hc.deref (by simp only [Slice.length, deref_val]; omega) as ⟨a1, ha1⟩
  rw [deref_val, List.take_of_length_le (by rw [length_wordsV]; omega)] at ha1
  apply WP.spec_mono (digest_eq_dec a a1)
  rintro _ rfl
  have ex : (E.P.fold fun j => E.P.chi (cs.blind (E.P.chk j)) * g (E.P.chk j)) = E.S.expected cs y := by
    simp only [hg2]; rfl
  refine congrArg bit (propext (not_congr ?_))
  rw [ha, deref_val, deref_val, deref_val, hyz1, e1, hs.kid, hs.info, hs.ct,
    E.eqs.hc cs.kid cs.tag cs.ct y (E.S.expected cs y), sp, ← hw, ← ha1, List.append_cancel_left_eq, ← ex]
  exact ⟨fun c => congrArg encD c.symm, fun c => (List.ofFn_injective (bytes_injective c)).symm⟩

theorem finalizeShows (E : Env) : FinalizeShows E := by
  intro st cs resp hs
  have h := E.wf
  have hsm := h.num.small
  have h1 := h.num.nMain
  have h2 := h.num.slots
  obtain ⟨o, ho, hacc⟩ : ∃ o, (E.Z.wFinalize E.codec cs (bytesV resp.val)).val E.H = some o ∧
      ∀ rs, partialInv E.codec.resp (bytesV resp.val) = some rs → (o.isSome ↔
        (∀ i, rs.y i ^ E.P.l = 1) ∧ rs.hc = (if E.P.nChk = 0 then none else
          some (E.H (.inl (.inl (.hc cs.kid cs.tag cs.ct rs.y (E.S.expected cs rs.y))))))) := by
    unfold Seeding.wFinalize
    rcases partialInv E.codec.resp (bytesV resp.val) with _ | rs
    · exact ⟨none, rfl, nofun⟩
    · refine ⟨_, E.val_finalize cs rs, ?_⟩
      rintro _ ⟨⟩
      split_ifs <;> simp_all
  suffices Leak.Of.sylvanite_core.client.finalize.dec E.cx st resp ⦃ d =>
      d = Leak.finalShown E.codec (bytesV resp.val) o.isSome ⦄ from
    WP.spec_mono this fun d e => ⟨o, ho, e⟩
  have take : ∀ rs : E.S.Response, partialInv E.codec.resp (bytesV resp.val) = some rs →
      (bytesV resp.val).take (num(fpBytes) * E.P.nMain) = encFs (P := E.P) rs.y := fun rs e =>
    partialInv_some e ▸ List.take_left' (Impl.length_encFs _)
  unfold Leak.Of.sylvanite_core.client.finalize.dec Leak.finalShown
  step with response_len_spec h as ⟨n, hn⟩
  rw [length_bytesV, ← hn]
  split
  · rw [WP.spec_ok, if_pos (by scalar_tac)]
  have hl : resp.length = n.val := by scalar_tac
  rw [if_neg (not_not.2 hl)]
  step with get_fps_dec h resp _ (by rw [h1]; omega) as ⟨d, hd⟩
  rw [h1] at hd; subst hd
  step with get_fps_spec h resp _ h1 (by omega) as ⟨r, ho1, ho2⟩
  cases r with
  | none =>
    rcases e : partialInv E.codec.resp (bytesV resp.val) with _ | rs
    · simp
    · obtain ⟨_, c, -⟩ := ho2 _ (take rs e)
      cases c
  | some v =>
  obtain ⟨y, hy1, hy2⟩ := ho1 v rfl
  have ys : ∀ rs : E.S.Response, partialInv E.codec.resp (bytesV resp.val) = some rs → rs.y = y := fun rs e => by
    obtain ⟨_, c, c'⟩ := ho2 _ (take rs e)
    cases c
    exact encFs_inj h c' hy1
  dsimp only
  step with all_in_image_spec h v.deref (f := y) (by rwa [deref_val]) as ⟨a, ha⟩
  split
  · rcases e : partialInv E.codec.resp (bytesV resp.val) with _ | rs
    · simp
    · dsimp only
      rw [WP.spec_ok, if_pos (.inr (ys rs e ▸ ha.1 ‹_›)), List.append_nil]
  have im : ∀ i, y i ^ E.P.l = 1 := fun i => by_contra fun c => ‹¬ a = _› (ha.2 ⟨i, c⟩)
  step with unblind_spec h v.deref st.blind.deref (f := y) (g := cs.blind) (by rwa [deref_val])
    (by rw [deref_val]; exact hs.blind) as ⟨f, hf⟩
  have hf' : Fps E.P.p f.deref.val (E.S.unblind cs y) := by rw [deref_val]; exact hf
  split
  · have c0 : ¬ E.P.nChk = 0 := by scalar_tac
    rw [if_neg c0] at hn
    step with check_ok_dec E st hs f.deref resp hf' (by omega) hy2 as ⟨d, hd⟩
    subst hd
    rcases e : partialInv E.codec.resp (bytesV resp.val) with _ | rs
    · obtain ⟨g, hg⟩ := exists_encD (resp.val.drop (num(fpBytes) * E.P.nMain))
        (by rw [List.length_drop]; simp only [Slice.length] at hl; omega)
      refine (partialInv_none.1 e ⟨⟨y, some g⟩, ?_⟩).elim
      show encFs y ++ encD g = _
      rw [hg, ← hy2, bytesV, bytesV, List.map_drop, List.take_append_drop]
    · have hr := hacc rs e
      have eb : bytesV resp.val = encFs (P := E.P) rs.y ++ (rs.hc.map fun d => encD d).getD [] :=
        (partialInv_some e).symm
      obtain ⟨y', hc⟩ := rs
      obtain rfl : y' = y := ys _ e
      dsimp only at hr eb ⊢
      rw [if_neg (by rintro (c | ⟨i, c⟩); exacts [c0 c, c (im i)])]
      refine congrArg (_ ++ bit ·) (propext (not_congr ?_))
      rw [hr, if_neg c0, eb]
      refine (List.append_right_inj _).trans ?_
      cases hc with
      | none => exact ⟨fun c => absurd ((congrArg List.length c).trans (length_encD _)) (show (0 : ℕ) ≠ num(digestBytes) by decide), fun c => nomatch c.2⟩
      | some g => exact ⟨fun c => ⟨im, congrArg some (encD_injective c)⟩, fun c => congrArg encD (Option.some.inj c.2)⟩
  · have c0 : E.P.nChk = 0 := by scalar_tac
    rcases partialInv E.codec.resp (bytesV resp.val) with _ | rs
    · simp
    · dsimp only
      rw [WP.spec_ok, if_pos (.inl c0), List.append_nil]

theorem tag_some (E : Env) {b} {tag : E.S.H.Tag} (e : b = tag.1.1) : partialInv E.codec.tag b = some tag :=
  e ▸ partialInv_left (f := E.codec.tag) (fun _ _ h => Subtype.ext (Subtype.ext h)) tag
theorem input_some (E : Env) {b} {x : E.S.H.Input} (e : b = x.1) : partialInv E.codec.input b = some x :=
  e ▸ partialInv_left (f := E.codec.input) (fun _ _ h => Subtype.ext h) x
theorem input_none (E : Env) {b : Bytes} (e : ¬ b.length < 65535) : partialInv E.codec.input b = none :=
  partialInv_none.2 fun ⟨x, hx⟩ => e (hx ▸ x.2)

theorem evaluateShows (E : Env) : EvaluateShows E := by
  intro ek k info input hk
  have h := E.wf
  have hl := hk.k.len
  have kid := hk.kid
  unfold ShowsAs Leak.Of.sylvanite_core.server.evaluate.dec Leak.evaluate
  step with tweak_dec E as ⟨d, d1, d2⟩
  step with tweak_spec E as ⟨r, r1, r2⟩
  rw [kid] at d2 r2
  rcases et : partialInv E.codec.tag (bytesV info.val) with _ | tag
  · have no : ¬ ∃ tag : E.S.H.Tag, bytesV info.val = tag.1.1 := fun ⟨t, e⟩ => by
      rw [tag_some E e] at et; cases et
    cases r with
    | Err e => exact (WP.spec_ok _).2 ⟨_, rfl, d1 no⟩
    | Ok tw => exact (no (r1 tw rfl)).elim
  replace et : bytesV info.val = tag.1.1 := (partialInv_some et).symm
  obtain rfl := d2 tag et
  have := r2 tag et
  dsimp only
  erw [val_lift, val_bind, val_hash, Option.bind_some]
  split at this
  swap
  · rename_i hn
    obtain ⟨e, rfl⟩ := this
    erw [hn]
    exact (WP.spec_ok _).2 ⟨_, rfl, rfl⟩
  rename_i hv hh
  obtain ⟨tw, rfl, ⟨y, hy, hy'⟩, -, -⟩ := this
  erw [hh]
  dsimp only
  step with point_dec h as ⟨d, hd⟩
  step with hpoint_spec h as ⟨r', hr⟩
  rw [kid, et] at hd hr
  by_cases li : input.length < 65535
  swap
  · rw [if_neg li] at hd; rw [if_neg fun c => li c.1] at hr
    obtain ⟨e, rfl⟩ := hr
    rw [input_none E (by rwa [length_bytesV])]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rw [hd, List.append_nil]; rfl⟩
  rw [if_pos li] at hd; subst hd
  let x : E.S.H.Input := ⟨bytesV input.val, (length_bytesV input.val).trans_lt li⟩
  rw [input_some E (x := x) rfl]
  have ex : E.C.hashes.toX (induced E.H (.inl (.h1 k.kid tag x))) = pointOf E.C k.kid tag.1.1 (bytesV input.val) :=
    congrArg (Consts.wideP E.P) (E.eqs.h1 _ _ _)
  dsimp only
  erw [val_bind, val_hash, Option.bind_some, ex]
  by_cases c : pointOf E.C k.kid tag.1.1 (bytesV input.val) = 0
  · rw [if_neg fun c' => c'.2 c] at hr
    obtain ⟨e, rfl⟩ := hr
    rw [if_pos c]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simp only [bit, if_pos c]; rfl⟩
  rw [if_pos ⟨li, c⟩] at hr
  obtain ⟨a, rfl, ha⟩ := hr
  dsimp only
  step as ⟨f, hf⟩
  have h0 := hk.k.rep 0 (by simp [hl])
  simp only [Fin.val_zero] at h0
  rw [← hf] at h0
  step with fp_add_spec h.fc h0 ha as ⟨z, hz⟩
  have hz1 := tag_key_spec h ek.k hk.k hv hy hy' hz
  step with hz1 as ⟨z1, h1⟩
  step with fp_is_zero_spec h.fc h1 as ⟨i, hi⟩
  rw [if_neg c, hi]
  split_ifs
  all_goals exact ⟨_, rfl, by simp only [bit, if_neg c, List.append_assoc]; rfl⟩

theorem differ_bit (a b : Array U64 num(digestWords)#usize) :
    wire.differ a b ⦃ r => r.val = if digestV a = digestV b then 0 else 1 ⦄ := by
  refine WP.spec_mono (differ_spec a b) fun r ⟨h, h'⟩ => ?_
  split_ifs with c
  · rw [h'.2 c]; rfl
  · have : r ≠ 0#u64 := mt h'.1 c
    scalar_tac

theorem verifyShows (E : Env) : VerifyShows E := by
  intro ek k info input out hk
  have h := E.wf
  have hl := hk.k.len
  have kid := hk.kid
  unfold ShowsAs Leak.Of.sylvanite_core.server_check.verify.dec Leak.verify params.MAX_INPUT_LEN params.DIGEST_BYTES
  dsimp only
  split
  · have : partialInv encD (bytesV out.val) = none := partialInv_none.2 fun ⟨d, e⟩ => by
      have := congrArg List.length e
      rw [length_bytesV, length_encD] at this
      scalar_tac
    rw [this]
    refine (WP.spec_ok _).2 ⟨((0, []), false), ?_, rfl⟩
    split
    · contradiction
    · rfl
  have lo : out.length = num(digestBytes) := by scalar_tac
  split
  · rw [input_none E (by rw [length_bytesV]; scalar_tac)]
    refine (WP.spec_ok _).2 ⟨((0, []), false), ?_, rfl⟩
    split
    · contradiction
    · rfl
  have li : input.length < 65535 := by scalar_tac
  let x : E.S.H.Input := ⟨bytesV input.val, (length_bytesV input.val).trans_lt li⟩
  have ex := input_some E (x := x) (b := bytesV input.val) rfl
  obtain ⟨g0, hg0⟩ := exists_encD _ lo
  rw [ex, show partialInv encD (bytesV out.val) = some g0 from hg0 ▸ partialInv_left encD_injective g0]
  step with tweak_dec E as ⟨d, d1, d2⟩
  step with tweak_spec E as ⟨r, r1, r2⟩
  rw [kid] at d2 r2
  rcases et' : partialInv E.codec.tag (bytesV info.val) with _ | tag
  · have no : ¬ ∃ tag : E.S.H.Tag, bytesV info.val = tag.1.1 := fun ⟨t, e⟩ => by
      rw [tag_some E e] at et'; cases et'
    cases r with
    | Err e => exact (WP.spec_ok _).2 ⟨_, rfl, d1 no⟩
    | Ok tw => exact (no (r1 tw rfl)).elim
  have et : bytesV info.val = tag.1.1 := (partialInv_some et').symm
  obtain rfl := d2 tag et
  have := r2 tag et
  dsimp only
  erw [val_bind, val_lift, val_hash, Option.bind_some]
  split at this
  swap
  · rename_i hn
    obtain ⟨e, rfl⟩ := this
    erw [hn]
    exact (WP.spec_ok _).2 ⟨_, rfl, rfl⟩
  rename_i hv hh
  obtain ⟨tw, rfl, ⟨y, hy, hy'⟩, -, -⟩ := this
  have hp := val_prf E k.kid k.coins.k tag x
  rw [hh, Option.bind_some] at hp
  erw [hh]
  dsimp only at hp ⊢
  unfold Seeding.wPrf
  rw [et', ex]
  dsimp only
  erw [val_bind, hp, Option.bind_some]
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
  step with differ_bit as ⟨i5, hi5⟩
  step as ⟨i6, hi6, hi6'⟩
  have eg : encD (digestV g) = bytesV out.val := by
    rw [encD, hg, hback, hs1, Array.from_slice_val _ _ (by simpa using lo)]
  refine ⟨_, rfl, congrArg (fun n => _ ++ [[n]]) ?_⟩
  rw [hi6, UScalar.val_or, hi4, UScalar.val_or, hi2, hi3, hi5, ho, ← eg, kid, et]
  by_cases c1 : pointOf E.C k.kid tag.1.1 (bytesV input.val) = 0
  · simp only [c1, true_or, if_true, x]; split_ifs <;> first | rfl | simp_all
  by_cases c2 : E.P.tagKey k.coins.k hv + pointOf E.C k.kid tag.1.1 (bytesV input.val) = 0
  · simp only [c1, c2, or_true, if_true, if_false, x]; split_ifs <;> first | rfl | simp_all
  simp only [c1, c2, or_self, if_false, x, Option.map_some, ne_eq, Option.some.injEq, encD_injective.eq_iff]
  split_ifs <;> rfl

end Sylvanite.LeakCode
