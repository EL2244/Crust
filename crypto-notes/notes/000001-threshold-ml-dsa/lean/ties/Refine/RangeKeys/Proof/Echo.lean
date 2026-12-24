import Refine.RangeKeys.Proof.EchoBase
/-! # echo.rs, and the calls that sign -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words)
variable {O : Oracles} {g : Group} {grp : shape.Group}

@[step] theorem links_echo_spec [X : Ext] (U : Under X O grp g) (k : echo.Links) (hk : (linksOf k).Ok g) (d : A64) :
    echo.Links.echo k d ⦃ r => bytes r.val = (linksOf k).echo O (bytes d.val) ⦄ := by
  obtain ⟨h1, h2, h3, -, -⟩ := hk
  simp only [linksOf, arrays_length] at h1 h2 h3
  obtain ⟨-, s2, -⟩ := group_sizes U.group.ok
  have big := usize_big
  unfold echo.Links.echo echo.Links.echo_loop
  let piece (j : ℕ) : Bytes := if j + 1 = k.me.val then zeros 32 else tag O (bytes (k.out.val[j]!).val) k.me.val (j + 1) (bytes d.val)
  refine spec_mono (fold_loop _ (fun v : alloc.vec.Vec U8 => bytes v.val) (fun acc j => acc ++ piece j)
    (fun j v => v.val.length = 32 * j) 0#usize (alloc.vec.Vec.len k.out) (alloc.vec.Vec.new U8) (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' v _ hj e hv
    have hj' : j.val < g.n := by simpa [h3] using hj
    unfold echo.Links.echo_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, hi1⟩
    split
    · rename_i c
      have c' : j.val + 1 = k.me.val := by rw [← hi1]; exact congrArg UScalar.val c
      simp only [lift, bind_tc_ok]
      step as ⟨tags1, ht⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · simp [ht, piece, c', zeros]
      · simp [ht, hv]; ring
    · rename_i c
      have c' : j.val + 1 ≠ k.me.val := fun h => c (UScalar.eq_of_val_eq (by rw [hi1]; exact h))
      have e1 : (UScalar.cast .U8 k.me).val = k.me.val := u8_cast_val _ (by omega)
      have e2 : (UScalar.cast .U8 j).val = j.val := u8_cast_val _ (by omega)
      step as ⟨a, ha⟩
      simp only [lift, bind_tc_ok]
      step as ⟨i4, hi4⟩
      step with label_tag_spec U.runs as ⟨v1, hv1, hl1⟩
      have hlen : v.val.length + v1.deref.val.length ≤ Usize.max := by simp only [deref_val, hl1, hv]; omega
      step as ⟨tags1, ht⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [ht, bytes_append, deref_val, hv1, piece, if_neg c', e1, hi4, e2, ha]
        rw [getElem!_pos k.out.val j.val (by omega)]
      · simp only [ht, List.length_append, deref_val, hv, hl1]; ring
  · intro it it' v e
    unfold echo.Links.echo_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨hr, -⟩
    rw [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, show bytes (alloc.vec.Vec.new U8).val = [] from rfl,
      alloc.vec.Vec.len_val, foldl_append_range] at hr
    rw [hr, Links.echo]
    simp only [linksOf, arrays_length]
    refine List.flatMap_congr fun j hj => ?_
    simp only [List.mem_range] at hj
    by_cases c : j + 1 = k.me.val
    · simp [piece, c]
    · simp [piece, c, arrays_get _ _ hj]
@[step] theorem links_hold_spec [X : Ext] (U : Under X O grp g) (k : echo.Links) (hk : (linksOf k).Ok g) (d : A64) (tags : Slice U8) :
    echo.Links.hold k grp d tags ⦃ r => Gives id id (fun _ => True) r ((linksOf k).hold O g (bytes d.val) (bytes tags.val)) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hk
  simp only [linksOf, arrays_length] at h1 h2 h3 h4 h5
  obtain ⟨-, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have big := usize_big
  have tl : shape.TAG_LEN = 32#usize := by unfold shape.TAG_LEN; rfl
  unfold echo.Links.hold
  simp only [tl]
  step as ⟨i1, hi1⟩
  split
  · rename_i c
    simp only [bne_iff_ne, ne_eq] at c
    have c' : tags.val.length ≠ 32 * g.n := by
      intro e; apply c; apply UScalar.eq_of_val_eq; simp [hi1, e, hn]
    exact (spec_ok _).2 (by simp [Gives, Links.hold, c'])
  rename_i c
  simp only [bne_iff_ne, ne_eq, not_not] at c
  have c' : tags.val.length = 32 * g.n := by
    have := congrArg UScalar.val c; simp [hi1, hn] at this; omega
  unfold echo.Links.hold_loop
  let P : ℕ → Prop := (linksOf k).Counts O (bytes d.val) (bytes tags.val)
  apply spec_bind (fold_loop _ (fun c : Usize => c.val) (fun acc j => acc + if P j then 1 else 0)
    (fun j c => c.val ≤ 1 + j) 0#usize grp.n 1#usize (by simp) (by simp) ?_ ?_)
  · rintro count ⟨hc, -⟩
    rw [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, foldl_count, hn] at hc
    step with quorum_spec U.group as ⟨qq, hq⟩
    split
    · rename_i e
      have e' : g.quorum ≤ 1 + ((Finset.range g.n).filter P).card := by
        have : qq.val ≤ count.val := e; rw [hq, hc] at this; simpa using this
      exact (spec_ok _).2 (by simp [Gives, Links.hold, c', e', P])
    · rename_i e
      have e' : ¬ g.quorum ≤ 1 + ((Finset.range g.n).filter P).card := by
        intro h; apply e; show qq.val ≤ count.val; rw [hq, hc]; simpa using h
      exact (spec_ok _).2 (by simp [Gives, Links.hold, c', e', P])
  · intro j it it' cnt _ hj e hc
    have hj' : j.val < g.n := by rwa [hn] at hj
    unfold echo.Links.hold_loop.body
    simp only [e, bind_tc_ok, tl]
    have hjb : j.val < k.back.val.length := by omega
    have hjh : j.val < k.heard.val.length := by omega
    step as ⟨a, ha⟩
    simp only [lift, bind_tc_ok]
    have e1 : (UScalar.cast .U8 k.me).val = k.me.val := u8_cast_val _ (by omega)
    have e2 : (UScalar.cast .U8 j).val = j.val := u8_cast_val _ (by omega)
    step as ⟨i5, hi5⟩
    step with label_tag_spec U.runs as ⟨v, hv, hl⟩
    step as ⟨i, hi⟩
    apply spec_bind (Pₘ := fun r : Usize × core.ops.range.Range Usize => r.2 = it' ∧ r.1.val = cnt.val + if P j.val then 1 else 0)
    · split
      · rename_i c1
        simp only [bne_iff_ne, ne_eq] at c1
        have c1' : j.val + 1 ≠ k.me.val := fun h => c1 (UScalar.eq_of_val_eq (by rw [hi]; exact h))
        step as ⟨b, hb⟩
        split
        · rename_i c2
          step as ⟨i1', hi1'⟩
          step as ⟨i2, hi2⟩
          step as ⟨i3, hi3⟩
          step as ⟨s, hs⟩
          step with equal_spec U.runs as ⟨b1, hb1⟩
          have key : b1 = true ↔ P j.val := by
            rw [hb1, deref_val, hv, hs, e1, hi5, e2, ha]
            simp only [P, Links.Counts, linksOf, arrays_get _ _ hjb, getElem!_pos k.back.val j.val hjb,
              getElem!_pos k.heard.val j.val hjh, ← hb, c2]
            rw [slice_eq_cut, hi1', hi3, hi2, bytes_cut, show 32 * (j.val + 1) - 32 * j.val = 32 by omega]
            simp [c1']
          split
          · rename_i c3
            step as ⟨cnt1, hcnt⟩
            simp [hcnt, key.1 c3]
          · rename_i c3
            simp only [bind_tc_ok]
            exact (spec_ok _).2 ⟨rfl, by simp [show ¬ P j.val from fun h => c3 (key.2 h)]⟩
        · rename_i c2
          have : ¬ P j.val := fun h => c2 (by
            have h2 := h.2.1; simp only [linksOf, getElem!_pos k.heard.val j.val hjh] at h2; rw [hb]; exact h2)
          exact (spec_ok _).2 ⟨rfl, by simp [this]⟩
      · rename_i c1
        simp only [bne_iff_ne, ne_eq, not_not] at c1
        have c1' : j.val + 1 = k.me.val := by rw [← hi, c1]
        exact (spec_ok _).2 ⟨rfl, by simp [P, Links.Counts, linksOf, c1']⟩
    · rintro ⟨c1, it2⟩ ⟨rfl, h1⟩
      simp only [uncurry_apply_pair]
      apply spec_bind (wipe_u8 v)
      intro _ _
      refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
      dsimp only at h1
      split at h1 <;> omega
  · intro it it' cnt e
    unfold echo.Links.hold_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
@[step] theorem session_on_spec (h : GroupIs grp g) (s : echo.Session) :
    echo.Session.on s grp ⦃ r => Gives id id (fun _ => bytes s.group.val = g.mark) r ((sessionOf s).on g) ⦄ := by
  unfold echo.Session.on
  step with group_name_spec h as ⟨a, ha⟩
  rw [array_eq]
  simp only [bind_tc_ok]
  have key : s.group = a ↔ bytes s.group.val = g.mark := by
    rw [← ha, bytes_inj]; exact ⟨fun e => e ▸ rfl, fun e => Aeneas.Std.Array.ext _ _ e⟩
  by_cases c : s.group = a
  · simp only [c, decide_true, if_true]
    exact (spec_ok _).2 ⟨by simp [Session.on, sessionOf, key.1 c], ha⟩
  · simp only [c, decide_false, if_false, Bool.false_eq_true]
    exact (spec_ok _).2 (by simp [Gives, Session.on, sessionOf, show ¬ bytes s.group.val = g.mark from fun e => c (key.2 e)])
@[step] theorem sign_spec [X : Ext] (hX : Runs X O) (id' : nilas.certificate.Identity) (ctx m : Slice U8) (rnd : A32) (lab : String)
    (hc : bytes ctx.val = label lab) (hl : ctx.val.length ≤ 255)
    (free : ¬ (label lab = label "nilas/vouch" ∨ label lab = label "nilas-87/vouch")) : keygen.sign id' ctx m rnd ⦃ r =>
      Gives id (fun v : alloc.vec.Vec U8 => bytes v.val) (fun v => v.val.length ≤ 4627) r
        ((identityOf id').sign O lab (bytes m.val) (bytes rnd.val)) ⦄ := by
  unfold keygen.sign
  step with Refine.Nilas.identity_sign_spec hX.nilas id' ctx m rnd (hc ▸ free) as ⟨r, hr⟩
  rw [if_pos hl, hc, show Rust.fixed 32 rnd.val = fix 32 (bytes rnd.val) from rfl] at hr
  simp only [Identity.sign, identityOf]
  generalize h : O.sign (Refine.Nilas.setNo id'.set) (bytes id'.secret.val) (Nilas.formatted (label lab) (bytes m.val))
    (fix 32 (bytes rnd.val)) = o at hr ⊢
  rcases o with _ | σ <;> rcases r with v | k
  · exact absurd hr id
  · exact (spec_ok _).2 (by simp [Gives])
  · refine (spec_ok _).2 ⟨by simp [hr], ?_⟩
    have := hX.made _ _ _ _ σ h; rw [← hr, bytes_length] at this; exact this
  · exact absurd hr id
@[step] theorem one_time_spec [X : Ext] (hX : Runs X O) (seed : Slice U8) (h : seed.val.length = 32) :
    keygen.one_time seed ⦃ r =>
      Gives id identityOf (fun k => k.public.val.length = 2592) r (oneTime O (bytes seed.val)) ⦄ := by
  unfold keygen.one_time
  apply spec_bind (Refine.Nilas.salt_from_spec seed 0#usize (by simp [h]))
  intro copy hc
  apply spec_bind (Refine.Nilas.from_seed_spec hX.nilas mldsa.params.Set.MlDsa87 copy)
  rintro o ⟨ho, hs⟩
  step
  rw [show Refine.Nilas.setNo mldsa.params.Set.MlDsa87 = 87 from rfl, hc,
    show (bytes seed.val).drop (0#usize).val = bytes seed.val from rfl] at ho
  simp only [oneTime, ← ho]
  rcases o with _ | k
  · exact (spec_ok _).2 (by simp [Gives])
  · have hs' := hs k rfl
    refine (spec_ok _).2 ⟨by simp [identityOf, hs', Refine.Nilas.setNo, Refine.Nilas.setNum], ?_⟩
    have := hX.once _ _ (by rw [← ho]; rfl)
    simpa using this
@[step] theorem statement_spec (h : GroupIs grp g) (hw : Wide) (pk : Slice U8) (τ : nilas.certificate.Terms)
    (hp : pk.val.length ≤ 2 ^ 60) (ht : τ.note.val.length ≤ 2 ^ 60) :
    card.statement grp pk τ ⦃ r => bytes r.val = statement g (bytes pk.val) (terms τ) ⦄ := by
  have big := usize_big
  have w : 2 ^ 62 ≤ Usize.max := hw
  have hh : grp.list.hash.val.length = 64 := grp.list.hash.property
  unfold card.statement
  simp only [lift, bind_tc_ok]
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  have := Refine.Nilas.terms_encode_spec τ (by omega)
  step as ⟨v2, hv2, hl2⟩
  have hl : v1.val.length + v2.deref.val.length ≤ Usize.max := by
    simp only [deref_val, hl2, hv1, List.length_append, hv, to_slice_val, hh]; omega
  step as ⟨r, hr⟩
  rw [hr, bytes_append, deref_val, hv2, hv1, bytes_append, hv, to_slice_val, h.h]
  rfl
@[step] theorem vouched_spec [X : Ext] (U : Under X O grp g) (l : U8) (m σ : Slice U8) (h1 : 1 ≤ l.val) (hn : l.val ≤ g.n) :
    card.vouched grp l m σ ⦃ b => b = true ↔ g.Signed O l.val "range-keys/vouch" (bytes m.val) (bytes σ.val) ⦄ := by
  unfold card.vouched
  step with list_key_spec U.group as ⟨s, hs⟩
  simp only [lift, bind_tc_ok]
  have lv : (card.VOUCH.to_slice.val).length ≤ 255 := by rw [to_slice_val]; unfold card.VOUCH; decide
  step with verify_spec U.runs as ⟨b, hb⟩
  rw [hb, Group.Signed, hs, U.group.set, show bytes card.VOUCH.to_slice.val = label "range-keys/vouch" by
    rw [to_slice_val]; unfold card.VOUCH; decide]
@[step] theorem spot_values_spec [X : Ext] (U : Under X O grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (deal : A64) (i : U8)
    (v : Slice U32) (out : alloc.vec.Vec U32) (hv : Red v.val) (ho : Red out.val) (hl : 1314 * (shapeOf sh).lots g ≤ v.val.length)
    (hb : out.val.length ≤ 2 ^ 60) : keygen.spot_values grp sh deal i v out ⦃ r => Red r.val ∧
      r.val.length = out.val.length + (17 * (shapeOf sh).spares + 2) ∧
      fq r.val = fq out.val ++ spotValues O g (shapeOf sh) (bytes deal.val) i.val (fq v.val) ⦄ := by
  have hg := U.group.ok
  obtain ⟨-, -, -, -, -, -, -, -, k2, k3, -⟩ := sizes hg hs
  have big := usize_big
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  unfold keygen.spot_values
  step with sort_spec U sh hs as ⟨s, hs'⟩
  obtain ⟨-, f2, -, -, -, -, f7⟩ := sort_facts (O := O) hg hs (bytes deal.val) i.val
  rw [← hs'] at f2 f7
  simp only at f2 f7
  have hspl : s.spare.val.length = (shapeOf sh).spares := by simpa using f2
  have hsp : ∀ x ∈ s.spare.val, x.val < (shapeOf sh).lots g := fun x hx => (f7 x.val).1 (List.mem_map_of_mem hx) |>.1
  have hsp' : ∀ j < s.spare.val.length, (s.spare.val[j]!).val < (shapeOf sh).lots g := fun j hj =>
    hsp _ (by rw [getElem!_pos s.spare.val j hj]; exact List.getElem_mem hj)
  have spl : (shapeOf sh).spares < 2048 := by
    obtain ⟨-, -, h3, h4⟩ := hs; simp only [shapeOf] at h3 h4; simp only [Shape.spares, shapeOf]; omega
  have tl2 : shape.SPOT_TESTS = 2#usize := by unfold shape.SPOT_TESTS; rfl
  have tl : shape.SEED = 17#usize := by unfold shape.SEED; rfl
  unfold keygen.spot_values_loop0
  apply spec_bind (fold_loop _ (fun o : alloc.vec.Vec U32 => fq o.val)
    (fun acc j => acc ++ cut (fq v.val) (1314 * (s.spare.val[j]!).val) 17)
    (fun j o => o.val.length = out.val.length + 17 * j ∧ Red o.val) 0#usize (alloc.vec.Vec.len s.spare) out
    (by simp) ⟨by simp, ho⟩ ?_ ?_)
  · rintro out1 ⟨h1, h2, h3⟩
    rw [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, alloc.vec.Vec.len_val, foldl_append_range'] at h1
    simp only [alloc.vec.Vec.len_val] at h2
    rw [tl2]
    have := weight_count_spec 2#usize (alloc.vec.Vec.len s.spare) (by simp [hspl]; omega) (by simp [hspl]; omega)
    step as ⟨i2, hi2⟩
    simp only [alloc.vec.Vec.len_val, hspl, show (2#usize : Usize).val = 2 from rfl] at hi2
    step with label_spot_spec U.runs as ⟨wt, hw1, hw2, hw3⟩
    unfold keygen.spot_values_loop1
    refine spec_mono (fold_loop _ (fun o : alloc.vec.Vec U32 => fq o.val)
      (fun acc r => acc ++ [score (fq v.val) (nats s.spare.val) 17 (fq wt.val) r])
      (fun j o => o.val.length = out1.val.length + j ∧ Red o.val) 0#usize 2#usize out1 (by simp) ⟨by simp, h3⟩ ?_ ?_) ?_
    · intro r it it' o _ hr e ⟨ho1, ho2⟩
      unfold keygen.spot_values_loop1.body
      simp only [e, bind_tc_ok, tl]
      have := score_spec v (alloc.vec.Vec.deref s.spare) 17#usize (alloc.vec.Vec.deref wt) r hv (by simpa [deref_val] using hw1) (by simp)
        (fun x hx => by have := hsp x (by simpa using hx); omega)
        (by simp only [deref_val, hw2, hi2]; have : r.val < 2 := hr; nlinarith)
      step as ⟨y, hy1, hy2⟩
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · rw [ho', fq_append]; simp [fq, hy2, deref_val]
      · simp [ho', ho1]; omega
      · rw [ho']; exact Red.append ho2 (fun z hz => by simp only [List.mem_singleton] at hz; rw [hz]; exact hy1)
    · intro it it' o e
      unfold keygen.spot_values_loop1.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 rfl
    · rintro r ⟨r1, r2, r3⟩
      rw [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, show (2#usize : Usize).val = 2 from rfl,
        foldl_snoc_range, h1] at r1
      refine ⟨r3, ?_, ?_⟩
      · simp [r2, h2, hspl]; omega
      · rw [r1, List.append_assoc, spotValues]
        congr 1
        rw [← hs']
        simp only
        congr 1
        · have := flatMap_range_get (nats s.spare.val) (fun a => cut (fq v.val) (1314 * a) 17)
          rw [nats_length] at this
          rw [← this, ← List.range_eq_range', show s.spare.length = s.spare.val.length from rfl]
          refine List.flatMap_congr fun j _ => ?_
          rw [nats_get]
        · rw [hw3, hi2, nats_length, hspl]
  · intro j it it' o _ hj e ⟨ho1, ho2⟩
    have hj' : j.val < s.spare.val.length := by simpa using hj
    unfold keygen.spot_values_loop0.body
    simp only [e, bind_tc_ok, tl]
    have hx := hsp' j.val hj'
    step as ⟨x, hx1⟩
    have hxb : x.val < (shapeOf sh).lots g := by rw [hx1, ← getElem!_pos s.spare.val j.val hj']; exact hx
    step with lot_len as ⟨l1, hl1⟩
    step as ⟨i2, hi2⟩
    step as ⟨x', hx'⟩
    step with lot_len as ⟨l2, hl2⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have hxv : x = x' := by rw [hx1, hx']
    have hb2 : i6.val ≤ v.val.length := by rw [hi6, hi5, hl2, ← hxv]; nlinarith
    have hb1 : i2.val ≤ i6.val := by rw [hi6, hi5, hl2, hi2, hl1, ← hxv]; omega
    apply spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i2, i6⟩ v hb1 hb2)
    rintro sl ⟨hsl, hsl2⟩
    simp only at hsl hsl2
    have hsl3 : sl.val.length = 17 := by rw [show sl.val.length = sl.length from rfl, hsl2, hi6, hi5, hi2, hl1, hl2, ← hxv]; omega
    apply spec_bind (extend_spec' core.clone.CloneU32 (fun _ => rfl) o sl (by rw [hsl3, ho1]; omega))
    intro o' ho'
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [ho', fq_append, hsl, slice_eq_cut, fq_cut, hi2, hl1, hi6, hi5, hl2, ← hxv, hx1, ← getElem!_pos s.spare.val j.val hj']
      congr 2; omega
    · simp only [ho', List.length_append, hsl3, ho1]; ring
    · rw [ho']; exact Red.append ho2 (by rw [hsl, slice_eq_cut]; exact hv.cut _ _)
  · intro it it' o e
    unfold keygen.spot_values_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.RangeKeys
