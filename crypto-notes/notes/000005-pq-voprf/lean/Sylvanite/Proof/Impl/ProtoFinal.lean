import Meta.Num
import Sylvanite.Proof.Impl.ProtoSel
import Sylvanite.Spec.Code.ProtoSpec
import Sylvanite.Proof.Impl.ProtoPow
import Sylvanite.Proof.Math.Protocol.Bytes.FactsVal
/-! Finalize. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem all_in_image_spec (h : Ctx.WF cx C) (y : Slice _) {n : ℕ} {f : Fin n → P.F}
    (hy : Fps P.p y.val f) :
    client.all_in_image cx y ⦃ r => r = 0#u64 ↔ ∃ i, f i ^ P.l ≠ 1 ⦄ := by
  unfold client.all_in_image
  step with order_all_spec h y hy as ⟨w, hw⟩
  unfold client.all_in_image_loop
  have hl := hw.len
  apply WP.spec_mono (count_loop _ n (fun i (r : U64) =>
    r.val = if ∀ j : Fin n, j.val < i → f j ^ P.l = 1 then 1 else 0) _ (by simp) ?_ ?_)
  · intro r hr
    rw [show r = 0#u64 ↔ r.val = 0 from ⟨fun e => by rw [e]; rfl, fun e => by scalar_tac⟩, hr]
    split_ifs with c
    · simpa using fun i => c i i.2
    · simpa using by_contra fun c' => c fun j _ => by push Not at c'; exact c' j
  · intro s i hi hs
    dsimp only
    unfold client.all_in_image_loop.body
    rw [if_pos (by scalar_tac)]
    step as ⟨a, ha⟩
    step with fp_eq_spec h.fc (hw.nth hi ha) h.fc.one as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨i1, hi1⟩
    refine ⟨_, _, rfl, hi1, ?_⟩
    have e : (∀ j : Fin n, j.val < i.val + 1 → f j ^ P.l = 1) ↔
        (∀ j : Fin n, j.val < i.val → f j ^ P.l = 1) ∧ f ⟨i, hi⟩ ^ P.l = 1 :=
      ⟨fun c => ⟨fun j hj => c j (by omega), c _ (by simp)⟩, fun c j hj => by
        by_cases d : j.val < i.val
        · exact c.1 j d
        · obtain rfl : j = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
          exact c.2⟩
    rw [hc, UScalar.val_and, hs, hb]
    simp only [e]
    by_cases c1 : ∀ j : Fin n, j.val < i.val → f j ^ P.l = 1 <;>
      by_cases c2 : f ⟨i, hi⟩ ^ P.l = 1
    · rw [if_pos c1, if_pos c2, if_pos ⟨c1, c2⟩]; rfl
    · rw [if_pos c1, if_neg c2, if_neg (fun c => c2 c.2)]; rfl
    · rw [if_neg c1, if_pos c2, if_neg (fun c => c1 c.1)]; rfl
    · rw [if_neg c1, if_neg c2, if_neg (fun c => c1 c.1)]; rfl
  · intro s i hi
    dsimp only
    unfold client.all_in_image_loop.body
    rw [if_neg (by scalar_tac)]

theorem products_spec (h : Ctx.WF cx C) (a b : Slice _) {n : ℕ} {f g : Fin n → P.F}
    (ha : Fps P.p a.val f) (hb : Fps P.p b.val g) :
    client.products cx a b ⦃ r => Fps P.p r.val fun i => f i * g i ⦄ := by
  unfold client.products client.products_loop
  have hl := ha.len
  have hl' := hb.len
  have hm := a.property
  apply WP.spec_mono (count_loop _ n (fun i (r : alloc.vec.Vec _) =>
    FpsTo P.p (fun i => f i * g i) i r.val) _ (FpsTo.nil _) ?_ ?_)
  · exact fun r hr => hr.full
  · intro s i hi hs
    have := hs.1
    dsimp only
    unfold client.products_loop.body
    rw [if_pos (by scalar_tac)]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step with fp_mul_spec h.fc (ha.nth hi hx) (hb.nth hi hy) as ⟨e, he⟩
    step as ⟨o, ho⟩
    step as ⟨i1, hi1⟩
    exact ⟨_, _, rfl, hi1, ho ▸ hs.snoc hi he⟩
  · intro s i hi
    dsimp only
    unfold client.products_loop.body
    rw [if_neg (by scalar_tac)]

theorem unblind_spec (h : Ctx.WF cx C) (y bl : Slice _) {f : Fin P.nMain → P.F} {g : P.Slot → P.F}
    (hy : Fps P.p y.val f) (hb : Fps P.p bl.val g) :
    client.unblind cx y bl ⦃ r => Fps P.p r.val fun i => f i / P.chi (g (P.main i)) ⦄ := by
  unfold client.unblind
  have hl := hy.len
  have hl' := hb.len
  dsimp only
  step as ⟨s, s1, s2⟩
  step with chi_all_spec h s (hb.mains (by rw [s1, ← hl]; rfl)) as ⟨v, hv⟩
  step with inv_image_all_spec h v.deref (by rwa [deref_val]) as ⟨w, hw⟩
  apply WP.spec_mono (products_spec h y w.deref hy (by rwa [deref_val]))
  intro r hr
  simpa only [div_eq_mul_inv] using hr

theorem selected_spec (E : Env) (f : Slice _) (src : Slice U32) {F : Fin E.P.nMain → E.P.F} {sel}
    (hf : Fps E.P.p f.val F) (hs : E.SrcRep src.val sel) :
    client.selected E.cx f src ⦃ r => ∃ g : E.P.Slot → E.P.F, Fps E.P.p r.val g ∧
      ∀ j, g (E.P.chk j) = ((sel j).map F).getD 1 ⦄ := by
  unfold client.selected client.selected_loop
  have hl := hs.length
  have hsm := E.wf.num.small
  let g : E.P.Slot → E.P.F := fun j =>
    if c : src.val[j.val]!.val < E.P.nMain then F ⟨_, c⟩ else 1
  apply WP.spec_mono (count_loop _ (E.P.nMain + E.P.nChk) (fun i (r : alloc.vec.Vec _) =>
    FpsTo E.P.p g i r.val) _ (FpsTo.nil _) ?_ ?_)
  · refine fun r hr => ⟨g, hr.full, fun j => ?_⟩
    have e := hs.chk j
    cases c : sel j with
    | none => rw [c] at e; exact dif_neg (by rw [e]; simp)
    | some i =>
      rw [c] at e
      exact (dif_pos (by rw [e]; exact i.2)).trans (congrArg F (Fin.ext e))
  · intro s i hi hs
    have := hs.1
    dsimp only
    unfold client.selected_loop.body
    rw [if_pos (by scalar_tac)]
    step with idx_spec as ⟨a, ha⟩
    step with cpick_spec E.cx f a _ hf (by omega) E.wf.fc.one as ⟨b, hb⟩
    step as ⟨o, ho⟩
    step as ⟨i1, hi1⟩
    subst ha
    exact ⟨_, _, rfl, hi1, ho ▸ hs.snoc hi hb⟩
  · intro s i hi
    dsimp only
    unfold client.selected_loop.body
    rw [if_neg (by scalar_tac)]

theorem fold_chi_mul (a b : Fin P.nChk → P.F) (γ) :
    P.chi (P.fold a γ) * P.fold b γ = P.fold (fun j => P.chi (a j) * b j) γ := by
  simp only [Params.fold, Params.chi, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow,
    ← pow_mul, mul_comm]

theorem expected_spec (h : Ctx.WF cx C) (bl sel : Slice _) (out : alloc.vec.Vec U8)
    {a b : P.Slot → P.F} (ha : Fps P.p bl.val a) (hb : Fps P.p sel.val b) (hl : out.length ≤ 2 ^ 20) :
    client.expected cx bl sel out ⦃ r => bytesV r.val = bytesV out.val ++
      encFs (P.fold fun j => P.chi (a (P.chk j)) * b (P.chk j)) ⦄ := by
  unfold client.expected
  step with ctx_folds_spec h bl ha as ⟨u, hu⟩
  step with chi_all_spec h u.deref (by rwa [deref_val]) as ⟨v, hv⟩
  step with ctx_folds_spec h sel hb as ⟨w, hw⟩
  step with products_spec h v.deref w.deref (by rwa [deref_val]) (by rwa [deref_val]) as ⟨x, hx⟩
  apply WP.spec_mono (put_fps_spec h x.deref _ (by rwa [deref_val]) (nGrp_le h) hl)
  intro r hr
  simpa only [fold_chi_mul] using hr

theorem outputs_spec (h : Ctx.WF cx C) (st : client.State) (f : Slice _) {F : Fin P.nMain → P.F}
    {xs : Fin P.nMain → List Byte} (hf : Fps P.p f.val F)
    (hin : st.inputs.val.map (fun v => bytesV v.val) = List.ofFn xs) :
    client.outputs cx st f ⦃ r => r.val.map digestV = List.ofFn fun i =>
      C.hf hashFn 2 0 [encD (digestV st.kid), bytesV st.info.val, xs i, encF (F i)] ⦄ := by
  unfold client.outputs client.outputs_loop
  have hl := hf.len
  have hsm := h.num.small
  have li : st.inputs.val.length = P.nMain := by simpa using congrArg List.length hin
  apply WP.spec_mono (count_loop _ P.nMain (fun i (r : alloc.vec.Vec _) => r.val.map digestV =
    (List.ofFn fun i : Fin P.nMain =>
      C.hf hashFn 2 0 [encD (digestV st.kid), bytesV st.info.val, xs i, encF (F i)]).take i) _
      (by simp) ?_ ?_)
  · exact fun r hr => by rw [hr, take_ofFn_all]
  · intro s i hi hr
    have l := congrArg List.length hr
    simp only [List.length_map, List.length_take, List.length_ofFn] at l
    dsimp only
    unfold client.outputs_loop.body
    rw [if_pos (by scalar_tac)]
    step as ⟨v, hv⟩
    step as ⟨a, ha⟩
    step with output_spec h st.kid _ _ (hf.nth hi ha) as ⟨d, hd⟩
    step as ⟨o, ho⟩
    step as ⟨i1, hi1⟩
    refine ⟨_, _, rfl, hi1, ?_⟩
    have e : bytesV v.val = xs ⟨i, hi⟩ := by
      have := congrArg (·[i.val]?) hin
      simp only [List.getElem?_map, List.getElem?_ofFn] at this
      rw [List.getElem?_eq_getElem (by omega), dif_pos hi] at this
      rw [hv]; exact Option.some.inj this
    rw [ho, List.map_append, hr, take_ofFn_succ _ hi, List.map_singleton, hd, deref_val, deref_val, e]
  · intro s i hi
    dsimp only
    unfold client.outputs_loop.body
    rw [if_neg (by scalar_tac)]

theorem check_ok_spec (E : Env) (st : client.State) {cs} (hs : E.StateRep st cs) (f : Slice _)
    (resp : Slice U8) {y : Fin E.P.nMain → E.P.F} (hf : Fps E.P.p f.val (E.S.unblind cs y))
    (hl : resp.length = num(fpBytes) * E.P.nMain + num(digestBytes)) (hy : (bytesV resp.val).take (num(fpBytes) * E.P.nMain) = encFs y) :
    client.check_ok E.cx st f resp ⦃ b => b = true ↔ bytesV resp.val = encFs y ++
      encD (E.H (.inl (.inl (.hc cs.kid cs.tag cs.ct y (E.S.expected cs y))))) ⦄ := by
  have h := E.wf
  have hsm := h.num.small
  have h1 := h.num.nMain
  unfold client.check_ok params.FP_BYTES
  step as ⟨ny, hny⟩
  have e : ny.val = num(fpBytes) * E.P.nMain := by scalar_tac
  step as ⟨s, hs1, ls1⟩
  step as ⟨yz, hyz⟩
  have e1 : bytesV yz.val = encFs y := by
    rw [← hy, ← e, show yz.val = s.val by rw [hyz]; rfl, hs1]
    simp [bytesV, List.slice, List.map_take]
  have l1 := congrArg List.length e1
  rw [length_bytesV, length_encFs] at l1
  obtain ⟨v, ev, g, hg1, hg2⟩ := WP.spec_imp_exists
    (selected_spec E f st.src.deref hf (by rw [deref_val]; exact hs.src))
  rw [ev, bind_tc_ok]
  step with expected_spec h st.blind.deref v.deref yz (by rw [deref_val]; exact hs.blind)
    (by rw [deref_val]; exact hg1) (by scalar_tac) as ⟨yz1, hyz1⟩
  step as ⟨s4, hs4, ls4⟩
  have sp : bytesV resp.val = encFs y ++ bytesV s4.val := by
    rw [← hy, hs4, e]
    simp [bytesV, List.slice, List.map_drop, List.take_of_length_le]
  step with bytes_to_words_spec' as ⟨o, ho1, ho2⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]
    refine ⟨by simp, fun c => ?_⟩
    obtain ⟨w, hw, -⟩ := ho2 _ (List.append_cancel_left (sp.symm.trans c))
    cases hw
  | some hc =>
  have hw := ho1 hc rfl
  have l2 := congrArg List.length hw
  rw [length_bytes, length_wordsV, length_bytesV] at l2
  have l3 : hc.val.length = num(digestWords) := by
    have := congrArg List.length sp
    rw [List.length_append, length_bytesV, length_bytesV, length_encFs] at this
    simp only [Slice.length] at hl
    omega
  dsimp only
  step with check_spec h as ⟨a, ha⟩
  step with digest_at_spec hc.deref (by simp only [Slice.length, deref_val]; omega) as ⟨a1, ha1⟩
  rw [deref_val, List.take_of_length_le (by rw [length_wordsV]; omega)] at ha1
  apply WP.spec_mono (digest_eq_spec a a1)
  intro b hb
  have ex : (E.P.fold fun j => E.P.chi (cs.blind (E.P.chk j)) * g (E.P.chk j)) = E.S.expected cs y := by
    simp only [hg2]; rfl
  rw [hb, ha, deref_val, deref_val, deref_val, hyz1, e1, hs.kid, hs.info, hs.ct, E.eqs.hc cs.kid cs.tag cs.ct y (E.S.expected cs y),
    sp, ← hw,
    ← ha1, List.append_cancel_left_eq, ← ex]
  exact ⟨fun c => congrArg encD c.symm, fun c => (List.ofFn_injective (bytes_injective c)).symm⟩

open Classical in
theorem Env.val_finalize (E : Env) (cs : E.S.ClientState) (rs : E.S.Response) :
    (E.Z.lift (E.S.finalize cs rs)).val E.H = some (
      if (∀ i, rs.y i ^ E.P.l = 1) ∧ rs.hc = (if E.P.nChk = 0 then none else
        some (E.H (.inl (.inl (.hc cs.kid cs.tag cs.ct rs.y (E.S.expected cs rs.y))))))
      then some fun i => E.H (.inl (.inl (.h2 cs.kid cs.tag (cs.inputs i) (E.S.unblind cs rs.y i))))
      else none) := by
  have hf : (Suite.forFin fun i => Suite.hash (S := E.S)
      (.h2 cs.kid cs.tag (cs.inputs i) (E.S.unblind cs rs.y i))).val (Seeding.induced E.H) =
      some fun i => E.H (.inl (.inl (.h2 cs.kid cs.tag (cs.inputs i) (E.S.unblind cs rs.y i)))) :=
    Suite.val_forFin fun _ => rfl
  have ha : (E.S.accept cs rs).val (Seeding.induced E.H) = some (decide
      ((∀ i, rs.y i ^ E.P.l = 1) ∧ rs.hc = (if E.P.nChk = 0 then none else
        some (E.H (.inl (.inl (.hc cs.kid cs.tag cs.ct rs.y (E.S.expected cs rs.y)))))))) := by
    unfold Suite.accept
    split_ifs with c1 c2 c3 c3
    · obtain ⟨i, hi⟩ := c1
      exact congrArg some (decide_eq_false fun c => hi (c.1 i)).symm
    · obtain ⟨i, hi⟩ := c1
      exact congrArg some (decide_eq_false fun c => hi (c.1 i)).symm
    all_goals first
      | exact absurd ‹E.S.P.nChk = 0› ‹_›
      | exact absurd ‹E.P.nChk = 0› ‹_›
      | exact congrArg some (decide_eq_decide.2
          ⟨fun e => ⟨fun i => by_contra fun c => c1 ⟨i, c⟩, e⟩, fun e => e.2⟩)
  rw [Seeding.val_lift, Suite.finalize, Comp.val_bind, ha, Option.bind_some]
  simp only [decide_eq_true_eq]
  split_ifs
  all_goals first | rfl | exact (Comp.val_map ..).trans (congrArg (Option.map some) hf)

theorem encFs_inj (h : Ctx.WF cx C) {n : ℕ} {v : List (fp.Fp num(limbs)#usize)} {x y : Fin n → P.F}
    (hx : Fps P.p v x) (hy : Fps P.p v y) : x = y := by
  funext i
  have a := (hx.rep i (hx.len ▸ i.2)).eq
  have b := (hy.rep i (hx.len ▸ i.2)).eq
  exact mul_right_cancel₀ (two_pow_ne h.fc _) (a.symm.trans b)

theorem finalize (E : Env) : E.FinalizeSpec := by
  intro st cs resp hs
  have h := E.wf
  have hsm := h.num.small
  have h1 := h.num.nMain
  have h2 := h.num.slots
  have enc : ∀ rs : E.S.Response, bytesV resp.val = E.C.encResponse E.N rs →
      (bytesV resp.val).take (num(fpBytes) * E.P.nMain) = encFs (P := E.P) rs.y ∧
      resp.length = num(fpBytes) * E.P.nMain + if rs.hc = none then 0 else num(digestBytes) := fun rs e => by
    refine ⟨e ▸ List.take_left' (length_encFs _), ?_⟩
    have := congrArg List.length e
    rw [length_bytesV, Consts.encResponse, List.length_append, length_encFs] at this
    cases c : rs.hc <;> rw [c] at this
    · exact this
    · exact this.trans (congrArg _ (length_encD _))
  have fail : ∀ {e}, (∀ rs : E.S.Response, bytesV resp.val = E.C.encResponse E.N rs →
      ¬ ((∀ i, rs.y i ^ E.P.l = 1) ∧ rs.hc = (if E.P.nChk = 0 then none else
        some (E.H (.inl (.inl (.hc cs.kid cs.tag cs.ct rs.y (E.S.expected cs rs.y)))))))) →
      (IsOk (α := alloc.vec.Vec (Array U64 num(digestWords)#usize)) (.Err e) →
        ∃ rs, bytesV resp.val = E.C.encResponse E.N rs) ∧
      ∀ rs, bytesV resp.val = E.C.encResponse E.N rs →
        Computes E.H (E.Z.lift (E.S.finalize cs rs)) (fun (a : alloc.vec.Vec (Array U64 num(digestWords)#usize)) b =>
          a.val.map digestV = List.ofFn b) (.Err e) := fun c =>
    ⟨fun ⟨_, e⟩ => (by cases e), fun rs e => ⟨none, by rw [E.val_finalize, if_neg (c rs e)], trivial⟩⟩
  unfold client.finalize
  step with response_len_spec h as ⟨n, hn⟩
  split
  · simp only [WP.spec_ok]
    refine fail fun rs e c => ?_
    have := (enc rs e).2
    rw [c.2] at this
    by_cases c0 : E.P.nChk = 0 <;> simp only [c0, if_true, if_false, reduceCtorEq] at this hn <;>
      scalar_tac
  have hl : resp.length = n.val := by scalar_tac
  step with get_fps_spec h resp _ h1 (by omega) as ⟨o, ho1, ho2⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]
    refine fail fun rs e _ => ?_
    obtain ⟨_, c, -⟩ := ho2 _ (enc rs e).1
    cases c
  | some v =>
  obtain ⟨y, hy1, hy2⟩ := ho1 v rfl
  have ys : ∀ rs : E.S.Response, bytesV resp.val = E.C.encResponse E.N rs → rs.y = y := fun rs e => by
    obtain ⟨_, c, c'⟩ := ho2 _ (enc rs e).1
    cases c
    exact encFs_inj h c' hy1
  dsimp only
  step with all_in_image_spec h v.deref (f := y) (by rwa [deref_val]) as ⟨a, ha⟩
  split
  · simp only [WP.spec_ok]
    obtain ⟨i, hi⟩ := ha.1 ‹_›
    exact fail fun rs e c => hi (ys rs e ▸ c.1 i)
  have im : ∀ i, y i ^ E.P.l = 1 := fun i => by_contra fun c => ‹¬ a = _› (ha.2 ⟨i, c⟩)
  step with unblind_spec h v.deref st.blind.deref (f := y) (g := cs.blind) (by rwa [deref_val])
    (by rw [deref_val]; exact hs.blind) as ⟨f, hf⟩
  have hf' : Fps E.P.p f.deref.val (E.S.unblind cs y) := by rw [deref_val]; exact hf
  obtain ⟨out, eo, ho⟩ := WP.spec_imp_exists (outputs_spec h st f.deref hf' hs.inputs)
  have good : ∀ hc, bytesV resp.val = E.C.encResponse E.N ⟨y, hc⟩ →
      hc = (if E.P.nChk = 0 then none else
        some (E.H (.inl (.inl (.hc cs.kid cs.tag cs.ct y (E.S.expected cs y)))))) →
      (IsOk (.Ok out) → ∃ rs, bytesV resp.val = E.C.encResponse E.N rs) ∧
      ∀ rs, bytesV resp.val = E.C.encResponse E.N rs →
        Computes E.H (E.Z.lift (E.S.finalize cs rs)) (fun (a : alloc.vec.Vec (Array U64 num(digestWords)#usize)) b =>
          a.val.map digestV = List.ofFn b) (.Ok out) := fun hc e c => by
    refine ⟨fun _ => ⟨_, e⟩, fun rs e' => ?_⟩
    obtain ⟨y', hc'⟩ := rs
    obtain rfl : y' = y := ys _ e'
    have t := List.append_cancel_left (e.symm.trans e')
    obtain rfl : hc = hc' := by
      have l := congrArg List.length t
      cases hc <;> cases hc'
      · rfl
      · exact absurd (l.trans (length_encD _)) (show (0 : ℕ) ≠ num(digestBytes) by decide)
      · exact absurd (l.symm.trans (length_encD _)) (show (0 : ℕ) ≠ num(digestBytes) by decide)
      · exact congrArg some (List.ofFn_injective (bytes_injective t))
    refine ⟨_, by rw [E.val_finalize, if_pos ⟨im, c⟩], ?_⟩
    show out.val.map digestV = _
    rw [ho, hs.kid, hs.info]
    exact congrArg List.ofFn (funext fun i => (E.eqs.h2 ..).symm)
  split
  · have c0 : ¬ E.P.nChk = 0 := by scalar_tac
    rw [if_neg c0] at hn
    step with check_ok_spec E st hs f.deref resp hf' (by omega) hy2 as ⟨b, hb⟩
    split
    · rw [eo]
      simp only [bind_tc_ok, WP.spec_ok]
      exact good (some _) (hb.1 ‹_›) (if_neg c0).symm
    · simp only [WP.spec_ok]
      refine fail fun rs e c => ‹¬ b = true› (hb.2 ?_)
      obtain ⟨y', hc'⟩ := rs
      obtain rfl : y' = y := ys _ e
      have c2 := c.2.trans (if_neg c0)
      dsimp only at c2
      subst c2
      exact e
  · have c0 : E.P.nChk = 0 := by scalar_tac
    rw [if_pos c0] at hn
    rw [eo]
    simp only [bind_tc_ok, WP.spec_ok]
    refine good none ?_ (if_pos c0).symm
    rw [List.take_of_length_le (by rw [length_bytesV]; scalar_tac)] at hy2
    exact hy2.trans (List.append_nil _).symm

end Sylvanite.Impl
