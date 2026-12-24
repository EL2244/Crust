import Sylvanite.Solution.Code
/-! A control for `Claim.fault`: BlindEvaluate without its second computation returns what the code returns, so statements on
faultless replies do not tell the two apart, and it releases the result of one wrong computation, against `Tolerant.wrong`. -/
open Aeneas Aeneas.Std sylvanite_core Result
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Witness.Once
open Impl Impl.Api Params Hash

private theorem of_bind {α β} {x : Result α} {f : α → Result β} {y} (h : Std.bind x f = .ok y) :
    ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, (bind_ok a f).symm.trans h⟩
  | vis e k => exact (vis_not_ok ((bind_vis e k f).symm.trans h)).elim
  | div => exact (div_not_ok ((bind_div f).symm.trans h)).elim

/-- The code of `blind_evaluate` with `r.clone()` for `again`; a fault turns the one result `r` into `f r`. -/
def once (f : Buf → Buf) (self : api.Server) (request info : Slice U8) :
    Result (core.result.Result Buf error.ApiError) := do
  let i := Slice.len request
  let i1 ← sizes.min_request self.cx.s
  if i < i1
  then ok (core.result.Result.Err error.ApiError.InvalidRequest)
  else
    let i2 ← sizes.max_request self.cx.s
    let i3 := Slice.len request
    if i2 < i3
    then ok (core.result.Result.Err error.ApiError.InvalidRequest)
    else
      let b ← api.Server.damaged self
      if b
      then ok (core.result.Result.Err error.ApiError.Fault)
      else
        let r ← server.blind_evaluate self.cx self.key info request
        match r with
        | core.result.Result.Ok r1 =>
          if self.check
          then
            let s ← sylvanite_ct.hide_ref self
            let other ← alloc.vec.CloneVec.clone core.clone.CloneU8 (f r1)
            api.Server.conclude s (f r1) other
          else ok (core.result.Result.Ok (f r1))
        | core.result.Result.Err e =>
          let ae ← api.widen e
          ok (core.result.Result.Err ae)

/-- With equal copies `again` repeats the response, whatever else the server holds. -/
theorem again_same {cx} {P : Params} {C : Consts P} (h : Ctx.WF cx C) (srv : api.Server) (hc : srv.cx = cx)
    (hs : srv.key.st = srv.second) {req info r} (e : server.blind_evaluate cx srv.key info req = ok (.Ok r)) :
    srv.again req info = ok r := by
  unfold server.blind_evaluate at e
  obtain ⟨o, eo, e⟩ := of_bind e
  cases o with
  | none => cases ok_injective e
  | some p =>
  obtain ⟨u, v⟩ := p
  obtain ⟨z, ez, e⟩ := of_bind e
  obtain ⟨nw, e1, e⟩ := of_bind e
  obtain ⟨i, e2, e⟩ := of_bind e
  obtain ⟨ct, e3, e⟩ := of_bind e
  obtain ⟨y, ey, e⟩ := of_bind e
  cases ok_injective e
  unfold server.verify_request at eo
  obtain ⟨o, eb, eo⟩ := of_bind eo
  cases o with
  | none => cases ok_injective eo
  | some w =>
  obtain ⟨o1, eg, eo⟩ := of_bind eo
  have : o1 = some (u, v) := by
    cases o1 with
    | none => cases ok_injective eo
    | some p =>
      obtain ⟨u', v'⟩ := p
      obtain ⟨t, -, eo⟩ := of_bind eo
      cases t with
      | Err _ => cases ok_injective eo
      | Ok tw =>
        iterate 6 obtain ⟨_, -, eo⟩ := of_bind eo
        rename_i b
        cases b <;> cases ok_injective eo
        rfl
  subst this
  obtain ⟨o, e', g1, g2⟩ := WP.spec_imp_exists (get_ct_spec h w.deref)
  cases ok_injective (e'.symm.trans eg)
  obtain ⟨c, hcw⟩ := g1 rfl
  obtain ⟨_, _, ⟨⟩, hu, hv⟩ := g2 c hcw
  obtain ⟨o, e', b1, -⟩ := WP.spec_imp_exists (bytes_to_words_spec' req)
  cases ok_injective (e'.symm.trans eb)
  have hb := b1 w rfl
  obtain ⟨nw', e', hnw⟩ := WP.spec_imp_exists (ct_words_spec h)
  cases ok_injective (e'.symm.trans e1)
  have l' := length_ctWords (P := P) c
  have l : ctLen P ≤ (wordsV w.val).length := by
    have := congrArg List.length hcw
    rw [deref_val, List.length_take, l'] at this; omega
  have lb := congrArg List.length hb
  rw [length_bytes, length_bytesV] at lb
  have l3 := ctLen_le h
  have : (8#usize * nw : Result Usize) ⦃ i => i.val = 8 * nw.val ⦄ := by step as ⟨i, hi⟩; exact hi
  obtain ⟨i', e', hi⟩ := WP.spec_imp_exists this
  cases ok_injective (e'.symm.trans e2)
  have : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) req
      { start := 0#usize, «end» := i } ⦃ s => s.val = req.val.slice 0 i.val ⦄ := by
    step as ⟨s, hs, _⟩; exact hs
  obtain ⟨ct', e', hct⟩ := WP.spec_imp_exists this
  cases ok_injective (e'.symm.trans e3)
  have pre : bytesV ct.val = bytes c.words := by
    rw [hct, bytesV_prefix, ← hb, hi, hnw, ← hcw, deref_val]
    conv_lhs => rw [← List.take_append_drop (ctLen P) (wordsV w.val), bytes_append]
    rw [List.take_left' (by rw [length_bytes, List.length_take]; omega)]
  obtain ⟨o, e4, -, hw⟩ := WP.spec_imp_exists (bytes_to_words_spec' ct)
  obtain ⟨w', rfl, hw'⟩ := hw _ pre
  obtain ⟨o, e5, -, g⟩ := WP.spec_imp_exists (get_ct_spec h w'.deref)
  obtain ⟨u', v', rfl, hu', hv'⟩ := g c (by rw [deref_val, hw']; exact List.take_of_length_le l'.le)
  obtain rfl : u' = u := alloc.vec.Vec.ext _ _ (hu'.unique hu)
  obtain rfl : v' = v := alloc.vec.Vec.ext _ _ (hv'.unique hv)
  simp only [api.Server.again, hc, ← hs, bind_tc_ok, e1, e2, e3, e4, e5]
  show Std.bind (server.decrypt _ _ u'.deref v'.deref) _ = _
  rw [show server.decrypt cx srv.key.st.deref u'.deref v'.deref = ok z from ez, bind_ok]
  show Std.bind (server.respond _ _ _ _ z.deref) _ = _
  rw [show server.respond cx srv.key.key.kid info ct z.deref = ok r from ey, bind_ok]
  exact wiped_elements z (ok r)

theorem clone_eq (v : Buf) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v := by
  obtain ⟨y, e, h⟩ := WP.spec_imp_exists (show alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ y => y = v ⦄ by step*)
  rw [e, h]

/-- Without a fault, `once` is the code. -/
theorem once_eq {cx} {P : Params} {C : Consts P} (h : Ctx.WF cx C) (srv : api.Server) (hc : srv.cx = cx) (req info) :
    once id srv req info = srv.blind_evaluate req info := by
  unfold once api.Server.blind_evaluate
  refine congrArg (Std.bind _) (funext fun _ => ?_)
  split; · rfl
  refine congrArg (Std.bind _) (funext fun _ => ?_)
  dsimp only
  split; · rfl
  simp only [damaged_eq, bind_tc_ok, decide_eq_true_eq]
  split; · rfl
  rename_i d
  cases e : server.blind_evaluate srv.cx srv.key info req with
  | ret r =>
    cases r with
    | Err _ => simp only [bind_tc_ok]
    | Ok r =>
      show Std.bind (ok _) _ = Std.bind (ok _) _
      simp only [bind_ok, id]
      split; swap; · rfl
      rename_i c
      have hs : srv.key.st = srv.second := by by_contra n; exact d (by simp only [Damaged, c, n, ne_eq, not_false_eq_true, and_self, decide_true])
      simp only [sylvanite_ct.hide_ref, bind_tc_ok, clone_eq, again_same h srv hc hs (hc ▸ e)]
  | vis i _ => cases i; simp only [bind_tc_vis]; exact congrArg _ (funext fun x => x.elim)
  | div => exact (bind_div _).trans (bind_div _).symm

/-- `once_eq` holds at the context of every suite, for every hash function. -/
theorem once_is_code (s : SuiteId) : ∃ cx, params_ctx.Ctx.new s.row.rust = ok cx ∧
    ∀ srv : api.Server, srv.cx = cx → once id srv = srv.blind_evaluate := by
  obtain ⟨-, ⟨_, _, cx, e, -, -, wf, -⟩, -⟩ := (Claim.correct s).1 𝒪
  exact ⟨cx, e, fun srv hc => funext₂ (once_eq wf srv hc)⟩

/-- With one wrong computation it releases the wrong response. -/
theorem once_releases {cx} (srv : api.Server) (h : IsServer cx srv) (f req info r) (e : once id srv req info = good r) :
    once f srv req info = good (f r) := by
  unfold once at e ⊢
  obtain ⟨_, e1, e⟩ := of_bind e
  rw [e1]; simp only [bind_tc_ok]
  split at e; · cases ok_injective e
  rename_i c1
  obtain ⟨_, e2, e⟩ := of_bind e
  simp only [e2, bind_tc_ok, if_neg c1]
  dsimp only at e
  split at e; · cases ok_injective e
  rename_i c2
  simp only [damaged_eq, bind_tc_ok, h.whole, decide_false, Bool.false_eq_true, if_false, if_neg c2] at e ⊢
  obtain ⟨o, e3, e⟩ := of_bind e
  rw [e3]
  cases o with
  | Err _ => simp only [widen_eq, bind_tc_ok] at e; cases ok_injective e
  | Ok y =>
    simp only [bind_tc_ok, sylvanite_ct.hide_ref, clone_eq, conclude_eq, h.whole, not_false_eq_true, and_self, if_true, id] at e ⊢
    have : y = r := by split at e <;> cases ok_injective e <;> rfl
    subst this
    split <;> rfl

end Sylvanite.Witness.Once
