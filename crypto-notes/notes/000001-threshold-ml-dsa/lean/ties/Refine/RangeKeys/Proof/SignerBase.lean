import Refine.RangeKeys.Proof.Echo
/-! # The signer's state read as the specification's -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
variable {O : Oracles} {g : Group} {grp : shape.Group} {x : signer.Signer}

theorem branch_ok {T E : Type} (a : T) : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok a : core.result.Result T E) =
    ok (.Continue a) := rfl
theorem branch_err {T E : Type} (k : E) : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err k : core.result.Result T E) =
    ok (.Break (.Err k)) := rfl
theorem residual_err {T E : Type} (k : E) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame E) (.Err k) = ok (.Err k) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem step_bind {α β : Type} (p : Step α) (f : α → Step β) (S : Spec.Signer) :
    (p >>= f) S = match p S with | (.ok a, T) => f a T | (.error k, T) => (.error k, T) := by
  show (match p S with | (a, s) => ExceptT.bindCont f a s) = _
  generalize p S = z
  rcases z with ⟨_ | _, _⟩ <;> rfl
theorem step_get (S : Spec.Signer) : (get : Step Spec.Signer) S = (.ok S, S) := rfl
theorem step_pure {α : Type} (a : α) (S : Spec.Signer) : (pure a : Step α) S = (.ok a, S) := rfl
theorem step_need {α : Type} (r : Except Spec.Abort α) (S : Spec.Signer) : need r S = (r, S) := rfl
theorem does_of {p : Step Bytes} {r y s T} (e : p (signerOf x) = (s, T)) (h1 : Replies id r s) (h2 : signerOf y = T)
    (h3 : Own g y.session.group (SignerGood g y)) : Does g p x r y := by
  unfold Does; rw [e]; exact ⟨h1, h2, h3⟩
theorem refuses {p : Step Bytes} {y k} (e : p (signerOf x) = (.error k, signerOf y))
    (h3 : Own g y.session.group (SignerGood g y)) : Does g p x (.Err k) y := does_of e rfl rfl h3

theorem vec_zeroize_empty {Z : Type} (inst : zeroize.Zeroize Z) [h : Refine.Nilas.Clears inst] (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v ⦃ r => r.val = [] ⦄ := by
  obtain ⟨m, hm, -⟩ := spec_imp_exists (Refine.Nilas.each_wiped _ h.returns v.val)
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]
@[simp] theorem signerOf_nonces (x : signer.Signer) : (signerOf x).nonces = x.nonces.val.map nonceOf := rfl
@[simp] theorem signerOf_session (x : signer.Signer) : (signerOf x).session = sessionOf x.session := rfl
theorem signerOf_with (x : signer.Signer) (ns : alloc.vec.Vec signer.Nonce) :
    signerOf { x with nonces := ns } = { signerOf x with nonces := ns.val.map nonceOf } := rfl
theorem nonces_get (x : signer.Signer) {v : ℕ} (h : v < x.nonces.val.length) :
    (signerOf x).nonces[v]! = nonceOf (x.nonces.val[v]'h) := by
  simp [getElem!_pos (x.nonces.val.map nonceOf) v (by simpa using h)]
theorem put_eq (x : signer.Signer) (v : ℕ) (e : signer.Nonce) (ns : alloc.vec.Vec signer.Nonce)
    (h : ns.val = x.nonces.val.set v e) :
    signerOf { x with nonces := ns } = (signerOf x).put v (nonceOf e) := by
  simp [Signer.put, signerOf_with, h, List.map_set]

@[step] theorem stage_spec (x : signer.Signer) (v : Usize) : signer.Signer.stage x v ⦃ r =>
    Gives id id (fun _ => v.val < x.nonces.val.length) r ((signerOf x).stage v.val) ⦄ := by
  unfold signer.Signer.stage
  dsimp only
  split
  · rename_i c
    have c' : v.val < x.nonces.val.length := by simpa using c
    step as ⟨n, hn⟩
    simp only [Gives]
    exact ⟨by simp [Signer.stage, c', hn, nonceOf], c'⟩
  · rename_i c
    have c' : ¬ v.val < x.nonces.val.length := by simpa using c
    exact (spec_ok _).2 (by simp [Gives, Signer.stage, c'])

theorem stage_eq (a b : signer.Stage) : signer.Stage.Insts.CoreCmpPartialEqStage.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [signer.Stage.Insts.CoreCmpPartialEqStage.eq, read_discriminant, signer.Stage.read_discriminant]
theorem links_ok_of (h : SignerGood g x) : (linksOf x.session.links).Ok g := h.1.2.2
theorem nonce_ok_of (h : SignerGood g x) {v : ℕ} (hv : v < x.nonces.val.length) :
    (nonceOf (x.nonces.val[v]'hv)).Ok g ∧ Red (x.nonces.val[v]'hv).share.val ∧ Red (x.nonces.val[v]'hv).openings.val :=
  h.2.2.2.1.2.2 _ (List.getElem_mem hv)
/-- A signer whose nonce v gets another value that keeps the invariant keeps it. -/
theorem good_set (h : SignerGood g x) {v : ℕ} (e : signer.Nonce) (he : (nonceOf e).Ok g ∧ Red e.share.val ∧ Red e.openings.val)
    (ns : alloc.vec.Vec signer.Nonce) (hn : ns.val = x.nonces.val.set v e) : SignerGood g { x with nonces := ns } := by
  obtain ⟨a1, a2, a3, ⟨b1, b2, b3⟩, a5⟩ := h
  refine ⟨a1, a2, a3, ⟨b1, by simp [hn, b2], fun y hy => ?_⟩, a5⟩
  rw [hn] at hy
  rcases List.mem_or_eq_of_mem_set hy with c | c
  · exact b3 y c
  · exact c ▸ he

theorem hold_spec [X : Ext] (U : Under X O grp g) (x : signer.Signer) (hx : SignerGood g x) (v : Usize) (tags : Slice U8) :
    signer.Signer.hold x grp v tags ⦃ r y =>
      Gives id id (fun _ => True) r (hold O g v.val (bytes tags.val) (signerOf x)).1 ∧
      signerOf y = (hold O g v.val (bytes tags.val) (signerOf x)).2 ∧ SignerGood g y ∧ y = { x with nonces := y.nonces } ∧
      y.nonces.val.length = x.nonces.val.length ∧ (∀ u, r = .Ok u → v.val < x.nonces.val.length) ⦄ := by
  unfold signer.Signer.hold
  step with stage_spec as ⟨r, hr⟩
  rcases r with s | k
  · simp only [Gives, id] at hr
    obtain ⟨h1, hv⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, stage_eq]
    have hs : (signerOf x).nonces[v.val]!.stage = s := by
      simp only [Signer.stage, if_pos (show v.val < (signerOf x).nonces.length by simpa using hv)] at h1
      exact Except.ok.inj h1
    rcases s
    · simp only [decide_true, if_true]
      exact (spec_ok _).2 ⟨by simp [hold, h1, Gives], by simp only [hold, h1], hx, rfl, rfl, by simp_all⟩
    · simp only [decide_false, decide_true, Bool.false_eq_true, if_false, if_true, reduceCtorEq]
      step as ⟨n, hn⟩
      step with links_hold_spec U _ (links_ok_of hx) as ⟨r1, hr1⟩
      have hget : (signerOf x).nonces[v.val]! = nonceOf n := by rw [nonces_get x hv, hn]
      have hsp : hold O g v.val (bytes tags.val) (signerOf x) =
          match Links.hold O g (linksOf x.session.links) (bytes n.request.val) (bytes tags.val) with
          | .error k => (.error k, signerOf x)
          | .ok () => (.ok (), (signerOf x).put v.val { nonceOf n with stage := .Held }) := by
        simp only [hold, h1, hget]; rfl
      rcases r1 with u | k
      · simp only [Gives, id] at hr1
        simp only [bind_tc_ok]
        rw [hsp, hr1.1]
        step as ⟨n1, back, hn1, hback⟩
        have e1 : n1 = n := hn1.trans hn.symm
        subst e1 hback
        have hst : n1.stage = .Echoed := by rw [hget] at hs; exact hs
        have hset : (x.nonces.set v { n1 with stage := .Held }).val = x.nonces.val.set v.val { n1 with stage := .Held } := by
          simp
        refine ⟨by simp [Gives], ?_, ?_, by simp, fun _ _ => hv⟩
        · rw [put_eq x v.val _ _ hset]; rfl
        · obtain ⟨⟨o1, o2, o3, o4⟩, r1, r2⟩ := nonce_ok_of hx hv
          rw [← hn] at o1 o2 o3 o4 r1 r2
          simp only [nonceOf, hst] at o1 o2 o3 o4
          refine good_set hx { n1 with stage := .Held } ⟨⟨by simpa [nonceOf] using o1, by simpa [nonceOf] using o2, fun _ => by simpa [nonceOf] using o3 (by simp),
            fun _ => by simpa [nonceOf] using o4 (by simp)⟩, r1, r2⟩ _ hset
      · simp only [Gives, id] at hr1
        simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        rw [hsp, hr1]
        exact (spec_ok _).2 ⟨by simp [Gives, core.convert.FromSame.from], rfl, hx, rfl, rfl, by simp_all⟩
    · simp only [decide_false, Bool.false_eq_true, if_false, reduceCtorEq]
      exact (spec_ok _).2 ⟨by simp [hold, h1, Gives], by simp only [hold, h1], hx, rfl, rfl, by simp_all⟩
    · simp only [decide_false, Bool.false_eq_true, if_false, reduceCtorEq]
      exact (spec_ok _).2 ⟨by simp [hold, h1, Gives], by simp only [hold, h1], hx, rfl, rfl, by simp_all⟩
  · simp only [Gives, id] at hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨by simp [hold, hr, Gives, core.convert.FromSame.from], by simp only [hold, hr], hx, rfl, rfl, by simp_all⟩

end Refine.RangeKeys
