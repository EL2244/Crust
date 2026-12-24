-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.OpeningAbs
import Refine.FlatRegistered.Proof.Same.Rounds
/-! # The rounds and the draws of the opening -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result ControlFlow Rust Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop}

omit X in
theorem passed {α ε τ σ A : Type} {Rep : τ → σ → Prop → Prop} {R : α → A → Prop} {r : core.result.Result α ε} {tr : τ} {s : σ}
    {p m : Prop} {k : Unit → Soft σ A} (hp : p) (h : Agrees Rep m R r tr (k () s)) : Agrees Rep m R r tr ((Soft.need p >>= k) s) := by
  rwa [Soft.need_bind, if_pos hp]
omit X in
theorem failed {α ε τ σ A : Type} {Rep : τ → σ → Prop → Prop} {R : α → A → Prop} {e : ε} {tr : τ} {s : σ} {p m : Prop}
    {k : Unit → Soft σ A} (hp : ¬ p) : Agrees Rep m R (.Err e : core.result.Result α ε) tr ((Soft.need p >>= k) s) :=
  Agrees.err.2 (Soft.bind_none (Soft.need_neg hp s) k)

omit X in
theorem pt_part {v : List e.E} {len i j n : ℕ} {p : ℕ → L} (h : Pt IsL v len p) (e : j = i + n) (hj : j ≤ len) :
    Pt IsL (List.slice i j v) n (drop i p) := by
  rw [List.slice, e, Nat.add_sub_cancel_left]
  exact (h.drop i).take (by omega)

theorem bind_at_spec {len : ℕ} {p : ℕ → L} {y : L} (h : Rep c a k tr s m) (hk : k + wE ≤ cap) (point : Slice e.E)
    (low n : Usize) (cl : e.E) (hp : Pt IsL point.val len p) (hc : IsL cl y) (hl : low.val + n.val ≤ len) :
    opening.bind_at tr point low n cl ⦃ o => Agrees (Rep c a k) m (fun _ z => Pt IsL o.2.2.1.val len z.2 ∧ IsL o.2.2.2 z.1)
      o.1 o.2.1 (Refine.Flat203.bindAt (tape c) low.val n.val (y, p) s) ⦄ := by
  unfold opening.bind_at opening.bind_at_loop
  have hlen : point.val.length ≤ Usize.max := point.property
  have hks : (List.range' low.val n.val).reverse.length = n.val := by simp
  rw [Refine.Flat203.bindAt, ← List.drop_zero (l := (List.range' low.val n.val).reverse)]
  refine steps_loop (β := core.result.Result Unit Refusal × Reader × Slice e.E × e.E) (Rep' := Rep c a k) (res' := fun o => o.1)
    (rd' := fun o => o.2.1)
    (R' := fun o _ z => Pt IsL o.2.2.1.val len z.2 ∧ IsL o.2.2.2 z.1) _ n
    (fun i => roundAt (fun _ => (tape c).plain) (low.val + n.val - 1 - i))
    (fun i => along (fun _ => (tape c).plain) ((List.range' low.val n.val).reverse.drop i))
    (fun _ (st : Reader × Slice e.E × e.E) z s m => Rep c a k st.1 s m ∧ Pt IsL st.2.1.val len z.2 ∧ IsL st.2.2 z.1)
    ?_ ?_ ?_ ?_
  · intro i hi z
    have hi' : i < (List.range' low.val n.val).reverse.length := by omega
    have e : (List.range' low.val n.val).reverse[i] = low.val + n.val - 1 - i := by
      rw [List.getElem_reverse, List.getElem_range']
      simp only [List.length_range']
      omega
    rw [along_drop _ _ hi', e]
  · rintro j it it' ⟨tr, pt, cl⟩ z s m hj e ⟨h, hp, hc⟩
    dsimp only at h hp hc
    simp only [opening.bind_at_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (plain_spec h hc hk) ?_
    rintro ⟨r, tr1, cl1⟩ hr
    cases r with
    | Ok v =>
      obtain ⟨o, s', m', e1, ⟨h1, h2⟩, h3⟩ := Agrees.ok.1 hr
      have := hp.1
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨pt', hpt⟩
      refine .inl ⟨_, _, _, _, rfl, roundAt_some _ e1, h3, ?_, h2⟩
      rw [hpt, Slice.set_val_eq, show low.val + n.val - 1 - j.val = i2.val by omega]
      exact hp.set h1
    | Err err =>
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
      exact .inr ⟨_, _, rfl, rfl, roundAt_none _ (Agrees.err.1 hr)⟩
  · rintro it it' ⟨tr, pt, cl⟩ z s m e ⟨h, hp, hc⟩
    simp only [opening.bind_at_loop.body, e, bind_tc_ok, WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.drop_of_length_le hks.le]
    exact Agrees.pure ⟨hp, hc⟩ h
  · exact ⟨h, hp, hc⟩

omit X in
theorem zeros_spec (n : Usize) : alloc.vec.from_elem e.E.Insts.CoreCloneClone e.E.ZERO n ⦃ v => Pt IsL v.val n.val 0 ⦄ := by
  refine WP.spec_mono (alloc.vec.from_elem_spec _ _ _ (clone_eq _)) fun v ⟨hv, _⟩ => ?_
  refine ⟨by simp [hv], fun i hi => ?_⟩
  rw [getElem!_pos _ i (by simpa [hv] using hi)]
  simp only [hv, List.getElem_replicate]
  exact toL_ZERO

theorem bind_spec {y : L} (h : Rep c a k tr s m) (hk : k + wE ≤ cap) (n : Usize) (cl : e.E) (hc : IsL cl y) :
    opening.bind tr n cl ⦃ o => Agrees (Rep c a k) m (fun v z => Pt IsL v.val n.val z.2 ∧ IsL o.2.2 z.1)
      o.1 o.2.1 (Refine.Flat203.bindAt (tape c) 0 n.val (y, 0) s) ⦄ := by
  unfold opening.bind
  step with zeros_spec as ⟨v, hv⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine WP.spec_bind (bind_at_spec h hk _ 0#usize n cl (len := n.val) (p := 0) hv hc (by simp)) ?_
  rintro ⟨r, tr1, pt, cl1⟩ hr
  cases r with
  | Ok u =>
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, WP.spec_ok]
    obtain ⟨z, s', m', e, h1, h2⟩ := Agrees.ok.1 hr
    exact Agrees.ok.2 ⟨z, s', m', e, h1, h2⟩
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.err.2 (Agrees.err.1 hr)

theorem bare_append (n : ℕ) : (tape c).bare (n + 1) =
    (tape c).bare n >>= fun l => (tape c).bare 1 >>= fun w => pure (l ++ w) := by
  simp only [tape, Refine.Flat203.tapeWhole, Refine.Flat203.bare, bind_assoc, pure_bind, List.nil_append]

theorem drawn_words_spec (n : Usize) (h : Rep c a (k + n.val) tr s m) : opening.drawn_words tr n ⦃ o =>
    Returns (Rep c a k) m (fun v l => wds v.val = l ∧ v.val.length = n.val) o.1 o.2 ((tape c).bare n.val s) ⦄ := by
  unfold opening.drawn_words opening.drawn_words_loop
  refine WP.spec_bind (index_loop _ (fun i (st : Reader × alloc.vec.Vec U64) => Returns (Rep c a (k + (n.val - i))) m
    (fun v l => wds v.val = l ∧ v.val.length = i) st.2 st.1 ((tape c).bare i s))
    (fun o => Returns (Rep c a k) m (fun v l => wds v.val = l ∧ v.val.length = n.val) o.2.2 ⟨o.1, o.2.1⟩ ((tape c).bare n.val s))
    0#usize n _ (by simp) (Returns.pure ⟨rfl, rfl⟩ h) ?_ ?_) ?_
  · rintro i it it' ⟨tr, out⟩ hi e ⟨l, s', m', e1, ⟨h1, h2⟩, h3⟩
    dsimp only at h1 h2 h3
    simp only [opening.drawn_words_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (draw_spec (k := k + (n.val - (i.val + 1))) (h3.mono le_rfl (by omega))) ?_
    rintro ⟨x, tr1⟩ ⟨w, s'', m'', e2, h4, h5⟩
    have : n.val ≤ Usize.max := by scalar_tac
    step as ⟨out1, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [bare_append]
    refine Returns.after e1 (Returns.after e2 (Returns.pure ⟨?_, by simp [ho, h2]⟩ h5))
    rw [ho, ← h1, ← h4]; simp [wds]
  · rintro it it' ⟨tr, out⟩ e hr
    simp only [opening.drawn_words_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hr⟩
  · rintro ⟨ch, rest, out⟩ hr
    exact (WP.spec_ok _).2 hr

end Refine.FlatRegistered.Code
