import Refine.NunatakCores.Proof.Batch.Terms.Joint
/-! # Step 4 up to the term -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin Layout Slot Fresh Piece)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open Terms
variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : seed_engine.run.Run} {x x' : Party}
/-- The steps of jointPart up to slot k. -/
theorem Terms.joint_succ {p : Profile} {k : ℕ} {a : List Fq × List Fq} :
    (List.range (k + 1)).foldlM (fun a s => jointPart p y s a) a = (List.range k).foldlM (fun a s => jointPart p y s a) a >>= jointPart p y k := by
  simp only [List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]
theorem Terms.joint_le {p : Profile} {n k : ℕ} {a : List Fq × List Fq} {c} (h : (List.range n).foldlM (fun a s => jointPart p y s a) a = .ok c)
    (hk : k ≤ n) : ∃ c, (List.range k).foldlM (fun a s => jointPart p y s a) a = .ok c := by
  induction n generalizing c with
  | zero => exact ⟨c, Nat.le_zero.1 hk ▸ h⟩
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hk with l | rfl
    · rw [joint_succ, work_bind] at h
      rcases h with ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> exact ih e (by omega)
    · exact ⟨c, h⟩
theorem Terms.joints_spec (W : Words64) (h : Prepares sh b y) (he : sh.group.profile.form = .Exact) (count : Usize) (hc : count.val = attempts y.order)
    (u v : zeroize.Zeroizing (alloc.vec.Vec U32)) {a : List Fq × List Fq} (hu : HoldsQ u.val.val a.1) (hv : HoldsQ v.val.val a.2)
    (lu : a.1 = [] ∨ a.1.length = y.nonce.length) (lv : a.2.length = y.core.length) {c : Except Abort (List Fq × List Fq)}
    (e : (List.range sh.group.profile.slots.val).foldlM (fun a s => jointPart sh.group.profile y s a) a = .ok c) :
    let p := sh.group.profile
    batch.Batch.exact_terms_loop ⟨0#usize, p.slots⟩ b.run y.layout.slots u v p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle
      p.cell_bits p.masks p.slots p.approvers p.sealed count (.Ok ()) ⦃ r =>
      Matches (fun _ d => HoldsQ r.1.val.val d.1 ∧ HoldsQ r.2.1.val.val d.2 ∧ d.1.length = a.1.length ∧ d.2.length = a.2.length) r.2.2 c ⦄ := by
  have sl := h.layout.2.slots.1
  intro p
  unfold batch.Batch.exact_terms_loop
  refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec U32) × zeroize.Zeroizing (alloc.vec.Vec U32) × core.result.Result Unit Abort) =>
    ∃ d, (List.range k).foldlM (fun a s => jointPart p y s a) a = .ok d ∧
      Matches (fun _ d => HoldsQ r.1.val.val d.1 ∧ HoldsQ r.2.1.val.val d.2 ∧ d.1.length = a.1.length ∧ d.2.length = a.2.length) r.2.2 d)
    _ _ _ _ (by simp) ⟨.ok a, rfl, hu, hv, rfl, rfl⟩ ?_ ?_
  · rintro s it it' ⟨z, z1, st⟩ hs en ⟨d, ed, hd⟩
    obtain ⟨d', ed'⟩ := joint_le e (show s.val + 1 ≤ _ from hs)
    have ed'' := ed'
    rw [joint_succ, ed] at ed''
    unfold batch.Batch.exact_terms_loop.body
    simp only [en, bind_tc_ok]
    rcases st with _ | err <;> rcases d with err' | d
    · cases hd
    · obtain ⟨d1, d2, d3, d4⟩ := hd
      simp only [core.result.Result.is_ok, bind_tc_ok, if_true, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        alloc.vec.Vec.deref_mut]
      refine spec_bind (slot_at_in s (sl ▸ hs)) fun l hl => ?_
      subst hl
      refine spec_bind (joint_part_spec W h he hs count hc z.val.slice z1.val.slice d1 d2
        (lu.imp (fun c => List.eq_nil_of_length_eq_zero (by rw [d3, c]; rfl)) d3.trans) (d4.trans lv) ed'') ?_
      rintro ⟨o, u', v'⟩ ho
      refine (spec_ok _).2 ⟨_, rfl, d', ed', ?_⟩
      rcases o with _ | _ <;> rcases d' with _ | _
      exacts [ho, ⟨ho.1, ho.2.1, ho.2.2.1.trans d3, ho.2.2.2.trans d4⟩, ho, ho]
    · obtain rfl : d' = .error err' := (Except.ok.inj ed'').symm
      simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨_, rfl, _, ed', hd⟩
    · cases hd
  · rintro it it' ⟨z, z1, st⟩ en ⟨d, ed, hd⟩
    unfold batch.Batch.exact_terms_loop.body
    simp only [en, bind_tc_ok]
    obtain rfl : d = c := Except.ok.inj (ed.symm.trans e)
    exact (spec_ok _).2 ⟨_, rfl, hd⟩

theorem exact_terms_spec (W : Words64) (hs : FitShare sh) (h : Prepares sh b y) (he : sh.group.profile.form = .Exact) {a : Except Abort State}
    (e : exactTerms sh sh.group.profile (matrix sh.group) y = .ok a) :
    batch.Batch.exact_terms b sh ⦃ o b' => Matches (fun _ c => Prepares sh b' c ∧ Keeps y c) o a ∧ ∃ z, Live b'.run z ⦄ := by
  have L := h.layout.2
  have hp := L.row
  obtain ⟨-, -, w1, -⟩ := hp.exact he
  have all : ∀ x ∈ [1, 2, 4], x = 2 ^ Nat.log 2 x ∧ Nat.log 2 x ≤ 2 ∧ (0 < Nat.log 2 x ↔ 1 < x) := by decide +kernel
  have b1 := all _ w1
  unfold exactTerms at e
  rw [work_bind] at e
  rcases e with ⟨_, e0, e⟩ | ⟨_, e0, -⟩
  swap; · obtain ⟨_, -, e0⟩ := work_lift.1 e0; cases e0
  obtain ⟨_, e0, -⟩ := work_lift.1 e0
  rw [need_ok] at e0
  rw [work_bind] at e
  unfold batch.Batch.exact_terms
  simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new]
  refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl _) fun z hz => ?_
  rw [vec_len_val, h.core.1.length] at hz
  refine spec_bind (mask_at _ 1#usize (by simp)) fun i hi => spec_bind (zeros_pow W i _ (by omega) (Eq.trans hi b1.1)) fun i2 h2 => ?_
  refine spec_bind (Pₘ := fun u : zeroize.Zeroizing (alloc.vec.Vec U32) =>
    HoldsQ u.val.val (if 1 < width sh.group.profile 1 then List.replicate y.nonce.length 0 else [])) ?_ fun u hu => ?_
  · split
    · rename_i c
      rw [if_pos (b1.2.2.1 (h2 ▸ c))]
      refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl _) fun v hv => (spec_ok _).2 ?_
      rw [vec_len_val, h.nonce.1.length] at hv
      exact hv ▸ holdsQ_zeros _
    · rename_i c
      have c' : ¬ 1 < width sh.group.profile 1 := fun d => c (show (0#u32).val < i2.val from h2 ▸ b1.2.2.2 d)
      rw [if_neg c']
      exact (spec_ok _).2 (e0.resolve_left c' ▸ h.joint.1)
  have lu : (if 1 < width sh.group.profile 1 then List.replicate y.nonce.length (0 : Fq) else []) = [] ∨
      (if 1 < width sh.group.profile 1 then List.replicate y.nonce.length (0 : Fq) else []).length = y.nonce.length := by split <;> simp
  have key := fun c => joints_spec W h he (alloc.vec.Vec.len b.layout.from) (by rw [vec_len_val, h.layout.1]; exact L.from_length.1) u ⟨z⟩
    (a := (_, List.replicate y.core.length 0)) hu (hz ▸ holdsQ_zeros _) lu List.length_replicate (c := c)
  rw [← h.layout.1] at key
  rcases e with ⟨d, ed, e⟩ | ⟨err, ed, rfl⟩
  · refine spec_bind (key _ ed) ?_
    rintro ⟨z2, z3, st⟩ hst
    rcases st with st | _
    swap; · cases hst
    obtain ⟨d1, d2, d3, d4⟩ := hst
    have h1 : Prepares sh { b with joint := z2, shared := z3 } { y with joint := d.1, shared := d.2 } :=
      ⟨h.run, h.layout, h.rank, h.nonce, h.core, h.carried, h.g, h.own, h.masks,
        ⟨d1, d2, lu.imp (fun c => List.eq_nil_of_length_eq_zero (d3.trans (congrArg List.length c))) d3.trans⟩, h.difference⟩
    refine spec_bind (Pₘ := (· = .Continue st)) ((spec_ok _).2 rfl) ?_
    rintro _ rfl
    refine spec_bind (shares_spec hs h1 (d4.trans List.length_replicate)) fun b1 ⟨h2, l2⟩ => ?_
    have hr := h2.rank.1
    generalize hy : sharePart (matrix sh.group) { y with joint := d.1, shared := d.2 } = y1 at *
    have ky : Keeps y y1 := hy ▸ ⟨rfl, rfl, .refl _⟩
    replace l2 : y1.shared.length = y1.core.length := l2.trans (by rw [← hy]; rfl)
    split
    · rename_i c
      rw [c] at hr
      simp only [← hr, Option.map_none, work_pure] at e
      exact (spec_ok _).2 ⟨e ▸ ⟨h2, ky⟩, _, h2.live W⟩
    · rename_i j c
      rw [c] at hr
      simp only [← hr, Option.map_some, work_bind, work_lift, Except.ok.injEq, reduceCtorEq, and_false, exists_false, false_and, or_false,
        exists_eq_right'] at e
      obtain ⟨v, ev, y', e, rfl⟩ := e
      refine spec_bind (terms_spec W hs h2 j hr.symm l2 ev) ?_
      rintro ⟨t, b2⟩ ⟨t1, -, h3⟩
      exact spec_bind (hands_spec W h3 t t1 e) fun r ⟨g1, g2⟩ => (spec_ok _).2 ⟨⟨g1, ky.trans g2⟩, _, g1.live W⟩
  · refine spec_bind (key _ ed) ?_
    rintro ⟨z2, z3, st⟩ hst
    rcases st with _ | err'
    · cases hst
    refine spec_bind (Pₘ := (· = .Break (.Err err'))) ((spec_ok _).2 rfl) ?_
    rintro _ rfl
    refine spec_bind (Pₘ := (· = .Err err')) (by simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) ?_
    rintro _ rfl
    exact (spec_ok _).2 ⟨hst, y.x, (h.live W :)⟩

end Refine.NunatakCores.Prep
