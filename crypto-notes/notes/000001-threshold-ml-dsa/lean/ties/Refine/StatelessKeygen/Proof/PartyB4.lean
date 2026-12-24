import Refine.StatelessKeygen.Proof.PartyB2
import Refine.StatelessKeygen.Proof.EngineCheck
import Refine.StatelessKeygen.Proof.Extension
/-! # Cubes -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives try_err branch_ok branch_err)

abbrev RustEnds := Usize × alloc.vec.Vec U32 × Std.Array U8 32#usize
theorem toVectors_set (a : RustVectors) (i : Usize) (hi : i.val < 4) (v : alloc.vec.Vec U32) :
    toVectors (a.set i (some v)) = Function.update (toVectors a) i.val (some (vals v.val)) := by
  funext j
  by_cases c : j = i.val
  · subst c; simp [toVectors, hi]
  · simp [toVectors, Function.update_of_ne c, List.getElem?_set_ne (Ne.symm c)]
theorem LowVectors.set {a : RustVectors} (h : LowVectors a) (i : Usize) {v : alloc.vec.Vec U32} (hv : Low v.val) :
    LowVectors (a.set i (some v)) := fun y hy => by
  rcases List.mem_or_eq_of_mem_set (by simpa using hy) with z | z
  exacts [h y z, by cases z; exact hv]
theorem set_same {T : Type} {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < a.val.length) : a.set i a.val[i.val] = a := by
  rw [arr_ext]; simp
theorem step_cubes_num : keygen.key.STEP_CUBES.val = 3 := by unfold keygen.key.STEP_CUBES; rfl
theorem step_key_num : keygen.key.STEP_KEY.val = 4 := by unfold keygen.key.STEP_KEY; rfl

variable [Outside] {E : Setting} (law : Laws E.toCalls) {x : keygen.Party} {p : Party}
include law
theorem held_loop (l : Slice RustEnds) (gl : ∀ y ∈ l.val, y.1.val < 4 ∧ GoodVector y.2.1) (me : Usize) (hm : me.val < 4)
    (pair ctx d) (own : List Fq) (a : RustVectors) (la : LowVectors a)
    (ea : toVectors a = fun i => if i = me.val then some own else none) :
    keygen.Party.cubes_loop ⟨0#usize, l.len⟩ l me pair ctx d a ⦃ r => LowVectors r ∧ toVectors r = fun i =>
      if i = me.val then some own else ((l.val.map toEnds).reverse.find? fun y => y.1 = i ∧ ∃ key ∈ toKeys pair i,
        E.endsMac key (bytes ctx.val) (bytes d.val) i me.val y.2.1 = y.2.2).map (·.2.1) ⦄ := by
  unfold keygen.Party.cubes_loop
  refine index_loop _ (fun k r => LowVectors r ∧ toVectors r = fun i =>
      if i = me.val then some own else (((l.val.take k).map toEnds).reverse.find? fun y => y.1 = i ∧ ∃ key ∈ toKeys pair i,
        E.endsMac key (bytes ctx.val) (bytes d.val) i me.val y.2.1 = y.2.2).map (·.2.1)) _ _ _ _ (by simp) ⟨la, by simpa using ea⟩ ?_ ?_
  · rintro k it it' r hk ek ⟨lr, er⟩
    have hk : k.val < l.val.length := by simpa using hk
    have get : Slice.index_usize l k = ok l.val[k.val] := eq_ok_of_spec (spec_mono (Slice.index_usize_spec l k hk) fun _ z => z.symm)
    have g := gl _ (List.getElem_mem hk)
    simp only [keygen.Party.cubes_loop.body, ek, bind_tc_ok, Std.uncurry_apply_pair, get]
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.reverse_append]
    generalize l.val[k.val] = y at g
    obtain ⟨i, v, t⟩ := y
    have keep (z : i.val = me.val ∨ ¬ ∃ key ∈ toKeys pair i.val,
        E.endsMac key (bytes ctx.val) (bytes d.val) i.val me.val (vals v.val) = bytes t.val) : toVectors r = fun j =>
        if j = me.val then some own else (([(i, v, t)].map toEnds).reverse ++ ((l.val.take k.val).map toEnds).reverse |>.find?
          fun y => y.1 = j ∧ ∃ key ∈ toKeys pair j,
            E.endsMac key (bytes ctx.val) (bytes d.val) j me.val y.2.1 = y.2.2).map (·.2.1) := by
      rw [er]; funext j
      by_cases c : j = me.val
      · rw [if_pos c, if_pos c]
      · rw [if_neg c, if_neg c]
        refine congrArg _ (List.find?_cons_of_neg ?_).symm
        rintro w
        obtain ⟨rfl, w⟩ := of_decide_eq_true w
        exact z.elim c (· w)
    dsimp only at g ⊢
    step as ⟨o, eo⟩
    have ek := toKeys_nth pair i.val (by simpa using g.1)
    rw [← eo] at ek
    cases o with
    | none => exact (spec_ok _).2 ⟨_, rfl, lr, keep (.inr (by simp [ek]))⟩
    | some key =>
      dsimp only
      by_cases c : i.val = me.val
      · rw [if_neg (show ¬ (i != me) = true by simp [UScalar.eq_equiv, c])]
        exact (spec_ok _).2 ⟨_, rfl, lr, keep (.inl c)⟩
      rw [if_pos (show (i != me) = true by simp [UScalar.eq_equiv, c])]
      refine spec_bind (ends_tag_spec law key ctx d i me v.deref g.1 hm (by simpa using g.2.1) (by simpa using g.2.2)) fun m em => ?_
      step as ⟨s1, e1⟩
      step as ⟨s2, e2⟩
      step as ⟨b, eb⟩
      rw [e1, e2, to_slice_val, to_slice_val, em, vec_deref] at eb
      by_cases c2 : b = true
      swap
      · rw [if_neg c2]; exact (spec_ok _).2 ⟨_, rfl, lr, keep (.inr (by simpa [ek] using mt eb.2 c2))⟩
      rw [if_pos c2, vec_copy, bind_tc_ok]
      step as ⟨_⟩
      step as ⟨o2, back, eo2, eback⟩
      step as ⟨r', er'⟩
      rw [eback, eo2, set_same] at er'
      refine ⟨_, rfl, er' ▸ lr.set i g.2.1, ?_⟩
      rw [er', toVectors_set _ _ g.1, er]
      funext j
      by_cases c3 : j = i.val
      · subst c3
        rw [Function.update_self, if_neg c]
        rw [List.map_singleton, List.reverse_singleton, List.singleton_append, List.find?_cons_of_pos]
        · rfl
        · exact decide_eq_true ⟨rfl, _, ek, eb.1 c2⟩
      · rw [Function.update_of_ne c3]
        split
        · rfl
        · exact congrArg _ (List.find?_cons_of_neg fun w => c3 (of_decide_eq_true w).1.symm).symm
  · rintro it it' r ek z
    simp only [keygen.Party.cubes_loop.body, ek, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (by simp)] at z
    exact (spec_ok _).2 ⟨_, rfl, z⟩

theorem party_cubes_spec (h : Holds E x p) (c) (l : Slice RustEnds) (gc : (toSigs c).Fits)
    (gl : ∀ y ∈ l.val, y.1.val < 4 ∧ GoodVector y.2.1) :
    keygen.Party.cubes x c l ⦃ r x' => Did E (E.onCubes p (toSigs c) (l.val.map toEnds)) r x' ⦄ := by
  unfold keygen.Party.cubes Setting.onCubes
  rcases run_cases law h with ⟨r, v, back, er, ev, hv, on, e, em, eb⟩ | ⟨back, on, e, -, -⟩
  swap
  · simp only [e, on, bind_tc_ok, branch_err, try_err]; exact (spec_ok _).2 (Did.refuse h _)
  simp only [e, on, bind_tc_ok, branch_ok, commits, vec_copy, bytes_copy]
  step as ⟨s, es⟩
  step as ⟨s1, es1⟩
  refine spec_bind (enough_spec law x.ids x.purpose c s s1 3#usize h.purpose.1 h.purpose.2.1 (by simp [es]) (by simp [es1]))
    fun b z => ?_
  have eb1 : b = true ↔ E.Enough 3 "commit" (E.lambda v.list) (toSigs c) := by
    simpa [es1, hv.names.1] using z "commit" (by rw [es]; rfl)
  by_cases c1 : b = true
  swap
  · rw [if_neg c1, if_pos (.inl (mt eb1.2 c1))]; exact (spec_ok _).2 (Did.refuse h _)
  rw [if_pos c1]
  simp only [em, bind_tc_ok, Std.uncurry_apply_pair, eb]
  step as ⟨b1, e1⟩
  obtain ⟨v1, v2, v3, v4, v5⟩ := hv.vals
  obtain ⟨g1, g2, g3, g4, g5⟩ := hv.good
  by_cases c2 : v.ends = []
  · rw [if_pos (show b1 = true by simpa [e1, ← v2, vals] using c2), if_pos (.inr c2), ← er]
    exact (spec_ok _).2 (Did.refuse h _)
  rw [if_neg (show ¬ b1 = true by simpa [e1, ← v2, vals] using c2), if_neg (not_or.2 ⟨not_not.2 (eb1.1 c1), c2⟩)]
  obtain ⟨some, lp⟩ := hv.ended c2
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hv.proved some
  have gp : ∀ y ∈ r.proofs.val, GoodProof y := fun y hy => hv.proofs.2.2 y (List.mem_append_right _ hy)
  have l4 : (provers v.ws).length ≤ 4 := List.length_filter_le _ _
  have lp' : r.provers.val.length = r.proofs.val.length := by
    rw [← k1, ← hv.proofs.2.1] at lp; simpa using lp.symm
  refine spec_bind (digest_spec law r.ctx r.provers.deref r.proofs.deref (by rw [← k1] at l4; simpa using l4) (fun j hj => ?_)
    (by simp [lp']) (by simpa using gp)) fun d ed => ?_
  · have : j.val ∈ provers v.ws := k1 ▸ List.mem_map_of_mem (by simpa using hj)
    simpa using (List.mem_filter.1 this).1
  rw [vec_deref, vec_deref, hv.views.2.2.2.1, k1, hv.proofs.2.1] at ed
  have hm := h.me_lt
  step as ⟨_⟩
  step as ⟨o2, back2, eo2, eback⟩
  step as ⟨a, ea⟩
  rw [eback, eo2, set_same] at ea
  refine spec_bind (held_loop law l gl x.me hm r.pair r.ctx d v.ends a ?_ ?_) fun all ⟨lall, eall⟩ => ?_
  · rw [ea]; exact LowVectors.set (fun y hy => by simp at hy) _ g2.1
  · rw [ea, toVectors_set _ _ hm, v2]; funext j
    by_cases z : j = x.me.val
    · rw [z, Function.update_self, if_pos rfl]
    · rw [Function.update_of_ne z, if_neg z]
      rcases j with _ | _ | _ | _ | j <;> rfl
  step as ⟨s7, es7⟩
  obtain ⟨o₁, eo₁⟩ := Option.ne_none_iff_exists'.1 k5
  obtain ⟨a1, a2, a3⟩ := hv.o₁ o₁ eo₁
  have l2 : r.o2.val.length = 5635 := by rw [← v1] at k6; simpa using k6
  refine spec_bind (check_spec x.me r.provers.deref r.proofs.deref all r.gamma r.windows.deref s7
    (fun i => if i = 0 then v.o₁.getD [] else v.o₂) hm (by rw [vec_deref, vec_deref, hv.windows.1, k1]) (by simpa using gp) lall k3
    (by simpa using hv.windows.2) (by simp [es7, vectors, eo₁, a1, v1])
    (by rw [← a1] at a3; simpa [es7] using And.intro (And.intro a2 (by simpa using a3 : r.o1.val.length = 5635)) (And.intro g1.1 l2))) fun y ey => ?_
  rw [vec_deref, vec_deref, hv.windows.1, hv.proofs.2.1, k2, eall, hv.keys.2, hv.views.2.2.2.1, ed, h.me] at ey
  split at ey
  swap
  · rename_i z
    simp only [ey, branch_err, try_err, bind_tc_ok, ← er, if_pos z]
    exact (spec_ok _).2 (Did.refuse h _)
  rename_i z
  simp only [ey, branch_ok, bind_tc_ok, if_neg (not_not.2 z)]
  have l1 : r.products.val.length = 2 := by rw [hv.length, if_neg k5]
  step as ⟨y1, ey1⟩
  refine spec_bind (cube_vector_spec law r.seeds x.me r.v0 y1 r.o2.deref (k := E.seeds v) (m := (E.rounds p.disk.me v 1).m) hm
    (h.me ▸ hv.keys.1) (ey1 ▸ (hv.round 1 (by omega)).2.2.1) (by simpa using g1.1) (by simpa using l2)) fun u ⟨lu, nu, eu⟩ => ?_
  rw [vec_deref, v1, hv.views.1, h.me] at eu
  have gu : GoodVector u := ⟨lu, by omega⟩
  step
  refine spec_bind (open_tags_spec law r.pair x.me r.kd0 keygen.key.STEP_CUBES r.v2 u.deref hm (by simpa using lu)
    (by simpa using gu.2)) fun t et => ?_
  rw [vec_deref, hv.keys.2, hv.names.2, step_cubes_num, hv.views.2.2.1, h.me] at et
  rw [← eu]
  have view (p' : Party) (e1 : p'.disk.me = p.disk.me) (e2 : p'.disk.σ = p.disk.σ) (e3 : p'.disk.parts = p.disk.parts)
      (e4 : p'.disk.commits ≠ none) : IsView E p' { r with vector := u } { v with cubes := vals u.val } :=
    { hv.carry e1 e2 e3 fun _ => e4 with
      values := values_of ⟨v1, v2, rfl, v4, v5⟩ ⟨g1, g2, gu, g4, g5⟩
      cubed := fun _ => ⟨by simpa using nu, k5, k6⟩
      bound := fun _ => e4 }
  have ec : p.disk.commits = x.disk.committed.map fun m => (toList m.list, toHeld m.bytes, toSigs m.commits) := by
    rw [← h.disk.1]; rfl
  cases ed : x.disk.committed with
  | none =>
    rw [if_pos (by simp [ed])]
    refine (spec_ok _).2 ⟨⟨by rw [toReply, et], gu⟩, { h with
      disk := ⟨?_, { h.disk.2 with commits := ?_ }⟩
      view := view _ rfl rfl rfl (by simp)
      final := h.final.imp fun _ _ a => a.frame rfl rfl rfl
      signed := fun l hl => ⟨by simp, (h.signed l hl).2⟩ }⟩
    · rw [ec, ed, ← hv.list.1, ← hv.list.2.2.1, ← h.disk.1]; rfl
    · rintro _ ⟨⟩; exact ⟨hv.list.1 ▸ hv.list.2.1, hv.list.2.2.2, gc⟩
  | some m =>
    rw [if_neg (by simp [ed])]
    have same : p.disk.commits.or (Option.some (v.list, v.bytes, toSigs c)) = p.disk.commits := by rw [ec, ed]; rfl
    rw [same]
    exact (spec_ok _).2 ⟨⟨by rw [toReply, et], gu⟩, h.setView (view p rfl rfl rfl (by rw [ec, ed]; simp))⟩

end Refine.StatelessKeygen
