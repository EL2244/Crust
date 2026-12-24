import Refine.StatelessKeygen.Proof.PartyB4
import Refine.StatelessKeygen.Proof.PartyA
/-! # Key and Final -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives try_err branch_ok branch_err)

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) : (Except.error e >>= f) = .error e := rfl
theorem pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl
theorem square_loop [Outside] (pr : alloc.vec.Vec engine.Product) (o sq : alloc.vec.Vec U32) {m : ℕ → Fq}
    (h0 : 0 < pr.val.length) (hm : Has 5635 pr.val[0].mask.val m) (lo : Low o.val) (ln : o.val.length = 5635)
    (ls : sq.val.length = 5635) : keygen.Party.open_key_loop ⟨0#usize, keygen.key.VALUES⟩ pr o sq ⦃ r =>
      Has 5635 r.val fun s => m s + (vals o.val)[s]! ⦄ := by
  unfold keygen.Party.open_key_loop
  have lm := hm.length
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length = 5635 ∧ ∀ i < k, (r.val[i]!).val < q ∧
    (((r.val[i]!).val : ℕ) : Fq) = m i + (vals o.val)[i]!) _ _ _ _ (by simp) ⟨ls, by simp⟩ ?_ ?_
  · rintro i it it' r hi ei ⟨lr, er⟩
    have hi : i.val < 5635 := by simpa [values_num] using hi
    simp only [keygen.Party.open_key_loop.body, ei, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨y, ey⟩
    subst ey
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    have ga := hm.get hi
    rw [getElem!_pos _ _ (by omega), ← ea] at ga
    have gb := lo.get i.val
    have vb := vals_get o.val i.val
    rw [getElem!_pos o.val _ (by omega), ← eb] at gb vb
    step as ⟨c, lc, ec⟩
    step as ⟨_, back, _, eback⟩
    refine ⟨_, rfl, by simp [eback, lr], fun j hj => ?_⟩
    by_cases z : j = i.val
    · subst z
      have : (back c).val[i.val]! = c := by simp [eback, lr, hi]
      rw [this, ec, ga.2, vb]; exact ⟨lc, rfl⟩
    · have : (back c).val[j]! = r.val[j]! := by
        simp [eback, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm z)]
      rw [this]; exact er j (by omega)
  · rintro it it' r ei ⟨lr, er⟩
    simp only [keygen.Party.open_key_loop.body, ei, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, has_of_get lr (by simpa [values_num] using er)⟩

variable [Outside] {E : Setting} (law : Laws E.toCalls) {x : keygen.Party} {p : Party}
include law
theorem party_open_key_spec (h : Holds E x p) (other : Usize × alloc.vec.Vec U32) (tags) (g : GoodVector other.2) :
    keygen.Party.open_key x other tags ⦃ r x' =>
      Did E (E.onKey p (other.1.val, vals other.2.val) (strings tags.val)) r x' ⦄ := by
  unfold keygen.Party.open_key Setting.onKey
  rcases run_cases law h with ⟨r, v, back, er, ev, hv, on, -, e, eb⟩ | ⟨back, on, -, e, eb⟩
  swap
  · simp only [e, on, bind_tc_ok, Std.uncurry_apply_pair, eb]; exact (spec_ok _).2 (Did.refuse h _)
  simp only [e, on, bind_tc_ok, Std.uncurry_apply_pair, eb, Stateless.vec_wipe, vec_copy]
  step as ⟨b, e1⟩
  obtain ⟨v1, v2, v3, v4, v5⟩ := hv.vals
  obtain ⟨g1, g2, g3, g4, g5⟩ := hv.good
  by_cases c : v.cubes = []
  · rw [if_pos (show b = true by simpa [e1, ← v3, vals] using c), if_pos c, ← er]
    exact (spec_ok _).2 (Did.refuse h _)
  rw [if_neg (show ¬ b = true by simpa [e1, ← v3, vals] using c), if_neg c]
  obtain ⟨k1, k2, k3⟩ := hv.cubed c
  have hm := h.me_lt
  refine spec_bind (accept_opening_spec law ⟨x.me, r.pair, r.kd0, keygen.key.STEP_CUBES, r.v2⟩ r.vector.deref other tags hm
    (by simpa using g3.1) (by simpa using g3.2) g.1) fun y ey => ?_
  simp only [vec_deref, hv.keys.2, hv.names.2, step_cubes_num, hv.views.2.2.1, h.me, v3] at ey
  rcases ey.cases with ⟨o, _, rfl, eo, rfl, lo, no⟩ | ⟨a, rfl, ea⟩
  swap
  · simp only [branch_err, try_err, bind_tc_ok, ea, ← er]; exact (spec_ok _).2 (Did.refuse h _)
  have no : o.val.length = 5655 := by rw [no, ← k1, ← v3]; simp
  simp only [branch_ok, bind_tc_ok, eo, values_num]
  step as ⟨s1, es1, ls1⟩
  have es1 : s1.val = o.val.take 5635 := by simpa using es1
  refine spec_bind (factors_spec s1 (fun z hz => lo z (List.mem_of_mem_take (es1 ▸ hz))) (by simp [es1, no])) fun y ey => ?_
  rw [es1, show vals (o.val.take 5635) = (vals o.val).take 5635 from List.map_take ..] at ey
  rcases ey.cases with ⟨fr, f, rfl, ef, hf⟩ | ⟨a, rfl, ea⟩
  swap
  · simp only [branch_err, try_err, bind_tc_ok, ← er, ok_bind, error_bind, ea]; exact (spec_ok _).2 (Did.refuse h _)
  simp only [branch_ok, bind_tc_ok]
  step as ⟨s2, es2, ls2⟩
  have es2 : s2.val = o.val.drop 5635 := by simpa using es2
  refine spec_bind (rho_of_spec s2 fun z hz => lo z (List.mem_of_mem_drop (es2 ▸ hz))) fun ρ eρ => ?_
  rw [es2, show vals (o.val.drop 5635) = (vals o.val).drop 5635 from List.map_drop ..] at eρ
  step as ⟨sq, _, lsq⟩
  have l2 : r.products.val.length = 2 := by rw [hv.length, if_neg k2]
  have r0 := hv.round 0 (by omega)
  obtain ⟨o₁, eo₁⟩ := Option.ne_none_iff_exists'.1 k2
  obtain ⟨a1, a2, a3⟩ := hv.o₁ o₁ eo₁
  rw [← values_num]
  refine spec_bind (square_loop r.products r.o1 sq (by omega) r0.2.2.1 a2 (by rw [← a1] at a3; simpa using a3)
    (by simpa using lsq)) fun sq1 hsq => ?_
  step as ⟨y0, ey0⟩
  refine spec_bind (key_from_spec hf y0.x.deref sq1.deref (A := (E.rounds p.disk.me v 0).x) (S := (E.rounds p.disk.me v 1).x)
    (by rw [vec_deref, ey0]; exact r0.1) (by
      rw [vec_deref]; convert hsq using 2; simp [Setting.rounds, Calls.cubes, eo₁, a1])) fun s hs => ?_
  refine spec_bind (t_of_spec ρ s.deref (by simpa using hs)) fun y ey => ?_
  rw [eρ] at ey
  rcases ey.cases with ⟨t, _, rfl, et, rfl, lt, nt⟩ | ⟨a, rfl, ea⟩
  swap
  · simp only [branch_err, try_err, bind_tc_ok, ← er, ok_bind, error_bind, ef, ea]; exact (spec_ok _).2 (Did.refuse h _)
  simp only [branch_ok, bind_tc_ok, ok_bind, error_bind, ef, et, pure_ok]
  have gt : GoodVector t := ⟨lt, by omega⟩
  have go : GoodVector o := ⟨lo, by omega⟩
  step
  refine spec_bind (next_view_spec law r.v2 o.deref (by simpa using lo) (by simpa using go.2)) fun a ea => ?_
  rw [vec_deref, hv.views.2.2.1] at ea
  refine spec_bind (open_tags_spec law r.pair x.me r.kd0 keygen.key.STEP_KEY a t.deref hm (by simpa using lt)
    (by simpa using gt.2)) fun u eu => ?_
  rw [vec_deref, hv.keys.2, hv.names.2, step_key_num, ea, h.me] at eu
  exact (spec_ok _).2 ⟨⟨by rw [toReply, eu], gt⟩, h.setView { hv with
    views := ⟨hv.views.1, hv.views.2.1, hv.views.2.2.1, hv.views.2.2.2.1, ea⟩
    values := values_of ⟨v1, v2, v3, rfl, rfl⟩ ⟨g1, g2, g3, gt, go⟩
    keyed := fun _ => ⟨by simpa using nt, rfl, by simpa using no, k2, k3⟩
    bound := fun _ => hv.bound (.inl c) }⟩

theorem party_finals_spec (h : Holds E x p) (other : Usize × alloc.vec.Vec U32) (tags) (g : GoodVector other.2) :
    keygen.Party.finals x other tags ⦃ r x' =>
      Did E (E.onFinal p (other.1.val, vals other.2.val) (strings tags.val)) r x' ⦄ := by
  unfold keygen.Party.finals Setting.onFinal
  rcases run_cases law h with ⟨r, v, back, er, ev, hv, on, e, -, -⟩ | ⟨back, on, e, -, -⟩
  swap
  · simp only [e, on, bind_tc_ok, branch_err, try_err]; exact (spec_ok _).2 (Did.refuse h _)
  simp only [e, on, bind_tc_ok, branch_ok, vec_copy]
  step as ⟨b, e1⟩
  obtain ⟨v1, v2, v3, v4, v5⟩ := hv.vals
  obtain ⟨g1, g2, g3, g4, g5⟩ := hv.good
  by_cases c : v.t = []
  · rw [if_pos (show b = true by simpa [e1, ← v4, vals] using c), if_pos c]
    exact (spec_ok _).2 (Did.refuse h _)
  obtain ⟨k1, k2, k3, k4, k5⟩ := hv.keyed c
  rw [if_neg (show ¬ b = true by simpa [e1, ← v4, vals] using c), if_neg c]
  obtain ⟨fr, efr⟩ := Option.isSome_iff_exists.1 k2
  simp only [efr, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
  refine spec_bind (accept_opening_spec law ⟨x.me, r.pair, r.kd0, keygen.key.STEP_KEY, r.v3⟩ r.t_vector.deref other tags h.me_lt
    (by simpa using g4.1) (by simpa using g4.2) g.1) fun y ey => ?_
  simp only [vec_deref, hv.keys.2, hv.names.2, step_key_num, hv.views.2.2.2.2, h.me, v4] at ey
  rcases ey.cases with ⟨t, _, rfl, et, rfl, lt, nt⟩ | ⟨a, rfl, ea⟩
  swap
  · simp only [branch_err, try_err, bind_tc_ok, ea]; exact (spec_ok _).2 (Did.refuse h _)
  have nt : t.val.length = 1536 := by rw [nt, ← k1, ← v4]; simp
  simp only [branch_ok, bind_tc_ok, et]
  step as ⟨s, es⟩
  obtain ⟨o₁, eo₁⟩ := Option.ne_none_iff_exists'.1 k4
  obtain ⟨a1, a2, a3⟩ := hv.o₁ o₁ eo₁
  have es : (alloc.slice.Slice.into_vec s).val = [r.o1, r.o2, r.o3, t] := by rw [es]; rfl
  have ev : vectors (alloc.slice.Slice.into_vec s).val = [v.o₁.getD [], v.o₂, v.o₃, vals t.val] := by
    simp [es, vectors, eo₁, a1, v1, v5]
  have gr : GoodReplies (alloc.slice.Slice.into_vec s).val := by
    have k : GoodVector r.o1 := ⟨a2, by rw [← a1] at a3; simp at a3; omega⟩
    have k' : GoodVector t := ⟨lt, by omega⟩
    rw [es]; simp [GoodReplies, k, k', g1, g5]
  refine spec_bind (rebuild_spec law x.disk r.list r.held.bytes _ h.disk_purpose h.disk.2.me (hv.list.1 ▸ hv.list.2.1)
    hv.list.2.2.2 fun z hz => (gr.2 z (by simpa using hz)).1) fun y ey => ?_
  rw [vec_deref, ev, hv.list.1, hv.list.2.2.1, h.disk.1] at ey
  rcases ey.cases with ⟨dn, f, rfl, ef, hf⟩ | ⟨a, rfl, ea⟩
  swap
  · simp only [branch_err, try_err, bind_tc_ok, ok_bind, error_bind, ea]; exact (spec_ok _).2 (Did.refuse h _)
  simp only [branch_ok, bind_tc_ok, ok_bind, error_bind, ef, pure_ok]
  rw [← ev]
  exact sign_final_spec law h dn hf _ (alloc.vec.Vec.new _) gr (by simp [ev, RepliesFit, eo₁, a3, k3, k5, nt])
    (by simp [toSigs, Sigs.Fits]) (hv.bound (.inr c))

end Refine.StatelessKeygen
