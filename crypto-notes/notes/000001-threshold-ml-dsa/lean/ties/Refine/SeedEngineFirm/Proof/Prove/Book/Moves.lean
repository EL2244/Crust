import Refine.SeedEngineFirm.Proof.Prove.Book.Each
/-! # Sums, values and inputs of a book -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)
open Refine.SeedEngineFirm.Proof
theorem map_at {α β : Type} {f : α → β} {l l' : List α} (e : l.map f = l'.map f) {i : ℕ} (h : i < l.length) (h' : i < l'.length) : f l[i] = f l'[i] := by
  have := congrArg (·[i]?) e
  simpa [h, h'] using this
/-- Stars of one degree and one shape have lists of one length. -/
theorem star_shape {s s' : Star} (m : 0 < s.m) (em : s.m = s'.m)
    (e : (s.m * s.lin.length, s.lefts.map (fun a => (a.1, a.2.1, s.m * a.2.2.length)), s.rights.map (s.m * ·.length)) =
      (s'.m * s'.lin.length, s'.lefts.map (fun a => (a.1, a.2.1, s'.m * a.2.2.length)), s'.rights.map (s'.m * ·.length))) :
    (s.lin.length, s.lefts.map (fun a => (a.1, a.2.1, a.2.2.length)), s.rights.map (·.length)) =
      (s'.lin.length, s'.lefts.map (fun a => (a.1, a.2.1, a.2.2.length)), s'.rights.map (·.length)) := by
  have := congrArg (fun t : ℕ × List (ℕ × ℕ × ℕ) × List ℕ => (t.1 / s.m, t.2.1.map fun a => (a.1, a.2.1, a.2.2 / s.m), t.2.2.map (· / s.m))) e
  simpa only [← em, List.map_map, Function.comp_def, Nat.mul_div_cancel_left _ m] using this
theorem bump {p : fp.P} (hp : RedS p.val) {c x} (hc : IsS c (resS p.val[0]! + x)) : IsP26 (Std.Array.set p 0#usize c) (elP p + inP x) := by
  have e (i : ℕ) (hi : i < 26) : (Std.Array.set p 0#usize c).val[i]! = if i = 0 then c else p.val[i]! := by
    rw [Array.set_val_eq, getElem!_pos _ _ (by simpa using hi), List.getElem_set, getElem!_pos p.val _ (by simpa using hi)]
    simp [eq_comm]
  refine isP26_of (fun i => resS p.val[i]! + if i = 0 then x else 0) (fun i hi => ?_) ?_
  · rw [e i hi]
    split
    · next k => rw [k]; exact hc
    · rw [add_zero]; exact isS_self (redS_get hp i)
  · simp only [inP_add, add_mul, sum_add_distrib, inP_res, ← elP_eq]
    rw [sum_eq_single 0 (fun i _ k => by rw [if_neg k, inP_zero, zero_mul]) (by simp)]; simp

variable (W : Words64) {b : check.prove.Book} {y : Book} (h : IsBook b y) (ok : y.Ok)
include W h ok
theorem book_add {b' y'} (h' : IsBook b' y') (ok' : y'.Ok) (e : y.shape = y'.shape) (em : y.stars.map (·.m) = y'.stars.map (·.m)) :
    check.prove.Book.add b b' ⦃ r => IsBook r (y.add y') ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.rows
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h'.rows
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ok.rows
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := ok'.rows
  simp only [Book.shape, Prod.mk.injEq, List.cons.injEq, Book.sizes, List.map_inj_left] at e
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, -⟩, -, -, ⟨e1, e2, e3, e4, e5, e6, -⟩, es, eg⟩ := e
  have ls : y.stars.length = y'.stars.length := by simpa using congrArg List.length es
  have lg : y.grids.length = y'.grids.length := by simpa using congrArg List.length eg
  have star (i : ℕ) (hi : i < y.stars.length) := star_shape (by rcases (ok.star (List.getElem_mem hi)).1.1 with k | k | k <;> omega)
    (map_at em hi (ls ▸ hi)) (map_at es hi (ls ▸ hi))
  have ts : y.stars.map (·.rights.flatten.length) = y'.stars.map (·.rights.flatten.length) := List.ext_getElem (by simpa using ls) fun i a _ => by
    simp only [List.getElem_map, List.length_flatten]
    exact congrArg List.sum (congrArg (·.2.2) (star i (by simpa using a)))
  have tg : (y.grids.map fun g => g.outer * g.inner) = y'.grids.map fun g => g.outer * g.inner := by
    simpa [Function.comp_def] using congrArg (List.map fun t : List ℕ × Option ℕ × Option ℕ => t.1[0]! * t.1[3]!) eg
  rw [ts] at s4; rw [tg] at s3
  unfold check.prove.Book.add check.prove.Book.add_loop0 check.prove.Book.add_loop1
  refine spec_bind (add_spec W (levelsK W) h1 o1 k1 p1 (by rw [← o1.1, ← p1.1, e1]) (by omega)) fun _ r1 => ?_
  refine spec_bind (add_spec W (levelsF W) h2 o2 k2 p2 (by rw [← o2.1, ← p2.1, e2]) (by omega)) fun _ r2 => ?_
  refine spec_bind (add_spec W (levelsP W) h3 o3 k3 p3 (by rw [← o3.1, ← p3.1, e3]) (by omega)) fun _ r3 => ?_
  refine spec_bind (add_spec W (levelsA W) h4 o4 k4 p4 (by rw [← o4.1, ← p4.1, e4]) (by omega)) fun _ r4 => ?_
  refine spec_bind (add_spec W (levelsB W) h5 o5 k5 p5 (by rw [← o5.1, ← p5.1, e5]) (by omega)) fun _ r5 => ?_
  refine spec_bind (add_spec W (Slots.levelsG W) h6 o6 k6 p6 (by rw [← o6.1, ← p6.1, e6]) (by omega)) fun _ r6 => ?_
  refine spec_bind (place_loop h.parts.1 _ (.zipWith Star.add y.stars y'.stars) (by simp [ls]) ?_
    fun it it' x e => by simp [check.prove.Book.add_loop0.body, e]) fun v hv => ?_
  · intro i it it' x a back hi e ea ha
    have l := h'.parts.1.length_eq
    simp only [check.prove.Book.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair, ea, cell_eq b'.stars i (by omega), List.getElem_zipWith]
    exact spec_bind (star_add W ha (ok.star (List.getElem_mem hi)).1 (ok.star (List.getElem_mem hi)).2 (rel_get h'.parts.1 _ (ls ▸ hi))
      (map_at em hi (ls ▸ hi)) (star _ hi)) fun c hc => (spec_ok _).2 ⟨c, rfl, hc⟩
  refine spec_bind (place_loop h.parts.2 _ (.zipWith Grid.add y.grids y'.grids) (by simp [lg]) ?_
    fun it it' x e => by simp [check.prove.Book.add_loop1.body, e]) fun v' hv' => (spec_ok _).2 ⟨⟨r1, r2, r3, r4, r5, r6⟩, ⟨hv, hv'⟩, h.shorts⟩
  intro i it it' x a back hi e ea ha
  have l := h'.parts.2.length_eq
  simp only [check.prove.Book.add_loop1.body, e, bind_tc_ok, uncurry_apply_pair, ea, cell_eq b'.grids i (by omega), List.getElem_zipWith]
  exact spec_bind (grid_add ha (ok.grid (List.getElem_mem hi)).1 (rel_get h'.parts.2 _ (lg ▸ hi)) (ok'.grid (List.getElem_mem (lg ▸ hi))).1
    (congrArg (·.1) (map_at eg hi (lg ▸ hi)))) fun c hc => (spec_ok _).2 ⟨c, rfl, hc⟩
theorem book_constants : check.prove.Book.constants b ⦃ r => List.Forall₂ (fun a c => a.1 = c.1 ∧ c.2 a.2) r.val (constants b) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.rows
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ok.rows
  have := umax W; have := ok.sum
  have l1 := h.parts.1.length_eq; have l2 := h.parts.2.length_eq
  have ring (i : Usize) (r) (e : [Ring.K, .F, .P26, .L 17#usize, .L 22#usize, .Large6][i.val]? = some r) :
      check.prove.RINGS.index_usize i ⦃ a => a = r ⦄ := array_get i (by unfold check.prove.RINGS; exact e)
  unfold check.prove.Book.constants check.prove.Book.constants_loop0 check.prove.Book.constants_loop1 constants
  refine spec_bind (constants_spec W (levelsK W) h1 o1) fun d1 e1 => spec_bind (constants_spec W (levelsF W) h2 o2) fun d2 e2 => ?_
  refine spec_bind (constants_spec W (levelsP W) h3 o3) fun d3 e3 => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (parts_loop h.parts.2 _ (fun u _ s => ∃ l, s.val = [(.K, d1), (.F, d2), (.P26, d3)] ++ l ∧ List.Forall₂ (fun a g => a.1 = Ring.Short ∧
      ∃ v, a.2 = .Residues v ∧ v.val = g.lin.val ++ g.left.val ++ g.right.val) l u)
    (fun s => ∃ l, s.val = [(.K, d1), (.F, d2), (.P26, d3)] ++ l ∧ List.Forall₂ (fun a g => a.1 = Ring.Short ∧
      ∃ v, a.2 = .Residues v ∧ v.val = g.lin.val ++ g.left.val ++ g.right.val) l b.grids.val) _
    ⟨[], by simp [alloc.slice.Slice.into_vec], .nil⟩ ?_ ?_) ?_
  · rintro i it it' s a z u w r e c ha ey lu ⟨l, el, hl⟩
    obtain ⟨m1, m2, m3⟩ := ha.lengths
    have := (ok.grid (g := z) (by simp [ey])).2
    have := hl.length_eq
    have := congrArg List.length ey
    simp only [check.prove.Book.constants_loop0.body, e, bind_tc_ok, uncurry_apply_pair, c]
    refine spec_bind (joined_spec W _ (fun _ => rfl) _ _ _ (by unfold cap at *; simp; omega)) fun v ev => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [el] at *; omega)) fun o eo => (spec_ok _).2 ⟨_, rfl, _, by rw [eo, el, List.append_assoc], ?_⟩
    exact List.rel_append hl (.cons ⟨rfl, v, rfl, by simpa using ev⟩ .nil)
  · intro it it' s e g
    simp only [check.prove.Book.constants_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  rintro s ⟨l, el, hl⟩
  have ll := hl.length_eq
  refine spec_bind (ring _ _ rfl) fun r4 q4 => spec_bind (constants_spec W (levelsA W) h4 o4) fun d4 e4 => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [el]; omega)) fun s4 p4 => spec_bind (ring _ _ rfl) fun r5 q5 => ?_
  refine spec_bind (constants_spec W (levelsB W) h5 o5) fun d5 e5 => spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [el, p4]; omega)) fun s5 p5 => ?_
  refine spec_bind (ring _ _ rfl) fun r6 q6 => spec_bind (constants_spec W (Slots.levelsG W) h6 o6) fun d6 e6 => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [el, p4, p5]; omega)) fun s6 p6 => ?_
  refine parts_loop h.parts.1 _ (fun u _ s => ∃ l, s.val = s6.val ++ l ∧ List.Forall₂ (fun a g => a.1 = Ring.Z 17#usize ∧
      ∃ v, a.2 = .Wide v ∧ v.val = g.lin.val ++ g.lefts.val.flatMap (·.2.2.val) ++ g.rights.val.flatMap (·.val)) l u) _ _ ⟨[], by simp, .nil⟩ ?_ ?_
  · rintro i it it' s a z u w r e c ha ey lu ⟨l, el', hl⟩
    obtain ⟨o, hs⟩ := ok.star (s := z) (by simp [ey])
    have := hl.length_eq
    have := congrArg List.length ey
    simp only [check.prove.Book.constants_loop1.body, e, bind_tc_ok, uncurry_apply_pair, c]
    refine spec_bind (star_constants W ha o hs) fun v ev => spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [el, el', p4, p5, p6] at *; omega)) fun o eo => ?_
    exact (spec_ok _).2 ⟨_, rfl, _, by rw [eo, el', List.append_assoc], List.rel_append hl (.cons ⟨rfl, v, rfl, ev⟩ .nil)⟩
  · rintro it it' s e ⟨l', el', hl'⟩
    simp only [check.prove.Book.constants_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [el', p6, p5, p4, el, List.append_assoc _ [_] [_], List.append_assoc _ [_] (_ ++ _)]
    exact List.rel_append (List.rel_append (List.rel_append (.cons ⟨rfl, e1⟩ (.cons ⟨rfl, e2⟩ (.cons ⟨rfl, e3⟩ .nil)))
      (List.forall₂_map_right_iff.2 hl)) (.cons ⟨q4, e4⟩ (.cons ⟨q5, e5⟩ (.cons ⟨q6, e6⟩ .nil)))) (List.forall₂_map_right_iff.2 hl')
theorem book_inner : check.prove.Book.inner b ⦃ r => ∃ s d, r.val = .Residues s :: d ∧ Shorts s.val y.shortInner ∧ Each Field.Holds d y.inner ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.rows
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ok.rows
  unfold check.prove.Book.inner check.prove.Book.inner_loop
  refine spec_bind (fromElem_spec _ _ rfl _) fun s es => ?_
  refine spec_bind (parts_loop h.parts.2 _ (fun _ w s => s.val.length = y.shorts ∧ Shorts s.val (w.foldl (init := .replicate y.shorts 0) fun l g =>
    g.ends.elim l fun a => l.take a ++ g.values ++ l.drop (a + g.lin.length))) (fun s => Shorts s.val y.shortInner) _
    ⟨by simp [es, h.shorts.1], by rw [es, h.shorts.1]; exact are_replicate (good := low) isS_zero _⟩ ?_ ?_) fun s1 hs1 => ?_
  · rintro i it it' s a z u w r e c ha ey - ⟨g1, g2⟩
    obtain ⟨o, hs⟩ := ok.grid (g := z) (by simp [ey])
    have l := Are.length (good := low) g2
    simp only [check.prove.Book.inner_loop.body, e, bind_tc_ok, uncurry_apply_pair, c, alloc.vec.Vec.deref_mut, lift]
    refine spec_bind (grid_inner W ha o hs (s := s.slice) g2 (by omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_, by rw [List.foldl_append]; exact hv⟩
    rw [vec_mk_val, Are.length (good := low) hv]
    cases k : z.ends with
    | none => exact l ▸ g1
    | some n =>
      have := o.2.2.2.2.2.2.1 n k
      rw [Option.elim_some, List.length_append, List.length_append, List.length_take, List.length_drop, ← l, Grid.values, List.length_map,
        List.length_range]
      omega
  · intro it it' s e g
    simp only [check.prove.Book.inner_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.2⟩
  refine spec_bind (inner_spec W (levelsA W) h4 o4) fun _ e4 => spec_bind (inner_spec W (levelsB W) h5 o5) fun _ e5 => ?_
  refine spec_bind (inner_spec W (Slots.levelsG W) h6 o6) fun _ e6 => spec_bind (inner_spec W (levelsK W) h1 o1) fun _ e1 => ?_
  refine spec_bind (inner_spec W (levelsF W) h2 o2) fun _ e2 => spec_bind (inner_spec W (levelsP W) h3 o3) fun _ e3 => ?_
  exact (spec_ok _).2 ⟨s1, _, rfl, hs1, _, _, _, _, _, _, rfl, e1, e2, e3, e4, e5, e6⟩
theorem book_enter (inputs : Slice store.Data) {s d z e} (ei : inputs.val = s :: d) (hs : (∃ l, s = .Residues l ∧ Shorts l.val z) ∨ s = .None ∧ z = [])
    (lz : z.length = y.shorts) (he : Each Given d e)
    (le : List.Forall₂ (· ≤ ·) (y.sizes.map (·[2]!)) [e.k.length, e.f.length, e.p.length, e.a.length, e.b.length, e.g.length]) :
    check.prove.Book.enter b inputs ⦃ r => IsBook r (y.enter z e) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.rows
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ok.rows
  obtain ⟨d1, d2, d3, d4, d5, d6, rfl, g1, g2, g3, g4, g5, g6⟩ := he
  simp only [Book.sizes, List.map_cons, List.map_nil, List.forall₂_cons, List.getElem!_cons_succ, List.getElem!_cons_zero] at le
  obtain ⟨l1, l2, l3, l4, l5, l6, -⟩ := le
  have get (i : Usize) (a) (k : [s, d1, d2, d3, d4, d5, d6][i.val]? = some a) : inputs.index_usize i ⦃ r => r = a ⦄ := slice_get i (ei ▸ k)
  unfold check.prove.Book.enter check.prove.Book.enter_loop0 check.prove.Book.enter_loop1
  refine spec_bind (get _ _ rfl) fun _ k => k ▸ spec_bind (Pₘ := fun r => Shorts r.val z) ?_ fun t ht => ?_
  · rcases hs with ⟨l, rfl, hl⟩ | ⟨rfl, rfl⟩
    · exact (spec_ok _).2 (by rwa [deref_val])
    · simp [store.Data.residues, Shared0Slice.Insts.CoreDefaultDefault.default, Shorts, RedS]
  refine spec_bind (place_loop h.parts.2 _ (y.grids.map (·.enter z)) (by simp) ?_
    fun it it' x e => by simp [check.prove.Book.enter_loop0.body, e]) fun v hv => ?_
  · intro i it it' x a back hi e ea ha
    simp only [check.prove.Book.enter_loop0.body, e, bind_tc_ok, uncurry_apply_pair, ea, List.getElem_map]
    exact spec_bind (grid_enter W ha (ok.grid (List.getElem_mem hi)).1 (ok.grid (List.getElem_mem hi)).2 ht lz.ge) fun c hc => (spec_ok _).2 ⟨c, rfl, hc⟩
  let f : List P26 → ℕ × ℕ × Fs → List P26 := fun l a => l.modify a.1 (· + inP (z.getD a.2.1 0 * a.2.2))
  refine spec_bind (parts_loop h.shorts.2 _ (fun _ w r => r.lin.val.length = y.p.lin.length ∧ IsRows fieldP r { y.p with lin := w.foldl f y.p.lin })
    (fun r => r.lin.val.length = y.p.lin.length ∧ IsRows fieldP r { y.p with lin := y.spent.foldl f y.p.lin }) _ ⟨h3.lengths.1, h3⟩ ?_ ?_)
    fun p ⟨lp, hp⟩ => ?_
  · rintro i it it' r ⟨a1, a2, a3⟩ c u w rest e k ⟨q1, q2, q3⟩ ey - ⟨m1, m2⟩
    obtain ⟨b1, b2⟩ := ok.parts.2.2 c (by simp [ey])
    dsimp only at q1 q2 q3
    simp only [check.prove.Book.enter_loop1.body, e, bind_tc_ok, uncurry_apply_pair, k]
    refine spec_bind (item_at r.lin a1 (by omega)) fun x ex => spec_bind (array_at x _ (by simp)) fun x0 e0 => ?_
    have hx := ex ▸ Are.get m2.1 (i := a1.val) (by omega)
    refine spec_bind (slice_is (good := low) ht a2 (by rw [Are.length (good := low) ht]; omega)) fun t2 h2 => ?_
    refine spec_bind (fp.mul_spec t2 a3 h2 q3) fun t3 h3 => spec_bind (fp.add_spec x0 t3 (e0 ▸ isS_self (redS_get hx.1 _)) h3) fun t4 h4 => ?_
    rw [alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec r.lin a1 (by simp; omega)) ?_
    rintro ⟨x', back⟩ ⟨ex', eb⟩
    refine spec_bind (Array.update_spec x' _ t4 (by simp)) fun x2 e2 => (spec_ok _).2 ⟨_, rfl, by simp [eb, m1], ?_, m2.2⟩
    have := bump hx.1 (e0 ▸ h4)
    rw [show elP x = _ from hx.2] at this
    simp only [eb, alloc.vec.Vec.set_val_eq, List.foldl_append, List.foldl_cons, List.foldl_nil, f]
    rw [modify_eq _ _ (by rw [← Are.length m2.1]; omega), ← q1, ← q2, e2, ex', ← ex]
    exact Are.set m2.1 this _
  · intro it it' r e g
    simp only [check.prove.Book.enter_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  have op : Rows.Ok { y.p with lin := y.spent.foldl f y.p.lin } := by
    have := Are.length hp.1
    unfold Rows.Ok at o3 ⊢
    dsimp only at this ⊢
    rwa [← this, lp]
  refine spec_bind (get _ _ rfl) fun _ k => k ▸ spec_bind (enter_spec W (levelsK W) h1 o1 g1 l1) fun _ r1 => ?_
  refine spec_bind (get _ _ rfl) fun _ k => k ▸ spec_bind (enter_spec W (levelsF W) h2 o2 g2 l2) fun _ r2 => ?_
  refine spec_bind (get _ _ rfl) fun _ k => k ▸ spec_bind (enter_spec W (levelsP W) hp op g3 l3) fun _ r3 => ?_
  refine spec_bind (get _ _ rfl) fun _ k => k ▸ spec_bind (enter_spec W (levelsA W) h4 o4 g4 l4) fun _ r4 => ?_
  refine spec_bind (get _ _ rfl) fun _ k => k ▸ spec_bind (enter_spec W (levelsB W) h5 o5 g5 l5) fun _ r5 => ?_
  refine spec_bind (get _ _ rfl) fun _ k => k ▸ spec_bind (enter_spec W (Slots.levelsG W) h6 o6 g6 l6) fun _ r6 => ?_
  exact (spec_ok _).2 ⟨⟨r1, r2, r3, r4, r5, r6⟩, ⟨h.parts.1, hv⟩, h.shorts⟩

end Refine.SeedEngineFirm.Prove
