import Refine.Aggregate.Proof.Decode.Mtf
open aggregate_verify.table aggregate_verify.table.decode

namespace Refine.Aggregate.Load.Dec
open Aeneas Aeneas.Std Result Aeneas.Std.WP Refine.Aggregate.Packed.Dec aggregate_verify

@[step] theorem for_types_spec (keys : alloc.vec.Vec (Array U64 11#usize)) (set : Slice U64)
    (key : Array U64 11#usize) (most : Usize) : walk.for_types keys set key most ⦃ r keys' => IfOk r fun _ =>
      arr keyW keys'.val = forTypes (arr keyW keys.val) (nats set.val) (keyW key) ⦄ := by
  unfold walk.for_types walk.for_types_loop
  refine iter_loop (fun s : alloc.vec.Vec (Array U64 11#usize) × Array U64 11#usize => arr keyW s.1.val)
    (fun i t => t.push ((keyW key).set 0 ((nats set.val).getD i 0)))
    (fun _ s => ∀ x, (keyW s.2).set 0 x = (keyW key).set 0 x) (by simp) (fun _ => rfl) ?_ ?_
  · rintro j it it' ⟨ks, k⟩ - hj e l
    unfold walk.for_types_loop.body
    simp only [e, bind_tc_ok] at *
    split
    · simp
    have hj : j.val < set.val.length := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨k1, h1⟩
    step as ⟨ks1, h2⟩
    have : keyW k1 = (keyW k).set 0 x.val := by simp [h1, keyW, List.map_set]
    refine ⟨fun y => by rw [this, List.set_set, l], ?_⟩
    rw [h2, arr_push, this, l, nats_getD _ _ hj, hx]
  · rintro it ⟨ks, k⟩ e - h
    unfold walk.for_types_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [forTypes] using h⟩

def stR (rd : Rd) (w : walk.Walk) : St := (arr keyW w.keys.val, walkR w, cd rd.s)

abbrev setsR (sets : Slice (alloc.vec.Vec U64)) : _root_.Array (_root_.Array ℕ) := arr (fun s => nats s.val) sets.val

theorem read_keyed_run_spec (rd : Rd) (w : walk.Walk) (before : Slice (I64 × I64 × I64)) (k : Usize) (tpl : U32)
    (set : Slice U64) (coefs : Slice (field.E 4#usize)) (most : Usize) (h : Good rd.s) :
    walk.read_keyed_run CS rd w (before, k) tpl (set, coefs, most) ⦃ r rd' w' => IfOk r fun x => Good rd'.s ∧ ∀ b,
      runStep (arr lim coefs.val) (nats set.val) (arr recI before.val) tpl.val k.val (b, stR rd w) =
        (b.push (recI x), stR rd' w') ⦄ := by
  unfold walk.read_keyed_run
  simp only [uncurry_apply_pair]
  step as ⟨r, rd3, w3, hr⟩
  refine tried hr fun ⟨key, start⟩ ⟨g3, k3, f3⟩ => ?_
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  step as ⟨key1, h1⟩
  step as ⟨r, ks, hr⟩
  refine tried hr fun _ f4 => ?_
  have : keyW key1 = (keyW key).set 1 tpl.val := by simp [h1, keyW, List.map_set]
  refine (spec_ok _).2 ⟨g3, fun b => ?_⟩
  simp only [runStep, stR, f3, f4, this, k3]
  rfl

theorem read_block_spec (rd : Rd) (w : walk.Walk) (before : Slice (I64 × I64 × I64)) (tpl : U32)
    (sets : Slice (alloc.vec.Vec U64)) (coefs : Slice (field.E 4#usize)) (most : Usize) (h : Good rd.s) (i : ℕ) :
    walk.read_block CS rd w before tpl (sets, coefs, most) ⦃ r rd' w' => IfOk r fun x => Good rd'.s ∧
      readBlock (setsR sets) (arr lim coefs.val) tpl.val i (arr recI before.val, stR rd w) =
        (arr recI x.val, stR rd' w') ⦄ := by
  unfold walk.read_block walk.read_block_loop
  simp only [uncurry_apply_pair]
  step as ⟨r, rd1, hr⟩
  refine tried hr fun a ⟨g1, f1⟩ => ?_
  dsimp only
  step as ⟨r, hr⟩
  refine tried hr fun si es => ?_
  dsimp only
  split
  · simp
  have hs : si.val < sets.val.length := by scalar_tac
  step as ⟨r, rd2, hr⟩
  refine tried hr fun n ⟨g2, f2⟩ => ?_
  dsimp only
  have f1 : v 21 (cd rd.s) = _ := f1
  have f2 : v 22 (cd rd1.s) = _ := f2
  refine iter_loop (fun s : Rd × walk.Walk × alloc.vec.Vec (I64 × I64 × I64) => (arr recI s.2.2.val, stR s.1 s.2.1))
    (runStep (arr lim coefs.val) (nats sets.val[si.val].val) (arr recI before.val) tpl.val)
    (fun i s => Good s.1.s ∧ s.2.2.val.length = i) (by simp) ⟨g2, rfl⟩ ?_ ?_
  · rintro j it it' ⟨rd, w, b⟩ - hj e ⟨g, l⟩
    unfold walk.read_block_loop.body
    simp only [e, bind_tc_ok] at *
    step as ⟨s, h2⟩
    obtain ⟨⟨r, rd3, w3⟩, e3, hr⟩ := spec_imp_exists (read_keyed_run_spec rd w before j tpl s.deref coefs most g)
    simp only [e3, bind_tc_ok, uncurry_apply_pair]
    refine tried (show IfOk r _ from hr) fun start ⟨g3, f3⟩ => ?_
    dsimp only
    step as ⟨b1, h3⟩
    rw [deref_val, h2] at f3
    exact ⟨g3, by simp [h3, l], by rw [f3, h3, arr_push]⟩
  · rintro it ⟨rd3, w3, b⟩ e ⟨g, -⟩ h
    unfold walk.read_block_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, g, ?_⟩
    simp only [readBlock, stR, f1, f2, ← es, arr_getD _ _ _ hs]
    exact h.symm

theorem read_blocks_spec (rd : Rd) (w : walk.Walk) (tpl : U32) (sets : Slice (alloc.vec.Vec U64))
    (coefs : Slice (field.E 4#usize)) (most : Usize) (h : Good rd.s) :
    walk.read_blocks CS rd w tpl (sets, coefs, most) ⦃ r rd' w' => IfOk r fun _ => Good rd'.s ∧
      readBlocks (setsR sets) (arr lim coefs.val) tpl.val (stR rd w) = stR rd' w' ⦄ := by
  unfold walk.read_blocks walk.read_blocks_loop
  simp only [uncurry_apply_pair]
  step as ⟨r, rd1, hr⟩
  refine tried hr fun n ⟨g1, f1⟩ => ?_
  dsimp only
  split
  · simp
  have f1 : v 20 (cd rd.s) = _ := f1
  refine iter_loop (fun s : Rd × walk.Walk × alloc.vec.Vec (I64 × I64 × I64) => (arr recI s.2.2.val, stR s.1 s.2.1))
    (readBlock (setsR sets) (arr lim coefs.val) tpl.val) (fun _ s => Good s.1.s) (by simp) g1 ?_ ?_
  · rintro j it it' ⟨rd, w, b⟩ - hj e g
    unfold walk.read_blocks_loop.body
    simp only [e, bind_tc_ok] at *
    obtain ⟨⟨r, rd3, w3⟩, e3, hr⟩ := spec_imp_exists (read_block_spec rd w b.deref tpl sets coefs most g j.val)
    simp only [e3, bind_tc_ok, uncurry_apply_pair]
    refine tried (show IfOk r _ from hr) fun x ⟨g3, f3⟩ => ?_
    rw [deref_val] at f3
    simp [g3, f3]
  · rintro it ⟨rd3, w3, b⟩ e g h
    unfold walk.read_blocks_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, g, ?_⟩
    simp only [readBlocks, stR, f1]
    exact (congrArg Prod.snd h).symm

@[step] theorem read_terms_spec (rd : Rd) (nt : Usize) (sets : Slice (alloc.vec.Vec U64))
    (coefs : Slice (field.E 4#usize)) (max_terms : Usize) (h : Good rd.s) :
    walk.read_terms CS rd nt sets coefs max_terms ⦃ r rd' => IfOk r fun keys => Good rd'.s ∧
      (readTerms nt.val (arr (fun s => nats s.val) sets.val) (arr lim coefs.val) (cd rd.s)).1 = arr keyW keys.val ∧
      (readTerms nt.val (arr (fun s => nats s.val) sets.val) (arr lim coefs.val) (cd rd.s)).2.2 = cd rd'.s ⦄ := by
  unfold walk.read_terms walk.read_terms_loop
  refine iter_loop (fun s : Rd × walk.Walk => stR s.1 s.2)
    (fun j t => readBlocks (setsR sets) (arr lim coefs.val) (j % 2 ^ 32) t) (fun _ s => Good s.1.s) (by simp) h ?_ ?_
  · rintro j it it' ⟨rd, w⟩ - hj e g
    unfold walk.read_terms_loop.body
    simp only [e, bind_tc_ok, lift] at *
    obtain ⟨⟨r, rd3, w3⟩, e3, hr⟩ := spec_imp_exists (read_blocks_spec rd w (UScalar.cast .U32 j) sets coefs max_terms g)
    simp only [e3, bind_tc_ok, uncurry_apply_pair]
    refine tried (show IfOk r _ from hr) fun x ⟨g3, f3⟩ => ?_
    rw [UScalar.cast_val_eq] at f3
    simp only [spec_ok, true_and]
    exact ⟨g3, f3.symm⟩
  · rintro it ⟨rd3, w3⟩ e g h
    unfold walk.read_terms_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, g, (congrArg Prod.fst h).symm, (congrArg (·.2.2) h).symm⟩

def termR (x : terms.Term 4#usize) : Packed.RTerm :=
  ⟨x.ty.val, x.tpl.val, x.run.r0.val, x.run.sr.val, x.run.c0.val, x.run.sc.val, x.run.len.val, lim x.coef⟩

theorem from_four_lim (a b c d : U64) :
    terms.from_four 4#usize (Array.make 4#usize [a, b, c, d]) ⦃ e => lim e = (a.val, b.val, c.val, d.val) ⦄ := by
  unfold terms.from_four
  step as ⟨z, _, hz⟩
  step as ⟨x0, h0⟩
  step as ⟨a0, g0⟩
  step as ⟨x1, h1⟩
  step as ⟨a1, g1⟩
  step as ⟨x2, h2⟩
  step as ⟨y, back, _, g2⟩
  rw [if_pos (by decide)]
  step as ⟨x3, h3⟩
  step as ⟨a3, g3⟩
  exact lim_val (by simp [g3, g2, g1, g0, hz, h0, h1, h2, h3])

@[step] theorem terms_of_spec (keys : Slice (Array U64 11#usize)) :
    walk.terms_of 4#usize keys ⦃ ts => ts.val.map termR = keys.val.map fun k => termOf (keyW k) ⦄ := by
  unfold walk.terms_of walk.terms_of_loop
  refine exit_loop (fun i (s : alloc.vec.Vec (terms.Term 4#usize)) =>
    s.val.map termR = (keys.val.take i).map fun k => termOf (keyW k)) (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' ts hi e h
    unfold walk.terms_of_loop.body
    simp only [e, bind_tc_ok, lift]
    have hi' : i.val < keys.val.length := by scalar_tac
    have hl : ts.val.length = i.val := by
      have := congrArg List.length h
      simp at this; omega
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (Slice.index_usize_spec keys i hi')
    have g : ∀ j : Usize, j.val < 11 → Array.index_usize a j = ok a.val[j.val]! := fun j hj => by
      obtain ⟨x, e, hx⟩ := spec_imp_exists (Array.index_usize_spec a j (by simpa using hj))
      rw [e, hx, getElem!_pos a.val j.val (by simpa using hj)]
    simp only [uncurry_apply_pair, ea, bind_tc_ok]
    simp (disch := decide) only [g, bind_tc_ok]
    step with from_four_lim as ⟨f, hf⟩
    step as ⟨ts', hts⟩
    have k : ∀ j, (keyW a).getD j 0 = a.val[j]!.val := fun j => by
      simp only [keyW, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem!_eq_getElem?_getD]
      cases a.val[j]? <;> rfl
    rw [hts, List.map_append, h, List.take_succ_eq_append_getElem hi', ← ha, List.map_append]
    simp only [List.map_cons, List.map_nil, termR, termOf, k, hf, UScalar.cast_val_eq]
    rfl
  · rintro it ts e h
    unfold walk.terms_of_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, by rw [h, List.take_of_length_le (by scalar_tac)]⟩

end Refine.Aggregate.Load.Dec
