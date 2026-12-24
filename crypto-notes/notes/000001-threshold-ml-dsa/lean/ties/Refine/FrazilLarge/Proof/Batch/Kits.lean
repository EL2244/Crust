import Refine.FrazilLarge.Proof.Batch.Parts
/-! # The number and the verdicts follow their scripts -/
noncomputable section
namespace Refine.FrazilLarge.Script
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made Items)
open frazil_large.batch (Builder Batch)
open large_engine.base (Ring Planes Data)
open large_engine.program (Program Plan Wire Shape To Lifted)
open large_engine.run (Run)
open seed_engine (Abort)
open Refine.Frazil.Tables (Ops Form slice vector close rows «alias» halves Runs calls form FitRows other)
open Refine.Frazil.Tables.Proof
open Refine.LargeEngine.Build (word_eq vec_eq word_of_val vec_of_val)
open frazil.tables (Table Constants Terms Value)
open ControlFlow
variable {k : Constants} [W : Fact Words64]
local instance : Inhabited Table := ⟨⟨0#usize, default⟩⟩

omit W in
/-- A lifted source and its weight. -/
theorem drawn_sim {α : Type} {R : α → (Wire × Wire × Wire) × Program → Prop} (c : Builder) (i sets : Usize) (hi : i.val < 64)
    (f : Lifted → Wire × Wire → Builder → Result α) (h : ∀ l x c, f l x c ⦃ a => R a ((l.bit, x), c) ⦄) : Sim (do
      let i1 ← 64#usize - i
      let (l, p) ← Program.lift c .Wide i1 none sets
      let i2 ← 1#u64 <<< i
      let (x, c') ← Builder.weighed p l i2
      f l x c') (drawnBit i.val sets.val c) R := by
  refine .step (Usize.sub_spec (x := 64#usize) (y := i) (by simp; omega)) fun j hj => ?_
  rw [drawnBit, run_bind, lift, ← word_eq (show j.val = 64 - i.val by simpa using hj.1), word_of_val]
  refine .bind' (.refl _) ?_
  rintro ⟨l, c1⟩ _ rfl
  refine .step (shl_spec i hi) fun w hw => ?_
  rw [weighed_eq, hw, run_map]
  refine .bind' (.refl _) ?_
  rintro ⟨x, c2⟩ _ rfl
  exact .last (h l x c2)
theorem number_sim (hk : frazil.tables.constants .Three = ok k) (c : Builder) (sets : Usize) (hs : sets.val ≤ 2 ^ 10) :
    Sim (Builder.number c sets) (number k sets.val c) fun a s => ((a.1.1, a.1.2.val), a.2) = s ∧ a.1.2.val.length = 7 := by
  have big := Build.umax
  have dg := (shaped hk).digits
  have three : k.digits.val.length = 3 := dg.length_eq
  unfold Builder.number number Builder.number_loop0 Builder.number_loop1 Builder.number_loop2 Builder.number_loop3
  rw [hk, bind_tc_ok, run_bind, mapM_eq, List.range_eq_range', foldlM_run]
  let I (n : ℕ) (s : Builder × alloc.vec.Vec (Wire × Wire) × alloc.vec.Vec Wire) (t : List (Wire × Wire × Wire) × Program) : Prop :=
    s.1 = t.2 ∧ s.2.1.val = t.1.map (·.2) ∧ s.2.2.val = (t.1.drop 57).map (·.1) ∧ t.1.length = n
  refine .bind' (Sim.loop _ _ I (I 64) 64#usize ?_ ?_ _ 0#usize _ _ rfl ⟨rfl, rfl, rfl, rfl⟩) ?_
  · rintro i it it' ⟨c, u, v⟩ ⟨t, _⟩ hi nx ⟨rfl, h1, h2, h3⟩
    replace hi : i.val < 64 := hi
    dsimp only at h1 h2 h3
    have : u.val.length ≤ 64 ∧ v.val.length ≤ 64 := by rw [h1, h2]; simp; omega
    simp only [Builder.number_loop0.body, nx, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .right (drawn_sim (R := fun r s => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' (t ++ [s.1], s.2)) c i sets hi _ fun l x c => ?_)
      fun _ _ h => ⟨_, rfl, h⟩
    refine spec_bind (push_ok u x (by omega)) fun u' hu => ?_
    split
    · refine spec_bind (push_ok v l.bit (by omega)) fun v' hv => (spec_ok _).2 ⟨_, rfl, rfl, by simp [hu, h1], ?_, by simp [h3]⟩
      rw [List.drop_append_of_le_length (by scalar_tac), List.map_append, ← h2]; exact hv
    · refine (spec_ok _).2 ⟨_, rfl, rfl, by simp [hu, h1], ?_, by simp [h3]⟩
      rw [List.drop_of_length_le (by simp; scalar_tac), h2, List.drop_of_length_le (by scalar_tac)]
  · rintro it it' ⟨c, u, v⟩ t nx h
    exact ⟨_, by simp only [Builder.number_loop0.body, nx, bind_tc_ok, uncurry_apply_pair], h⟩
  rintro ⟨c1, ps, cell⟩ ⟨circle, _⟩ ⟨rfl, e1, e2, e3⟩
  dsimp only at e1 e2 e3
  rw [run_bind]
  refine .bind' (map_loop (fun (x : Wire × Wire) (y : Wire × Wire × Wire) => x = y.2) _ _ _ 22#usize 43#usize c1 _ rfl (by simp; omega) ?_ ?_) ?_
  · intro i it it' c v lo hi nx l
    replace hi : i.val < 43 := hi
    replace lo : 22 ≤ i.val := lo
    rw [show (List.range' 22 21)[i.val - (22#usize).val]! = i.val by rw [getElem!_pos _ _ (by simp; omega)]; simp; omega]
    simp only [Builder.number_loop1.body, nx, bind_tc_ok, uncurry_apply_pair]
    exact drawn_sim c i sets (by omega) _ fun _ x _ => spec_bind (push_ok v x l) fun v' hv => (spec_ok _).2 ⟨x, v', rfl, hv, rfl⟩
  · intro it it' c w nx
    simp only [Builder.number_loop1.body, nx, bind_tc_ok, uncurry_apply_pair]
  rintro ⟨c2, less⟩ ⟨low, _⟩ ⟨rfl, m, h1, h2, h3⟩
  obtain rfl : less.val = m := h1
  replace h2 : less.val = low.map (·.2) := by simpa using map_of (φ := id) h2
  rw [run_bind, foldlM_index, foldlM_run]
  let J (n : ℕ) (s : Builder × alloc.vec.Vec (Wire × Wire)) (t : (List (Wire × Wire) × ℕ) × Program) : Prop :=
    s.1 = t.2 ∧ s.2.val = less.val ++ t.1.1 ∧ t.1.1.length ≤ 7 * n
  refine .bind' (Sim.loop _ _ (fun n (s : Builder × alloc.vec.Vec (Wire × Wire) × Usize) t => J n (s.1, s.2.1) t ∧ s.2.2.val = t.1.2 ∧ t.1.2 ≤ 43 + 7 * n)
    (J 3) k.digits.len ?_ ?_ _ 0#usize _ _ (by simp) ⟨⟨rfl, by simp, le_rfl⟩, rfl, le_rfl⟩) ?_
  · rintro d it it' ⟨c, v, a⟩ ⟨⟨t, _⟩, _⟩ hd nx ⟨⟨rfl, g1, g2⟩, rfl, g3⟩
    replace hd : d.val < k.digits.val.length := hd
    dsimp only at g1 g2 g3
    obtain ⟨fit, -, zero⟩ := dg.get hd (dg.length_eq ▸ hd)
    simp only [Builder.number_loop2.body, nx, bind_tc_ok, uncurry_apply_pair, Build.idx k.digits d hd, getElem!_pos k.digits.val d.val hd, run_bind, run_map]
    rw [List.get_eq_getElem] at fit zero
    generalize k.digits.val[d.val] = T at *
    have := fit.bits
    have := fit.cells.2.2
    obtain ⟨w, ew, hw⟩ := spec_imp_exists (index_spec T _ fit)
    rw [← hw] at fit this
    simp only [ew, bind_tc_ok, width_eq fit]
    refine .step (Usize.add_spec (x := w) (y := T.bits) (by omega)) fun u hu => ?_
    rw [← hu]
    refine .bind' (bits_sim c u sets ((Nat.mul_le_mul (show u.val ≤ 2 ^ 7 by omega) hs).trans_lt (by norm_num))) ?_
    rintro ⟨x, c1⟩ ⟨_, _⟩ ⟨rfl, lx, rfl⟩
    dsimp only at lx
    refine .step (digits_spec w this) fun f hf => ?_
    refine .step (P := fun s => s.val = x.val.take w.val) (by step as ⟨s, hs, _⟩; simpa [List.slice] using hs) fun s1 h1 => ?_
    refine .step (P := fun s => s.val = x.val.drop w.val) (by step as ⟨s, hs, _⟩; exact hs) fun s2 h2 => ?_
    refine .bind' (digit_forms_sim c1 T w s1 s2 fit (by omega) h1 h2 hf) ?_
    rintro ⟨sums, c2⟩ ⟨_, _⟩ ⟨⟨rfl, ls, rfl⟩, short⟩
    dsimp only at ls short
    refine .bind' (lift_sim c2 .Wide a sets sums none v (by simp [bitsOf]) (fun t ht => ⟨(short t ht).1, fun o => by simp [(short t ht).2 zero] at o⟩)
      (by simp only [bitsOf]; omega) (by rw [g1, List.length_append, h3]; simp; omega)) ?_
    rintro ⟨c3, v'⟩ ⟨y, _⟩ ⟨rfl, e, ly⟩
    dsimp only at e ly
    refine .step (Usize.add_spec (x := a) (y := w) (by omega)) fun a' ha => ?_
    exact .ret ⟨_, rfl, ⟨rfl, by rw [e, g1, List.append_assoc], by dsimp only; rw [List.length_append]; omega⟩, ha, by dsimp only; omega⟩
  · rintro it it' ⟨c, v, a⟩ t nx h
    exact ⟨(c, v), by simp only [Builder.number_loop2.body, nx, bind_tc_ok, uncurry_apply_pair], h.1.1, h.1.2.1, h.1.2.2.trans (by simp [three])⟩
  rintro ⟨c3, all⟩ ⟨⟨high, _⟩, _⟩ ⟨rfl, g1, g2⟩
  dsimp only at g1 g2
  rw [run_bind, ← h2, ← g1]
  have la : all.val.length ≤ 42 := by rw [g1, List.length_append, h3]; simp; omega
  refine .bind' (map_loop Eq _ _ _ 0#usize all.len c3 ps (by simp) (by rw [e1]; simp; omega) ?_ ?_) ?_
  · intro i it it' c v _ hi nx l
    replace hi : i.val < all.val.length := hi
    simp only [Builder.number_loop3.body, nx, bind_tc_ok, uncurry_apply_pair, Build.idx all i hi, Build.unc, Std.lift, make_slice, run_map, sum,
      List.map_cons, List.map_nil, long_zero, show i.val - (0#usize).val = i.val from rfl, getElem!_pos all.val i.val hi,
      ← long_eq (x := core.num.U64.MAX) (n := 2 ^ 64 - 1) (by simp [U64.rMax])]
    refine .bind' (.refl _) ?_
    rintro ⟨x, c'⟩ _ rfl
    exact .step (push_ok v _ l) fun v' hv => .ret ⟨_, v', rfl, hv, rfl⟩
  · intro it it' c w nx
    simp only [Builder.number_loop3.body, nx, bind_tc_ok, uncurry_apply_pair]
  rintro ⟨c4, ps'⟩ ⟨l, _⟩ ⟨rfl, m, g3, g4, -⟩
  obtain rfl : m = l := by simpa using g4
  simp only [uncurry_apply_pair, no_form, bind_tc_ok, run_pure]
  exact .ret ⟨by rw [products, ← e1, ← vec_eq g3, e2], by rw [e2]; simp [e3]⟩

omit W in
theorem of_eq {α : Type} {x y : Result α} (h : x = y) : Sim x y Eq := h ▸ .refl _
omit W in
theorem halves_length {T n cell index fair c s} (e : halves gates T n cell index fair c = ok s) :
    s.1.1.length = 2 ^ cell.length ∧ s.1.2.length = 2 ^ cell.length - n - 1 := by
  simp only [halves, «alias», run_bind, run_map] at e
  obtain ⟨a, ea, e⟩ := bind_inv e
  obtain ⟨b, eb, e⟩ := bind_inv e
  obtain ⟨_, -, e⟩ := bind_inv e
  obtain ⟨d, ed, e⟩ := bind_inv e
  obtain ⟨_, -, ea⟩ := bind_inv ea
  obtain ⟨_, -, ea⟩ := bind_inv ea
  obtain rfl : ((d.1, b.1), d.2) = s := by simpa using e
  exact ⟨by simpa using mapM_length _ _ _ _ ed, (mapM_length _ _ _ _ eb).trans (by simpa using mapM_length _ _ _ _ ea)⟩
theorem verdicts_eq (hk : frazil.tables.constants .Three = ok k) (c : Builder) (cell : Slice Wire) (sets : Usize) (hs : sets.val ≤ 2 ^ 10)
    (hc : cell.val.length = 7) : Builder.verdicts c cell sets = verdicts k cell.val sets.val c := by
  have big := Build.umax
  obtain ⟨fit, top⟩ := (shaped hk).top
  replace fit : Frazil.Tables.Fit k.top 7 := by simpa [MoulinTables.Row.cells, show Nat.log 2 128 = 7 by decide +kernel] using fit
  refine Sim.to_eq ?_
  unfold Builder.verdicts verdicts
  rw [hk, bind_tc_ok, run_bind]
  refine .step (Usize.add_spec (x := 7#usize) (y := k.top.bits) (by simp; omega)) fun u hu => ?_
  replace hu : u.val = 7 + k.top.bits.val := hu
  rw [← hu]
  refine .bind' (bits_sim c u sets ((Nat.mul_le_mul (show u.val ≤ 2 ^ 7 by omega) hs).trans_lt (by norm_num))) ?_
  rintro ⟨x, c1⟩ ⟨_, _⟩ ⟨rfl, lx, rfl⟩
  dsimp only at lx
  refine .step (core.slice.Slice.split_at.spec x.deref 7#usize (by simp; omega)) fun ⟨s1, s2⟩ ⟨_, _, h1, h2⟩ => ?_
  rw [Rust.deref_val] at h1 h2
  have l1 : s1.val.length = 7 := by rw [h1, List.length_take]; simp; omega
  have := factors_sim builder c1 k.top profile.AHEAD cell s1 s2 (l1 ▸ fit) (by rw [h2, List.length_drop]; simp; omega) (hc.trans l1.symm) (by simp [l1])
  rw [calls_eq, Calls.AHEAD_val, h1, h2] at this
  rw [uncurry_apply_pair, run_bind]
  refine .bind' (this.also (fun a => (a.1.val.map (·.val)).map List.length = [128, 123]) (fun s => s.1.1.length = 128 ∧ s.1.2.length = 123)
    (fun a s h => by simp [h.1]) fun s e => by simpa [hc] using halves_length e) ?_
  rintro ⟨made, c2⟩ ⟨⟨hot, above⟩, _⟩ ⟨⟨e, rfl⟩, lh, la⟩
  obtain ⟨h, a, em⟩ := List.length_eq_two.1 made.property
  obtain ⟨rfl, rfl⟩ : h.val = hot ∧ a.val = above := by simpa [em] using e
  dsimp only at lh la
  have m0 : Array.index_usize made 0#usize = ok h := by simp [Array.index_usize, em]
  have m1 : Array.index_usize made 1#usize = ok a := by simp [Array.index_usize, em]
  simp only [uncurry_apply_pair, m0, m1, bind_tc_ok, Build.sidx cell 0#usize (by simp [hc]), Std.lift, make_slice, run_bind, run_map, sum, List.map_cons,
    List.map_nil, long_zero, long_one, getElem!_pos cell.val 0 (by omega)]
  refine .bind' (.refl _) ?_
  rintro ⟨zero, c3⟩ _ rfl
  refine .bind' (.refl _) ?_
  rintro ⟨one, c4⟩ _ rfl
  let wire : Value Wire → Wire | .Fixed b => if b then one else zero | .Bits w => w
  have ew (v) : batch.wire_of v (Array.make 2#usize [zero, one]) = ok (wire v) := by
    rcases v with (_ | _) | _ <;> simp [batch.wire_of, Std.lift, wire, Array.index_usize, Array.make]
  let step (i : ℕ) : Value Wire := if i ≤ 4 then .Fixed true else a.val.getD (127 - i) (.Fixed false)
  let I (n : ℕ) (s : alloc.vec.Vec (Wire × Usize) × alloc.vec.Vec (Wire × Usize)) : Prop :=
    s.1.val = (h.val.take n).map (fun v => (wire v, 1#usize)) ∧ s.2.val = (List.range n).map fun i => (wire (step i), 1#usize)
  unfold Builder.verdicts_loop
  refine .step (index_loop _ I (I 128) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_) ?_
  · rintro i it it' ⟨l, r⟩ hi nx ⟨g1, g2⟩
    replace hi : i.val < 128 := by simpa using hi
    have : l.val.length ≤ 128 ∧ r.val.length ≤ 128 := by rw [show l.val = _ from g1, show r.val = _ from g2]; simp; omega
    simp only [Builder.verdicts_loop.body, nx, bind_tc_ok, uncurry_apply_pair, ew, Build.idx h i (by omega)]
    refine spec_bind (Pₘ := fun v => v = step i.val) ?_ ?_
    · have cells := Calls.CELLS_val
      have ahead := Calls.AHEAD_val
      split
      · exact (spec_ok _).2 (if_pos (by scalar_tac)).symm
      · have far : ¬ i.val ≤ 4 := by scalar_tac
        step as ⟨j, hj⟩
        step as ⟨j', hj'⟩
        step as ⟨v, hv⟩
        simp only [step, if_neg far, hv]
        rw [List.getD_eq_getElem _ _ (by omega)]; congr 1; omega
    rintro _ rfl
    refine spec_bind (push_ok l _ (by omega)) fun l' hl => spec_bind (push_ok r _ (by omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.map_append, ← g1]; exact hl
    · rw [List.range_succ, List.map_append, ← g2]; exact hr
  · rintro it it' ⟨l, r⟩ nx g
    simp only [Builder.verdicts_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, Calls.CELLS_val ▸ g⟩
  rintro ⟨l, r⟩ ⟨g1, g2⟩
  rw [List.take_of_length_le lh.le] at g1
  dsimp only at g1 g2
  have one' {v : alloc.vec.Vec (Wire × Usize)} {ι : Type} {m : List ι} {φ : ι → Wire} (e : v.val = m.map fun i => (φ i, 1#usize)) (hm : m.length = 128) (c) :
      Builder.by_set c v.deref sets = bySet (m.map fun i => (φ i, 1)) sets.val c := by
    rw [by_set_eq c _ sets (by omega) (by simp [e, hm]) (by simp [e]), Rust.deref_val, e, List.map_map]; rfl
  simp only [uncurry_apply_pair, one' g1 lh, one' g2 (List.length_range ..), no_form, bind_tc_ok]
  refine .bind' (R := Eq) (of_eq (congrArg (bySet · _ _) (List.map_congr_left fun v _ => by cases v <;> rfl))) ?_
  rintro ⟨y, c5⟩ _ rfl
  refine .bind' (R := Eq) (of_eq (congrArg (bySet · _ _) (List.map_congr_left fun i _ => ?_))) ?_
  · show _ = match step i with | .Fixed b => (if b then one else zero, 1) | .Bits w => (w, 1)
    cases step i <;> rfl
  rintro ⟨z, c6⟩ _ rfl
  exact .ret (by rw [star, ← word_eq Calls.CELLS_val, Build.word_one])

omit W in
theorem parts : Parts := fun W _ hk c sets hs => have := Fact.mk W
  ⟨fun fold short => nonce_eq hk c sets fold short hs, ((number_sim hk c sets hs).mono fun _ _ h => h.1).eq, fun cell => verdicts_eq hk c cell sets hs,
    fun p picks key => turns_eq c p picks key⟩

end Refine.FrazilLarge.Script
