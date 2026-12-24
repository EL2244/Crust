import Refine.NunatakCores.Proof.Layout.Runs.Base
/-! # dealer and by_place -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build

section
variable {C α β : Type} {y : β × C} {z : β × circuit.Builder} {c : circuit.Builder}
theorem item_bind {l : List α} {i : ℕ} {f : α → Script C β} {c : C} (h : (item l i >>= f) c = ok y) : ∃ hi : i < l.length, f l[i] c = ok y := by
  obtain ⟨_, _, h, e⟩ := run_bind_ok h; obtain ⟨hi, rfl, rfl⟩ := item_get h; exact ⟨hi, e⟩
theorem pure_bind' {a : α} {f : α → Script C β} {c : C} (h : (pure a >>= f) c = ok y) : f a c = ok y := by rwa [pure_bind] at h
theorem pure_pair {a a' : α} {b b' : β} {c d : C} (h : (pure (a, b) : Script C (α × β)) c = ok ((a', b'), d)) : a = a' ∧ b = b' ∧ c = d := by
  simpa [run_pure, and_assoc] using h
theorem look_bind {g} {f : ℕ → Build β} (h : (look g >>= f) c = ok z) : ∃ x, g c.program = ok x ∧ f x.val c = ok z := by
  obtain ⟨_, _, h, e⟩ := run_bind_ok h; obtain ⟨x, hi, rfl, rfl⟩ := look_ok h; exact ⟨x, hi, e⟩
theorem call_bind {g} {f : α → Build β} (h : (call g >>= f) c = ok z) : ∃ a x, g c.program = ok (a, x) ∧ f a { c with program := x } = ok z := by
  obtain ⟨a, _, h, e⟩ := run_bind_ok h; obtain ⟨x, hi, rfl⟩ := call_ok h; exact ⟨a, x, hi, e⟩
theorem act_bind {g} {f : Unit → Build β} (h : (act g >>= f) c = ok z) : ∃ x, g c.program = ok x ∧ f () { c with program := x } = ok z := by
  obtain ⟨a, _, h, e⟩ := run_bind_ok h; obtain ⟨x, hi, rfl⟩ := act_ok h; exact ⟨x, hi, e⟩
end

theorem unc {α β γ : Type} (f : α → β → γ) (a : α) (b : β) : uncurry f (a, b) = f a b := rfl
theorem wire_clone (x : Wire) : seed_engine.program.Wire.Insts.CoreCloneClone.clone x = ok x := rfl
theorem wires_to_vec (s : Slice Wire) : alloc.slice.Slice.to_vec seed_engine.program.Wire.Insts.CoreCloneClone s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec seed_engine.program.Wire.Insts.CoreCloneClone s fun _ _ => rfl)
  simp [e]
theorem wires_extend (v : alloc.vec.Vec Wire) (s : Slice Wire) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice seed_engine.program.Wire.Insts.CoreCloneClone v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  extend_spec' _ wire_clone v s h
theorem index_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) {k : ℕ} (e : i.val = k) (h : k < v.val.length) :
    v.index_usize i = ok v.val[k] := by
  subst e
  obtain ⟨x, h1, h2⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  simpa [h2] using h1
theorem slice_index_eq {α : Type} (v : Slice α) (i : Usize) {k : ℕ} (e : i.val = k) (h : k < v.val.length) :
    v.index_usize i = ok v.val[k] := by
  subst e
  obtain ⟨x, h1, h2⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  simpa [h2] using h1

theorem inputs_runs {c c' : circuit.Builder} {owner lanes n : Usize} {out} (hn : n.val < 2 ^ 16)
    (e : times n.val (input owner.val lanes.val) c = ok (out, c')) :
    layout.dealer_loop0 ⟨0#usize, n⟩ c.program owner lanes (alloc.vec.Vec.new Wire) ⦃ p v => v.val = out ∧ c' = { c with program := p } ⦄ := by
  unfold layout.dealer_loop0
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ p v, s = (p, v) ∧ v.val = pre ∧ d = { c with program := p }) (by simp)
    ⟨_, _, rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk _ y d - n ⟨p, v, rfl, rfl, rfl⟩ e
    obtain ⟨x, e1, rfl⟩ := call_ok e
    simp only [word_of_val] at e1
    simp only [layout.dealer_loop0.body, n, bind_tc_ok, unc]
    simp only [bind_tc_ok, unc, e1]
    simp at hk
    step*
  · rintro it it' _ n ⟨p, v, rfl, rfl, rfl⟩
    simp [layout.dealer_loop0.body, n]

theorem claims_runs {c c' : circuit.Builder} {top : Usize} {inputs : alloc.vec.Vec Wire} {out}
    (e : (List.range' 1 (top.val - 1)).foldlM (m := Build) (init := none) (fun (before : Option Wire) e => do
      let o ← xor (← item inputs.val (22 + e)) (← xor (← item inputs.val (10 + e)) (← item inputs.val e))
      let left ← Gate.not gates (← item inputs.val (9 + e))
      let right ← item inputs.val (e - 1)
      let form ← match before with
        | none => pure (product left right (some o))
        | some x => do pure (product (← xor left x) (← xor right x) (some (← xor o x)))
      act (Program.claim · form)
      pure (some o)) c = ok (out, c')) :
    layout.dealer_loop1 ⟨1#usize, top⟩ c inputs none ⦃ d => d = c' ⦄ := by
  unfold layout.dealer_loop1
  refine sim_foldlM stepsSize _ _ _ _ _ e (fun _ t d s => s = (d, t)) (by simp) rfl ?_ ?_
  · rintro i it it' _ k hk t c t' d hi n rfl e
    simp only [List.length_range'] at hk
    simp only [List.getElem_range', Nat.one_mul] at e
    have hi : 1 + k = i.val := by simpa using hi.symm
    rw [hi] at e
    obtain ⟨h1, e⟩ := item_bind e
    obtain ⟨h2, e⟩ := item_bind e
    obtain ⟨h3, e⟩ := item_bind e
    obtain ⟨both, c1, x1, e⟩ := run_bind_ok e
    obtain ⟨o, c2, x2, e⟩ := run_bind_ok e
    obtain ⟨h4, e⟩ := item_bind e
    obtain ⟨left, c3, x3, e⟩ := run_bind_ok e
    obtain ⟨h5, e⟩ := item_bind e
    simp only [Build.xor, Gate.xor, Gate.not] at x1 x2 x3
    simp only [layout.dealer_loop1.body, n, bind_tc_ok, unc]
    step as ⟨a, ha⟩; rw [index_eq _ _ ha h2, bind_tc_ok, index_eq _ _ rfl h3, bind_tc_ok, x1, bind_tc_ok]
    step as ⟨a, ha⟩; rw [index_eq _ _ ha h1, bind_tc_ok, x2, bind_tc_ok]
    step as ⟨a, ha⟩; rw [index_eq _ _ ha h4, bind_tc_ok, x3, bind_tc_ok]
    step as ⟨a, ha⟩; rw [index_eq _ _ ha h5, bind_tc_ok]
    cases t with
    | none =>
      have e := pure_bind' e
      obtain ⟨x, y, e⟩ := act_bind e
      obtain ⟨rfl, rfl⟩ := pure_ok e
      simp [product_eq, y]
    | some z =>
      obtain ⟨_, _, y1, e⟩ := run_bind_ok e
      obtain ⟨_, _, y2, e⟩ := run_bind_ok e
      obtain ⟨_, _, y3, e⟩ := run_bind_ok e
      have e := pure_bind' e
      obtain ⟨x, y, e⟩ := act_bind e
      obtain ⟨rfl, rfl⟩ := pure_ok e
      simp only [Build.xor, Gate.xor] at y1 y2 y3
      simp [product_eq, y, y1, y2, y3]
  · rintro it it' _ n rfl
    simp [layout.dealer_loop1.body, n]

theorem weights_spec (inputs : alloc.vec.Vec Wire) (h : 23 ≤ inputs.val.length) :
    layout.dealer_loop2 ⟨0#usize, 23#usize⟩ inputs (alloc.vec.Vec.new _) ⦃ v =>
      v.val = (inputs.val.zip (List.ofFn SeedEngine.gammaWeight)).map fun x => (x.1, word32 x.2) ⦄ := by
  unfold layout.dealer_loop2
  refine index_loop _ (fun k v => v.val = ((inputs.val.zip (List.ofFn SeedEngine.gammaWeight)).map fun x => (x.1, word32 x.2)).take k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi n e
    have hi : i.val < 23 := hi
    have : v.val.length ≤ i.val := by rw [e]; exact List.length_take_le ..
    simp only [layout.dealer_loop2.body, n, bind_tc_ok, unc]
    step as ⟨x, hx⟩
    step as ⟨w, hw⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv, e, List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, ← hw, set_of_val, hx, Option.toList_some]
  · intro it it' v n e
    simp only [layout.dealer_loop2.body, n, bind_tc_ok, unc, spec_ok]
    exact ⟨_, rfl, e.trans (List.take_of_length_le (by simp))⟩

theorem dealer_runs {c c' : circuit.Builder} {owner digits top : Usize} {xi : Wire} {a b} (hd : digits.val ≤ 23) (ht : 1 ≤ top.val ∧ top.val ≤ 4)
    (e : dealt owner.val xi digits.val top.val c = ok ((a, b), c')) :
    layout.dealer c owner xi digits top ⦃ r d => r.1.val = a ∧ r.2.val = b ∧ d = c' ⦄ := by
  unfold dealt at e
  obtain ⟨lanes, x0, e⟩ := look_bind e
  obtain ⟨inputs, c1, x1, e⟩ := run_bind_ok e
  obtain ⟨h1, e⟩ := item_bind e
  obtain ⟨h2, e⟩ := item_bind e
  obtain ⟨a0, c2, x2, e⟩ := run_bind_ok e
  obtain ⟨_, c3, x3, e⟩ := run_bind_ok e
  obtain ⟨tie, p1, x4, e⟩ := call_bind e
  obtain ⟨p2, x5, e⟩ := act_bind e
  obtain ⟨rfl, rfl, rfl⟩ := pure_pair e
  have hl := times_length x1
  simp only [Build.xor, Gate.xor] at x2
  unfold layout.dealer
  rw [x0, bind_tc_ok]
  step as ⟨i, hi⟩
  rw [← hi] at x1
  step with inputs_runs (by omega) x1 as ⟨p, v, hv, hc⟩
  subst hv hc
  step as ⟨i1, hi1⟩
  step as ⟨s, hs, hs'⟩
  step with wires_to_vec as ⟨w, hw⟩
  rw [index_eq v 10#usize (k := 10) rfl h1, bind_tc_ok, index_eq v 0#usize (k := 0) rfl h2, bind_tc_ok, x2, bind_tc_ok]
  have : w.val.length ≤ 23 := by rw [hw]; exact hs'.trans_le (by omega)
  step as ⟨w1, hw1⟩
  step as ⟨s1, hs1⟩
  step with wires_extend w1 s1 (by rw [hw1, hs1]; simp; scalar_tac) as ⟨w2, hw2⟩
  step with claims_runs x3 as ⟨_, hc⟩
  subst hc
  step with weights_spec as ⟨ws, hws⟩
  simp only [word_of_val, slice_eq' hws] at x5
  simp [x4, x5, hw2, hw1, hw, hs, hs1, hi1, List.slice, List.drop_take]

theorem parts_loop (W : Words64) {l : Slice Wire} {runs : alloc.vec.Vec (Usize × Usize)} (x : Usize) (parts : alloc.vec.Vec (Wire × Usize × Usize))
    (hx : x.val < 2 ^ 16) (hl : l.val.length = runs.val.length) (h4 : 1 ≤ runs.val.length ∧ runs.val.length ≤ 5)
    (hg : (pairs runs)[0]!.2 < 2 ^ 16) (hp : parts.val.length < 2 ^ 20) :
    layout.by_place_loop0_loop0 ⟨0#usize, l.len⟩ l runs parts x ⦃ v => v.val = parts.val ++
      (List.zipWith (fun w a => (w, x.val * (pairs runs)[0]!.2, a.2)) l.val (pairs runs)).map fun x => (x.1, word x.2.1, word x.2.2) ⦄ := by
  unfold layout.by_place_loop0_loop0
  obtain ⟨a0, g0, h0⟩ : ∃ a0 g0, runs.val[0]'(by omega) = (a0, g0) := ⟨_, _, rfl⟩
  have g : (pairs runs)[0]!.2 = g0.val := by simp [pairs, List.getElem?_eq_getElem (show 0 < runs.val.length by omega), h0]
  refine index_loop _ (fun k v => v.val = parts.val ++ ((List.zipWith (fun w a => (w, x.val * (pairs runs)[0]!.2, a.2)) l.val (pairs runs)).map
    fun x => (x.1, word x.2.1, word x.2.2)).take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi n e
    have hi : i.val < l.val.length := hi
    have : v.val.length ≤ parts.val.length + i.val := by rw [e, List.length_append]; exact Nat.add_le_add_left (List.length_take_le ..) _
    obtain ⟨a1, g1, h1⟩ : ∃ a0 g0, runs.val[i.val]'(by omega) = (a0, g0) := ⟨_, _, rfl⟩
    have b : x.val * g0.val ≤ Usize.max := by
      have := Nat.mul_lt_mul'' hx (g ▸ hg); scalar_tac
    simp only [layout.by_place_loop0_loop0.body, n, bind_tc_ok, unc]
    simp only [bind_tc_ok, unc, alloc.vec.Vec.index_slice_index, slice_index_eq l i (k := i.val) rfl hi,
      index_eq runs 0#usize (k := 0) rfl (by omega), index_eq runs i (k := i.val) rfl (by omega), h0, h1]
    step as ⟨w, hw⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv, e, List.take_add_one, List.getElem?_eq_getElem (by simp [pairs]; omega)]
    simp only [List.getElem_map, List.getElem_zipWith, g, ← hw, word_of_val]
    simp [pairs, h1]
  · intro it it' v n e
    simp only [layout.by_place_loop0_loop0.body, n, bind_tc_ok, unc, spec_ok]
    exact ⟨_, rfl, by rw [e, List.take_of_length_le (by simp)]⟩
theorem by_place_runs (W : Words64) {c c' : circuit.Builder} {l : Slice Wire} {count : Usize} {runs : alloc.vec.Vec (Usize × Usize)} {w}
    (hc : count.val < 2 ^ 16) (hl : l.val.length = runs.val.length) (h4 : 1 ≤ runs.val.length ∧ runs.val.length ≤ 5)
    (hg : (pairs runs)[0]!.2 < 2 ^ 16) (e : byPlace count.val (pairs runs) l.val c = ok (w, c')) :
    layout.by_place c l count runs ⦃ r d => r = w ∧ d = c' ⦄ := by
  unfold byPlace concat at e
  obtain ⟨x, e1, rfl⟩ := call_ok e
  have : layout.by_place_loop0 ⟨0#usize, count⟩ l runs (alloc.vec.Vec.new _) ⦃ v => v.val = ((List.range count.val).flatMap fun x =>
      List.zipWith (fun w a => (w, x * (pairs runs)[0]!.2, a.2)) l.val (pairs runs)).map fun x => (x.1, word x.2.1, word x.2.2) ⦄ := by
    unfold layout.by_place_loop0
    refine index_loop _ (fun k v => v.val.length ≤ 5 * k ∧ v.val = ((List.range k).flatMap fun x =>
      List.zipWith (fun w a => (w, x * (pairs runs)[0]!.2, a.2)) l.val (pairs runs)).map fun x => (x.1, word x.2.1, word x.2.2))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' v hi n ⟨b, e⟩
      simp only [layout.by_place_loop0.body, n, bind_tc_ok, unc]
      step with parts_loop W i v (by omega) hl h4 hg (by omega) as ⟨v', hv⟩
      refine ⟨_, rfl, by rw [hv]; simp [pairs]; omega, ?_⟩
      rw [hv, e, List.range_succ, List.flatMap_append, List.map_append]; simp
    · rintro it it' v n ⟨-, e⟩
      simp only [layout.by_place_loop0.body, n, bind_tc_ok, unc, spec_ok]
      exact ⟨_, rfl, e⟩
  unfold layout.by_place
  step with this as ⟨v, hv⟩
  rw [slice_eq' hv] at e1
  simp [e1]

end Refine.NunatakCores.Proof.Lay
