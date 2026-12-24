import Refine.NunatakCores.Proof.Circuit.Runs.Columns
import Refine.NunatakCores.Proof.Circuit.Runs.Add
import Refine.NunatakCores.Proof.Circuit.Total
/-! # lines runs its script -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sim
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open ControlFlow
variable {C B P : Type} (G : circuit.Gates C B P) {c c' : C}

theorem add_ne {columns : List (List B)} {out} (e : Gate.add G columns c = ok (out, c')) : columns.head! ≠ [] := by
  intro h
  unfold Gate.add at e
  rw [h] at e
  match columns.tail, e with
  | [], e => simp [Gate.addFrom] at e
  | [_], e =>
    obtain ⟨_, _, u, -⟩ := run_bind_ok e
    obtain ⟨_, u, -⟩ := item_bind u
    simp at u
  | _ :: _ :: _, e =>
    obtain ⟨_, _, u, e'⟩ := run_bind_ok e
    obtain ⟨rfl, rfl⟩ := pure_ok u
    obtain ⟨_, v, -⟩ := item_bind e'
    simp at v
theorem le_weight {α : Type} {l : List (List α)} {x} (h : x ∈ l) : x.length ≤ weight l :=
  List.single_le_sum (by simp) _ (List.mem_map_of_mem h)
theorem terms_at {v : alloc.vec.Vec (alloc.vec.Vec (Usize × I32))} {a : List (List ℤ)} (h : v.val.map terms = a.map (·.map term)) {k : ℕ}
    {x : List ℤ} (e : a[k]? = some x) : ∃ t : alloc.vec.Vec (Usize × I32), v.val[k]? = some t ∧ (alloc.vec.Vec.deref t).val.map (fun t => (t.1.val, t.2.val)) = x.map term := by
  have := congrArg (·[k]?) h
  simp only [List.getElem?_map, e, Option.map_some, Option.map_eq_some_iff] at this
  obtain ⟨t, u, v⟩ := this
  exact ⟨t, u, by simpa [terms, alloc.vec.Vec.deref] using v⟩
theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
/-- The count of wires in the columns of one addition. -/
theorem columns_weight {ws : List (List B)} {x : List ℤ} {all d} (e : Gate.columns G ws x c = ok (all, c')) (h : ∀ w ∈ ws[0]?, w.length ≤ d) :
    all.length ≤ d ∧ weight all ≤ d * x.length := by
  obtain ⟨⟨w, a, b⟩, u⟩ := columns_shape G e
  have := h w a
  rw [weight_const u]
  exact ⟨by omega, Nat.mul_le_mul_right _ (by omega)⟩

theorem lines_runs' (W : Words64) {chain a} (words : alloc.vec.Vec (alloc.vec.Vec B)) (more : Slice (alloc.vec.Vec (alloc.vec.Vec B))) {out}
    (ha : IsChain chain a) (h1 : weight a.inner + weight a.lines + words.val.length < 2 ^ 16)
    (h2 : ∀ w ∈ words.val[0]?, w.val.length < 2 ^ 8 ∧ ∀ m ∈ more.val, m.val.length ≤ w.val.length ∧ weight (lists m.val) < 2 ^ 16)
    (e : Gate.lines G a (lists words.val) (more.val.map (lists ·.val)) c = ok (out, c')) :
    circuit.lines G c chain words more ⦃ r d => lists r.val = out ∧ d = c' ⦄ := by
  unfold Gate.lines at e
  obtain ⟨ws, c1, e1, e'⟩ := run_bind_ok e
  have big := max_eq W
  have first : ∀ {t : List (List B)}, (∀ w ∈ t[0]?, (lists words.val)[0]? = some w) → ∀ w ∈ t[0]?, w.length ≤ 2 ^ 8 := fun h w hw => by
    obtain ⟨v, u, rfl⟩ := lists_at (h w hw); exact (h2 v u).1.le
  unfold circuit.lines
  refine spec_bind (Pₘ := fun r => r.1 = c1 ∧ lists r.2.val = ws ∧ ∀ w ∈ ws[0]?, (lists words.val)[0]? = some w) ?_ ?_
  · unfold circuit.lines_loop0
    refine loop_foldlM _ _ _ (fun k s t c => s.1 = c ∧ lists s.2.val = t ∧ t.length ≤ words.val.length + weight (a.inner.take k) ∧
      ∀ w ∈ t[0]?, (lists words.val)[0]? = some w) _ 0#usize _ _ (by simpa using congrArg List.length ha.2.1) e1
      ⟨rfl, rfl, by simp [lists], fun _ h => h⟩ ?_ ?_
    · rintro i k it it' ⟨_, v⟩ _ c x t₁ c₁ e1 e2 en ⟨rfl, rfl, hk, h0⟩ u
      dsimp only at hk h0 u
      obtain ⟨all, d, u1, u3⟩ := run_bind_ok u
      obtain ⟨word, d', u2, u4⟩ := run_bind_ok u3
      obtain ⟨rfl, rfl⟩ := pure_ok u4
      obtain ⟨t, et, ht⟩ := terms_at ha.2.1 e2
      obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 e2
      have lx := le_weight (List.getElem_mem hk')
      obtain ⟨w1, w2⟩ := columns_weight G u1 (first h0)
      obtain ⟨⟨w, s1, -⟩, s2⟩ := columns_shape G u1
      have pos : 0 < a.inner[k].length := by
        have := add_ne G u2
        cases all with
        | nil => exact absurd rfl this
        | cons y _ => rw [← s2 y (by simp)]; exact List.length_pos_iff.2 this
      have wk : weight (a.inner.take k) ≤ weight a.inner := by
        conv_rhs => rw [← List.take_append_drop k a.inner, weight_append]
        omega
      simp only [circuit.lines_loop0.body, en, bind_tc_ok, uncurry_apply_pair, vec_at (show i.val = k by simpa using e1) et]
      refine spec_bind (columns_runs G _ _ ht (by rw [deref_val]; exact u1)) ?_
      rintro ⟨cols, _⟩ ⟨rfl, rfl⟩
      simp only [uncurry_apply_pair]
      refine spec_bind (add_runs W G cols (by nlinarith) u2) ?_
      rintro ⟨r, _⟩ ⟨rfl, rfl⟩
      simp only [uncurry_apply_pair]
      have lv : (lists v.val).length = v.val.length := by simp [lists]
      step as ⟨v1, hv⟩
      refine ⟨_, rfl, rfl, by simp [lists, hv], ?_, fun y hy => h0 y ?_⟩
      · rw [List.take_succ_eq_append_getElem hk', weight_append]; simp [weight] at hk ⊢; omega
      · rwa [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 s1).1] at hy
    · rintro it it' ⟨_, v⟩ en ⟨rfl, rfl, -, h⟩
      simp only [circuit.lines_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
      exact .ret ⟨_, rfl, rfl, rfl, h⟩
  rintro ⟨_, v⟩ ⟨rfl, rfl, h0⟩
  simp only [uncurry_apply_pair]
  dsimp only at e' h0
  unfold circuit.lines_loop1
  have ll : chain.lines.val.length = a.lines.length := by simpa using congrArg List.length ha.2.2
  refine loop_mapM _ _ _ (fun k s t c => s.1 = c ∧ lists s.2.val = t ∧ t.length = k) _ 0#usize _ _ (by simpa using ll) e' ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro i k it it' ⟨_, o⟩ _ c ⟨x, k'⟩ y c₁ e1 e2 en ⟨rfl, rfl, hk⟩ u
    dsimp only at hk u
    rw [List.getElem?_zipIdx] at e2
    obtain ⟨x', e4, e3⟩ := Option.map_eq_some_iff.1 e2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e3
    have ei : i.val = k := by simpa using e1
    obtain ⟨all, d, u1, u2⟩ := run_bind_ok u
    obtain ⟨fur, em0, u3⟩ := item_bind u2
    simp only [Nat.zero_add, List.getElem?_map, Option.map_eq_some_iff] at em0
    obtain ⟨m, em, rfl⟩ := em0
    obtain ⟨t, et, ht⟩ := terms_at ha.2.2 e4
    obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 e4
    have lx := le_weight (List.getElem_mem hk')
    obtain ⟨w1, w2⟩ := columns_weight G u1 (first h0)
    obtain ⟨⟨w0, s1, s3⟩, s2⟩ := columns_shape G u1
    obtain ⟨w, s4, rfl⟩ := lists_at (h0 w0 s1)
    obtain ⟨m1, m2⟩ := (h2 w s4).2 m (List.mem_of_getElem? em)
    have lm : (lists m.val).length = m.val.length := by simp [lists]
    have lo : o.val.length < Usize.max := by have := chain.lines.property; simp [lists] at hk; omega
    simp only [circuit.lines_loop1.body, en, bind_tc_ok, uncurry_apply_pair, vec_at ei et, slice_at ei em]
    refine spec_bind (columns_runs G _ _ ht (by rw [deref_val]; exact u1)) ?_
    rintro ⟨cols, _⟩ ⟨rfl, rfl⟩
    simp only [uncurry_apply_pair]
    have lc : (lists cols.val).length = cols.val.length := by simp [lists]
    step as ⟨low, hlow⟩
    have el : low.val = (lists cols.val).length - (lists m.val).length := by simp at hlow; omega
    refine spec_bind (further_runs more i low _ cols (ei ▸ em) (by simp) (by simp; omega) (fun x hx => by rw [s2 x hx]; omega)
      fun y hy => (le_weight (l := lists m.val) (List.mem_map_of_mem hy)).trans_lt m2) fun all hall => ?_
    rw [← el, ← hall] at u3
    refine spec_bind (add_runs W G all ?_ u3) ?_
    · rw [hall, weight_append, weight_zip _ _ (by simp; omega), ← Nat.add_assoc, ← weight_append, List.take_append_drop]; nlinarith
    rintro ⟨r, _⟩ ⟨rfl, rfl⟩
    simp only [uncurry_apply_pair]
    step as ⟨v1, hv⟩
    exact ⟨_, rfl, rfl, by simp [lists, hv], by simp [hk]⟩
  · rintro it it' ⟨_, v⟩ en ⟨rfl, rfl, -⟩
    simp [circuit.lines_loop1.body, en]

end Refine.NunatakCores.Proof.Sim
