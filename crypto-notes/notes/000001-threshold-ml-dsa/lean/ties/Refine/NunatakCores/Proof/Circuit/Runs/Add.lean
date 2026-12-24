import Refine.NunatakCores.Proof.Circuit.Runs.Shrink
/-! # add runs its script -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sim
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open Refine.SeedEngine.Batch.Build (vec)
variable (W : Words64) {C B P : Type} (G : circuit.Gates C B P) {c c' : C}

theorem total_one (x : B) : Gate.total G [x] c = ok ((x, []), c) := by
  simp [Gate.total, run_bind, item, run_pure]
theorem last_two {a b : List B} {out} (e : Gate.addFrom G a [b] c = ok (out, c')) : ∃ digit ps d last d' t qs,
    Gate.total G a c = ok ((digit, ps), d) ∧ Gate.total G last d' = ok ((t, qs), c') ∧ out = [digit, t] ∧
    (ps = [] ∧ last = b ∧ d' = d ∨ ps ≠ [] ∧ ∃ k, G.keep d (vec ps) none = ok (k, d') ∧ last = b ++ [k]) := by
  rw [Gate.addFrom] at e
  obtain ⟨⟨digit, ps⟩, d, e1, e2⟩ := run_bind_ok e
  dsimp only at e2
  by_cases z : ps.isEmpty
  · simp only [z, if_true] at e2
    obtain ⟨l, d1, e3, e4⟩ := run_bind_ok e2
    obtain ⟨rfl, rfl⟩ := pure_ok e3
    obtain ⟨⟨t, qs⟩, d2, e5, e6⟩ := run_bind_ok e4
    obtain ⟨rfl, rfl⟩ := pure_ok e6
    exact ⟨_, _, _, _, _, _, _, e1, e5, rfl, .inl ⟨by simpa using z, rfl, rfl⟩⟩
  · simp only [z, Bool.false_eq_true, if_false, pure_bind] at e2
    obtain ⟨k, d1, e3, e4⟩ := run_bind_ok e2
    obtain ⟨⟨t, qs⟩, d2, e5, e6⟩ := run_bind_ok e4
    obtain ⟨rfl, rfl⟩ := pure_ok e6
    exact ⟨_, _, _, _, _, _, _, e1, e5, rfl, .inr ⟨by simpa using z, k, e3, rfl⟩⟩

/-- The first loop leaves one wire in each column but the last two. -/
theorem lower_runs (columns : alloc.vec.Vec (alloc.vec.Vec B)) (i : Usize) {a rest out} (hc : columns.val = a :: rest)
    (hi : i.val + 1 = rest.length) (h : a.val.length + weight (lists rest) < 2 ^ 32) (e : Gate.addFrom G a.val (lists rest) c = ok (out, c')) :
    circuit.add_loop0 G ⟨0#usize, i⟩ c columns ⦃ d s => ∃ (pre : List (alloc.vec.Vec B)) (u v : alloc.vec.Vec B) (ds out' : List B),
      s.val = pre ++ [u, v] ∧ pre.length = i.val ∧ lists pre = ds.map ([·]) ∧ out = ds ++ out' ∧
      Gate.addFrom G u.val [v.val] d = ok (out', c') ∧ i.val + u.val.length + v.val.length < 2 ^ 32 ⦄ := by
  unfold circuit.add_loop0
  refine index_loop _ (fun k x => ∃ (pre : List (alloc.vec.Vec B)) (u : alloc.vec.Vec B) (more : List (alloc.vec.Vec B)) (ds out' : List B),
    x.2.val = pre ++ u :: more ∧ pre.length = k ∧ lists pre = ds.map ([·]) ∧ out = ds ++ out' ∧
      Gate.addFrom G u.val (lists more) x.1 = ok (out', c') ∧ k + u.val.length + weight (lists more) < 2 ^ 32 ∧ k + more.length = i.val + 1)
    _ _ _ _ (by simp) ⟨[], a, rest, [], out, hc, rfl, rfl, rfl, e, by simpa using h, by simpa using hi.symm⟩ ?_ ?_
  · rintro k it it' ⟨d, s⟩ hk en ⟨pre, u, more, ds, out', h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨v, m, more, rfl⟩ : ∃ v m t, more = v :: m :: t := by
      match more, h7 with
      | [], h7 | [_], h7 => simp at h7; omega
      | v :: m :: t, _ => exact ⟨v, m, t, rfl⟩
    simp only [lists, List.map_cons, weight, List.sum_cons] at h5 h6
    rw [Gate.addFrom] at h5
    obtain ⟨⟨x, y⟩, d1, e1, e2⟩ := run_bind_ok h5
    obtain ⟨z, e3, e4⟩ := item_bind e2
    obtain ⟨o, d2, e5, e6⟩ := run_bind_ok e4
    obtain ⟨e7, e8⟩ := pure_ok e6
    obtain ⟨⟨_, s'⟩, e9, rfl, u', v', k1, k2, k3, k4, k5⟩ := spec_imp_exists (shrink_runs G h2.symm h1 (by omega) e1)
    obtain rfl : x = [z] := by
      match x, k4, e3 with
      | [_], _, e3 => simpa using e3
    simp only [circuit.add_loop0.body, en, bind_tc_ok, uncurry_apply_pair, e9]
    refine .ret ⟨_, rfl, pre ++ [u'], v', m :: more, ds ++ [z], o, by simpa using k1, by simp [h2], ?_, by simp [h4, e7], ?_, ?_, ?_⟩
    · simp only [lists] at h3; simp [lists, h3, k2]
    · rw [k3, e8]; exact e5
    · simp only [lists, List.map_cons, weight, List.sum_cons, k3]; simp at k5; omega
    · simp at h7 ⊢; omega
  · rintro it it' ⟨d, s⟩ en ⟨pre, u, more, ds, out', h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨v, rfl⟩ : ∃ v, more = [v] := List.length_eq_one_iff.1 (by omega)
    simp only [circuit.add_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact .ret ⟨_, rfl, pre, u, v, ds, out', h1, h2, h3, h4, h5, by simpa [lists, weight] using h6⟩

include W
/-- The second loop gives the digits. -/
theorem upper_runs {s : alloc.vec.Vec (alloc.vec.Vec B)} {n : Usize} {pre : List (alloc.vec.Vec B)} {u v : alloc.vec.Vec B} {ds out : List B}
    (hs : s.val = pre ++ [u, v]) (hn : n.val = pre.length + 2) (hd : lists pre = ds.map ([·])) (h : pre.length + u.val.length + v.val.length < 2 ^ 32)
    (e : Gate.addFrom G u.val [v.val] c = ok (out, c')) (o : alloc.vec.Vec B) (ho : o.val = []) :
    circuit.add_loop1 G ⟨0#usize, n⟩ c s n o ⦃ r d => r.val = ds ++ out ∧ d = c' ⦄ := by
  obtain ⟨digit, ps, d, last, d', t, qs, e1, e2, rfl, e3⟩ := last_two G e
  have big := max_eq W
  have hl : ds.length = pre.length := by simpa [lists] using (congrArg List.length hd).symm
  unfold circuit.add_loop1
  refine index_loop _ (fun k x => (k ≤ pre.length ∧ x.1 = c ∧ x.2.1 = s ∧ x.2.2.val = ds.take k) ∨
    (k = pre.length + 1 ∧ x.1 = d' ∧ (∃ l : alloc.vec.Vec B, x.2.1.val = pre ++ [u, l] ∧ l.val = last) ∧ x.2.2.val = ds ++ [digit]) ∨
    (k = pre.length + 2 ∧ x.1 = c' ∧ x.2.2.val = ds ++ [digit, t])) _ _ _ _ (by simp) (.inl ⟨by simp, rfl, rfl, by simpa using ho⟩) ?_ ?_
  · rintro i it it' ⟨f, s', o⟩ hi en hI
    obtain ⟨i2, a2, b2⟩ := spec_imp_exists (show i + 2#usize ⦃ r => r.val = i.val + 2 ⦄ by step*)
    rcases hI with ⟨h1, rfl, rfl, h4⟩ | ⟨h1, rfl, ⟨l, h2, rfl⟩, h4⟩ | ⟨h1, -⟩
    · dsimp only at h4
      rcases Nat.lt_or_eq_of_le h1 with h1 | h1
      · have g : s'.val[i.val]? = some pre[i.val] := by simp [hs, List.getElem?_append_left h1]
        have one : pre[i.val].val = [ds[i.val]] := by
          have := congrArg (·[i.val]?) hd
          simpa [lists, h1, hl ▸ h1] using this
        obtain ⟨x, w, k1, k2, -, k3⟩ := total_runs G s' i g (one ▸ total_one G (c := f) ds[i.val])
        obtain ⟨o', p1, p2⟩ := push_is o ds[i.val] (by simp [h4]; omega)
        simp only [circuit.add_loop1.body, en, bind_tc_ok, uncurry_apply_pair, vec_at rfl g, vec_at (i := 0#usize) rfl k1, k3, a2]
        rw [if_neg (by scalar_tac)]
        simp only [bind_tc_ok, uncurry_apply_pair, p1]
        exact .ret ⟨_, rfl, .inl ⟨h1, rfl, rfl, by rw [p2, h4, List.take_add_one, List.getElem?_eq_getElem (hl ▸ h1)]; rfl⟩⟩
      · have g := get_mid hs h1
        obtain ⟨x, w, k1, rfl, k2, k3⟩ := total_runs G s' i g e1
        obtain ⟨o', p1, p2⟩ := push_is o digit (by simp [h4]; omega)
        have p3 : o'.val = ds ++ [digit] := by rw [p2, h4, List.take_of_length_le (by omega)]
        simp only [circuit.add_loop1.body, en, bind_tc_ok, uncurry_apply_pair, vec_at rfl g, vec_at (i := 0#usize) rfl k1, k3, a2, empty_is]
        rw [if_pos (by scalar_tac)]
        rcases e3 with ⟨z, rfl, rfl⟩ | ⟨z, k, e3, rfl⟩
        · simp only [z, List.isEmpty_nil, if_true, bind_tc_ok, uncurry_apply_pair, p1]
          exact .ret ⟨_, rfl, .inr (.inl ⟨by omega, rfl, ⟨v, hs, rfl⟩, p3⟩)⟩
        · rw [vec_of_val] at e3
          obtain ⟨i3, a3, b3⟩ := spec_imp_exists (show n - 1#usize ⦃ r => r.val = (pre ++ [u]).length ⦄ by step*)
          have hs' : s'.val = (pre ++ [u]) ++ v :: [] := by simp [hs]
          obtain ⟨v', q1, q2⟩ := push_is v k (by omega)
          rw [if_neg (by simpa using z)]
          simp only [e3, a3, vec_mut rfl (get_mid hs' b3), q1, bind_tc_ok, uncurry_apply_pair, p1]
          exact .ret ⟨_, rfl, .inr (.inl ⟨by omega, rfl, ⟨v', by simpa using set_mid hs' b3 v', q2⟩, p3⟩)⟩
    · dsimp only at h2 h4
      have g : s'.val[i.val]? = some l := by simp [h2, h1]
      obtain ⟨x, w, k1, -, -, k3⟩ := total_runs G s' i g e2
      obtain ⟨o', p1, p2⟩ := push_is o t (by simp [h4]; omega)
      simp only [circuit.add_loop1.body, en, bind_tc_ok, uncurry_apply_pair, vec_at rfl g, vec_at (i := 0#usize) rfl k1, k3, a2]
      rw [if_neg (by scalar_tac)]
      simp only [bind_tc_ok, uncurry_apply_pair, p1]
      exact .ret ⟨_, rfl, .inr (.inr ⟨by omega, rfl, by simp [p2, h4]⟩)⟩
    · omega
  · rintro it it' ⟨f, s', o⟩ en hI
    simp only [circuit.add_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
    rcases hI with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1, h2⟩
    · omega
    · omega
    · exact .ret ⟨_, rfl, h2, h1⟩

theorem add_runs (columns : alloc.vec.Vec (alloc.vec.Vec B)) {out} (h : weight (lists columns.val) < 2 ^ 32)
    (e : Gate.add G (lists columns.val) c = ok (out, c')) : circuit.add G c columns ⦃ r d => r.val = out ∧ d = c' ⦄ := by
  obtain ⟨a, b, rest, hc⟩ : ∃ a b rest, columns.val = a :: b :: rest := by
    unfold Gate.add at e
    match hc : columns.val with
    | [] | [_] => simp [hc, lists, Gate.addFrom] at e
    | a :: b :: rest => exact ⟨a, b, rest, rfl⟩
  have e' : Gate.addFrom G a.val (lists (b :: rest)) c = ok (out, c') := by simpa [Gate.add, hc, lists] using e
  have hl : columns.val.length = rest.length + 2 := by simp [hc]
  unfold circuit.add
  step as ⟨i, hi⟩
  have hi : i.val + 2 = columns.val.length := by scalar_tac
  obtain ⟨⟨d, s⟩, e1, pre, u, v, ds, out', k1, k2, k3, rfl, k5, k6⟩ := spec_imp_exists
    (lower_runs G columns i hc (by simp; omega) (by simpa [hc, lists, weight] using h) e')
  simp only [e1, bind_tc_ok, uncurry_apply_pair]
  exact upper_runs W G k1 (by simp; omega) k3 (by omega) k5 _ rfl

end Refine.NunatakCores.Proof.Sim
