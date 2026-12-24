import Refine.NunatakCores.Proof.Circuit.Runs.First
/-! # Step 1 of the addition runs its script -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sim
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
variable {C B P : Type} (G : circuit.Gates C B P) {c c' : C}

theorem set_mid {α : Type} {s : alloc.vec.Vec α} {pre a rest} {i : Usize} (hs : s.val = pre ++ a :: rest) (hi : i.val = pre.length) (x : α) :
    (s.set i x).val = pre ++ x :: rest := by simp [hs, hi]
theorem get_mid {α : Type} {s : alloc.vec.Vec α} {pre a rest} {i : Usize} (hs : s.val = pre ++ a :: rest) (hi : i.val = pre.length) :
    s.val[i.val]? = some a := by simp [hs, hi]
theorem empty_is {α : Type} (A : Type) (v : alloc.vec.Vec α) : alloc.vec.Vec.is_empty A v = ok v.val.isEmpty := by
  simp [alloc.vec.Vec.is_empty]

/-- The end of a turn: the carry goes to the next column, and the sum to this one. -/
theorem pushed {pre post : List (alloc.vec.Vec B)} {i : Usize} (hi : i.val = pre.length) {s : alloc.vec.Vec (alloc.vec.Vec B)} {a b}
    (hs : s.val = pre ++ a :: b :: post) (carry sum : B) (d : C) (h : a.val.length + b.val.length + 2 < 2 ^ 32 + 1) :
    ∃ (r : alloc.vec.Vec _) (a' b' : alloc.vec.Vec B), r.val = pre ++ a' :: b' :: post ∧ a'.val = a.val ++ [sum] ∧ b'.val = b.val ++ [carry] ∧
    (do
      let i2 ← i + 1#usize
      let (v6, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec B)) s i2
      let v7 ← alloc.vec.Vec.push v6 carry
      let (v8, back3) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec B)) (back v7) i
      let v9 ← alloc.vec.Vec.push v8 sum
      ok (ControlFlow.cont (d, back3 v9)) : Result (ControlFlow _ (C × alloc.vec.Vec (alloc.vec.Vec B)))) = ok (.cont (d, r)) := by
  have big := usize_big
  have hl := s.property
  rw [hs] at hl
  simp only [List.length_append, List.length_cons] at hl
  obtain ⟨i2, e2, h2⟩ := spec_imp_exists (show i + 1#usize ⦃ r => r.val = (pre ++ [a]).length ⦄ by step*)
  have hs' : s.val = (pre ++ [a]) ++ b :: post := by simp [hs]
  obtain ⟨b', p1, q1⟩ := push_is b carry (by omega)
  obtain ⟨a', p2, q2⟩ := push_is a sum (by omega)
  have s1 : (s.set i2 b').val = pre ++ a :: b' :: post := by simp [set_mid hs' h2]
  refine ⟨_, a', b', set_mid s1 hi a', q2, q1, ?_⟩
  simp only [e2, bind_tc_ok, vec_mut rfl (get_mid hs' h2), uncurry_apply_pair, p1, vec_mut rfl (get_mid s1 hi), p2]

theorem shrink_runs {pre post : List (alloc.vec.Vec B)} {i : Usize} (hi : i.val = pre.length) {columns : alloc.vec.Vec (alloc.vec.Vec B)} {a b}
    (hc : columns.val = pre ++ a :: b :: post) (hw : a.val.length + b.val.length < 2 ^ 32) {x y}
    (e : Gate.shrink G a.val.length a.val b.val c = ok ((x, y), c')) :
    circuit.add_loop0_loop0 G c columns i ⦃ d r => d = c' ∧ ∃ u v : alloc.vec.Vec B, r.val = pre ++ u :: v :: post ∧ u.val = x ∧ v.val = y ∧
      x.length ≤ 1 ∧ x.length + y.length ≤ a.val.length + b.val.length ⦄ := by
  unfold circuit.add_loop0_loop0
  refine loop.spec_decr_nat (fun s => (s.2.val[i.val]?.map (·.val.length)).getD 0) (fun s => ∃ (n : ℕ) (u v : alloc.vec.Vec B),
    s.2.val = pre ++ u :: v :: post ∧ u.val.length ≤ n ∧ u.val.length + v.val.length ≤ a.val.length + b.val.length ∧
      Gate.shrink G n u.val v.val s.1 = ok ((x, y), c')) _ _ _ ?_ ⟨_, a, b, hc, le_rfl, le_rfl, e⟩
  rintro ⟨d, s⟩ ⟨n, u, v, hs, hn, hl, e1⟩
  dsimp only at hs e1
  have g0 := get_mid hs hi
  simp only [circuit.add_loop0_loop0.body, vec_at rfl g0, bind_tc_ok]
  by_cases lt : u.val.length ≤ 1
  · rw [if_neg (by scalar_tac)]
    have : (pure (u.val, v.val) : Script C _) d = ok ((x, y), c') := by
      cases n with
      | zero => exact e1
      | succ n => rw [Gate.shrink, if_pos lt] at e1; exact e1
    obtain ⟨e2, rfl⟩ := pure_ok this
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    exact .ret ⟨rfl, u, v, hs, rfl, rfl, lt, hl⟩
  · rw [if_pos (by scalar_tac)]
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Gate.shrink, if_neg lt] at e1
    obtain ⟨⟨x1, r1⟩, d1, a1, e2⟩ := run_bind_ok e1
    obtain ⟨k1, l1, w1, f1, rfl⟩ := first_runs G u a1
    rw [k1] at e2
    obtain ⟨⟨x2, r2⟩, d2, a2, e3⟩ := run_bind_ok e2
    obtain ⟨k2, l2, w2, f2, rfl⟩ := first_runs G w1 a2
    rw [k2] at e3
    have s1 := set_mid hs hi w1
    have s2 := set_mid s1 hi w2
    simp only [vec_mut rfl g0, bind_tc_ok, uncurry_apply_pair, f1, vec_mut rfl (get_mid s1 hi), f2, vec_at rfl (get_mid s2 hi), empty_is,
      lift, single_vec]
    dsimp only at e3
    split at e3
    · rename_i z
      obtain ⟨carry, d3, a3, e4⟩ := run_bind_ok e3
      obtain ⟨sum, d4, a4, e5⟩ := run_bind_ok e4
      simp only [Gate.keep, Gate.xor] at a3 a4
      obtain ⟨r, a', b', h1, h2, h3, h4⟩ := pushed hi s2 carry sum d4 (by omega)
      have z' : w2.val = [] := by simpa using z
      simp only [if_pos z, a3, a4, bind_tc_ok, uncurry_apply_pair]
      refine spec_of_eq h4 ⟨⟨n, a', b', h1, ?_, ?_, ?_⟩, ?_⟩
      · simp [h2, z']; omega
      · simp [h2, h3, z'] at l2 ⊢; omega
      · rw [h2, h3, z']; exact e5
      · simp [get_mid h1 hi, g0, h2]; omega
    · rename_i z
      obtain ⟨⟨x3, r3⟩, d3, a3, e4⟩ := run_bind_ok e3
      obtain ⟨k3, l3, w3, f3, rfl⟩ := first_runs G w2 a3
      rw [k3] at e4
      obtain ⟨left, d4, a4, e5⟩ := run_bind_ok e4
      obtain ⟨right, d5, a5, e6⟩ := run_bind_ok e5
      obtain ⟨carry, d6, a6, e7⟩ := run_bind_ok e6
      obtain ⟨sum, d7, a7, e8⟩ := run_bind_ok e7
      simp only [Gate.keep, Gate.xor] at a4 a5 a6 a7
      obtain ⟨r, a', b', h1, h2, h3, h4⟩ := pushed hi (set_mid s2 hi w3) carry sum d7 (by omega)
      simp only [if_neg z, vec_mut rfl (get_mid s2 hi), f3, a4, a5, a6, a7, bind_tc_ok, uncurry_apply_pair]
      refine spec_of_eq h4 ⟨⟨n, a', b', h1, ?_, ?_, ?_⟩, ?_⟩
      · simp [h2]; omega
      · simp [h2, h3]; omega
      · rw [h2, h3]; exact e8
      · simp [get_mid h1 hi, g0, h2]; omega

end Refine.NunatakCores.Proof.Sim
