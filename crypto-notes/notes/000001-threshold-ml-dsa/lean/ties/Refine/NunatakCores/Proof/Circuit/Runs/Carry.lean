import Refine.NunatakCores.Proof.Circuit.Runs.Tools
/-! # carry runs its script -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sim
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
variable {C B P : Type} (G : circuit.Gates C B P) {c c' : C}

theorem slice_at {α : Type} {s : Slice α} {i : Usize} {k x} (e : i.val = k) (h : s.val[k]? = some x) : s.index_usize i = ok x := by
  subst e
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i hi)
  exact e
theorem word_is {m : Result Usize} {x : Usize} (h : m ⦃ r => r.val = x.val ⦄) : m = ok x := by
  obtain ⟨y, e, h⟩ := spec_imp_exists h
  rw [e, UScalar.eq_of_val_eq h]

theorem carry_runs' (y pairs : Slice B) (j : Slice P) {out} (h : y.val.length < 2 ^ 32)
    (e : Gate.carry G y.val pairs.val j.val c = ok (out, c')) : circuit.carry G c y pairs j ⦃ r d => r = out ∧ d = c' ⦄ := by
  unfold Gate.carry at e
  obtain ⟨y0, e0, e⟩ := item_bind e
  unfold circuit.carry
  rw [slice_at (i := 0#usize) rfl e0]
  step as ⟨n, hn⟩
  unfold circuit.carry_loop
  refine loop_foldlM _ _ _ (fun _ s t c => s = (c, t)) _ 0#usize n _ (by simp at hn ⊢; omega) e rfl ?_ ?_
  · rintro i k it it' _ t c x t₁ c₁ e1 e2 en rfl u
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 e2
    simp only [List.length_range, List.getElem_range] at hk u
    obtain rfl : k = i.val := by simpa using e1.symm
    have big := usize_big
    obtain ⟨i1, a1, h1⟩ := spec_imp_exists (show 2#usize * i ⦃ r => r.val = 2 * i.val ⦄ by step*)
    obtain ⟨i2, a2, h2⟩ := spec_imp_exists (show i1 + 1#usize ⦃ r => r.val = 2 * i.val + 1 ⦄ by step*)
    obtain ⟨⟨g, p⟩, d, v, u⟩ := run_bind_ok u
    have tail : (if i = 0#usize then ok (ControlFlow.cont (it', d, g)) else do
        let y1 ← lift (Std.Array.to_slice (Array.make 1#usize [(p, t)] : Std.Array (B × B) 1#usize))
        let (generate1, c2) ← G.keep d (alloc.slice.Slice.into_vec y1) (some g)
        ok (ControlFlow.cont (it', c2, generate1)) : Result (ControlFlow (Span × C × B) (B × C))) = ok (.cont (it', c₁, t₁)) := by
      split at u
      · rename_i z
        obtain ⟨rfl, rfl⟩ := pure_ok u
        rw [if_pos (by scalar_tac)]
      · rename_i z
        rw [if_neg (by scalar_tac)]
        simp only [lift, bind_tc_ok, single_vec]
        rw [show G.keep d _ _ = ok (t₁, c₁) from u]; simp
    unfold Gate.group at v
    obtain ⟨a, ea, v⟩ := item_bind v
    obtain ⟨w, ew, v⟩ := item_bind v
    simp only [circuit.carry_loop.body, en, bind_tc_ok, uncurry_apply_pair, a1, a2, slice_at h1 ea, slice_at h1 ew]
    dsimp only at v
    split at v
    · rename_i lt
      obtain ⟨b, eb, v⟩ := item_bind v
      obtain ⟨z, ez, v⟩ := item_bind v
      obtain ⟨low, _, x1, v⟩ := run_bind_ok v
      obtain ⟨high, _, x2, v⟩ := run_bind_ok v
      obtain ⟨q, eq, v⟩ := item_bind v
      obtain ⟨tt, _, x3, v⟩ := run_bind_ok v
      obtain ⟨both, _, x4, v⟩ := run_bind_ok v
      obtain ⟨fl, _, x5, v⟩ := run_bind_ok v
      obtain ⟨g', _, x6, v⟩ := run_bind_ok v
      obtain ⟨ot, _, x7, v⟩ := run_bind_ok v
      obtain ⟨p', _, x8, v⟩ := run_bind_ok v
      obtain ⟨hh, rfl⟩ := pure_ok v
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
      simp only [Gate.and, Gate.xor, Gate.flip] at x1 x2 x3 x4 x5 x6 x7 x8
      rw [if_pos (by scalar_tac)]
      simp only [slice_at h2 eb, slice_at h2 ez, slice_at rfl eq, x1, x2, x3, x4, x5, x6, x7, x8, bind_tc_ok, uncurry_apply_pair]
      exact spec_of_eq tail ⟨_, rfl, rfl⟩
    · rename_i lt
      obtain ⟨g', _, x1, v⟩ := run_bind_ok v
      obtain ⟨p', _, x2, v⟩ := run_bind_ok v
      obtain ⟨hh, rfl⟩ := pure_ok v
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
      simp only [Gate.and, Gate.flip] at x1 x2
      rw [if_neg (by scalar_tac)]
      simp only [x1, x2, bind_tc_ok, uncurry_apply_pair]
      exact spec_of_eq tail ⟨_, rfl, rfl⟩
  · rintro it it' _ en rfl
    simp [circuit.carry_loop.body, en]

end Refine.NunatakCores.Proof.Sim
