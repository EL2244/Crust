import Refine.NunatakCores.Proof.Circuit.Base
/-! # Loops of the code against folds and maps of a script -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sim
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open ControlFlow
variable {C α β σ τ ρ : Type}

theorem max_eq (W : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
theorem pure_ok {a b : α} {c d : C} (h : (pure a : Script C α) c = ok (b, d)) : b = a ∧ d = c := by
  rw [run_pure] at h; simp_all
theorem item_bind {l : List α} {i : ℕ} {f : α → Script C β} {c : C} {y} (h : (item l i >>= f) c = ok y) :
    ∃ x, l[i]? = some x ∧ f x c = ok y := by
  obtain ⟨x, d, u, v⟩ := run_bind_ok h
  exact ⟨x, (item_ok u).1, (item_ok u).2 ▸ v⟩
theorem mapM_ok {l : List α} {f : α → Script C β} {c c' out} (h : l.mapM f c = ok (out, c')) :
    List.Forall₂ (fun a b => ∃ c d, f a c = ok (b, d)) l out := by
  induction l generalizing c out with
  | nil => obtain ⟨rfl, -⟩ := pure_ok h; exact .nil
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, d, h1, h⟩ := run_bind_ok h
    obtain ⟨r, e, h2, h⟩ := run_bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact .cons ⟨_, _, h1⟩ (ih h2)
theorem mapM_length {l : List α} {f : α → Script C β} {c c' out} (h : l.mapM f c = ok (out, c')) : out.length = l.length :=
  (mapM_ok h).length_eq.symm

/-- A loop on a..b against a fold over a list with one item for each turn. -/
theorem loop_foldlM (body : Span × σ → Result (ControlFlow (Span × σ) ρ)) (l : List α) (f : τ → α → Script C τ)
    (R : ℕ → σ → τ → C → Prop) (post : ρ → Prop) (a b : Usize) (s : σ) {t t' c c'} (hab : b.val = a.val + l.length)
    (e : l.foldlM f t c = ok (t', c')) (h0 : R 0 s t c)
    (hs : ∀ (i : Usize) k it it' s t c x t₁ c₁, i.val = a.val + k → l[k]? = some x → nextOf it = ok (some i, it') → R k s t c →
      f t x c = ok (t₁, c₁) → body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ R (k + 1) s' t₁ c₁ ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → R l.length s t' c' → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun i s => ∃ k t c, i = a.val + k ∧ (l.drop k).foldlM f t c = ok (t', c') ∧ R k s t c) post a b s
    (by omega) ⟨0, t, c, rfl, e, h0⟩ ?_ ?_
  · rintro i it it' s hi en ⟨k, t, c, e1, e2, h⟩
    have hk : k < l.length := by omega
    rw [List.drop_eq_getElem_cons hk, List.foldlM_cons] at e2
    obtain ⟨t₁, c₁, u, v⟩ := run_bind_ok e2
    refine spec_mono (hs i k it it' s t c _ t₁ c₁ e1 (List.getElem?_eq_getElem hk) en h u) ?_
    rintro _ ⟨s', rfl, h'⟩
    exact ⟨s', rfl, k + 1, t₁, c₁, by omega, v, h'⟩
  · rintro it it' s en ⟨k, t, c, e1, e2, h⟩
    obtain rfl : k = l.length := by omega
    rw [List.drop_length] at e2
    obtain ⟨rfl, rfl⟩ := pure_ok e2
    exact hd it it' s en h
theorem mapM_fold {l : List α} {f : α → Script C β} {c c' out} (acc : List β) (h : l.mapM f c = ok (out, c')) :
    l.foldlM (fun acc x => (do pure (acc ++ [← f x]) : Script C _)) acc c = ok (acc ++ out, c') := by
  induction l generalizing c out acc with
  | nil => obtain ⟨rfl, rfl⟩ := pure_ok h; simp [run_pure]
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, d, h1, h⟩ := run_bind_ok h
    obtain ⟨r, e, h2, h⟩ := run_bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    rw [List.foldlM_cons, run_bind, run_bind, h1]
    simpa [run_pure] using ih (acc ++ [b]) h2
/-- The same against a map. R k s done c holds after k turns, which gave the items done. -/
theorem loop_mapM (body : Span × σ → Result (ControlFlow (Span × σ) ρ)) (l : List α) (f : α → Script C β)
    (R : ℕ → σ → List β → C → Prop) (post : ρ → Prop) (a b : Usize) (s : σ) {out c c'} (hab : b.val = a.val + l.length)
    (e : l.mapM f c = ok (out, c')) (h0 : R 0 s [] c)
    (hs : ∀ (i : Usize) k it it' s t c x y c₁, i.val = a.val + k → l[k]? = some x → nextOf it = ok (some i, it') → R k s t c →
      f x c = ok (y, c₁) → body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ R (k + 1) s' (t ++ [y]) c₁ ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → R l.length s out c' → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop_foldlM body l _ R post a b s hab (mapM_fold [] e) h0 ?_ (by simpa using hd)
  intro i k it it' s t c x t₁ c₁ e1 e2 en h u
  obtain ⟨y, d, u, v⟩ := run_bind_ok u
  obtain ⟨rfl, rfl⟩ := pure_ok v
  exact hs i k it it' s t c x y _ e1 e2 en h u
theorem single_vec (x : α) : alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [x])) = Batch.Build.vec [x] := by
  apply alloc.vec.Vec.ext; rw [vec_val (by simp)]; simp [alloc.slice.Slice.into_vec]

end Refine.NunatakCores.Proof.Sim
