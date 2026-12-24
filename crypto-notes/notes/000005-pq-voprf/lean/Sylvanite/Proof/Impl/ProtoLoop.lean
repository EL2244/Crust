import Sylvanite.Proof.Impl.ProtoDefs
/-! Loops that append to a vector. -/
open Aeneas Aeneas.Std sylvanite_core ControlFlow
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl

theorem extend_any_spec {α : Type} (inst : core.clone.Clone α) (hc : ∀ x, inst.clone x = .ok x)
    (v : alloc.vec.Vec α) (s : Slice α) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice inst v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := s)
    (fun x _ => hc x))
  rw [dif_pos h]
  split <;> rename_i hm <;> rw [e] at hm <;> simp_all

/-- Round `j < n` appends a list of at most `K` entries that satisfies `Q j`. -/
theorem append_loop {α : Type} (body : alloc.vec.Vec α × Usize →
      Result (ControlFlow (alloc.vec.Vec α × Usize) (alloc.vec.Vec α)))
    (n K : ℕ) (Q : ℕ → List α → Prop) (init : alloc.vec.Vec α)
    (hc : ∀ out (j : Usize), j.val < n → out.val.length ≤ init.val.length + j.val * K →
      body (out, j) ⦃ r => ∃ out' j' e, r = cont (out', j') ∧ j'.val = j.val + 1 ∧
        out'.val = out.val ++ e ∧ e.length ≤ K ∧ Q j.val e ⦄)
    (hd : ∀ out (j : Usize), j.val = n → body (out, j) = .ok (done out)) :
    loop body (init, 0#usize) ⦃ r => ∃ l : Fin n → List α,
      r.val = init.val ++ (List.ofFn l).flatten ∧ ∀ i : Fin n, Q i (l i) ⦄ := by
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec α × Usize => n - p.2.val)
    (fun p => p.2.val ≤ n ∧ p.1.val.length ≤ init.val.length + p.2.val * K ∧
      ∃ l : Fin p.2.val → List α, p.1.val = init.val ++ (List.ofFn l).flatten ∧ ∀ i : Fin _, Q i (l i))
  · rintro ⟨out, j⟩ ⟨h1, h2, l, h3, h4⟩
    dsimp only at h1 h2 l h3 h4 ⊢
    rcases h1.lt_or_eq with h | h
    · apply WP.spec_mono (hc out j h h2)
      rintro r ⟨out', j', e, rfl, e1, e2, e3, e4⟩
      dsimp only
      refine ⟨⟨by omega, by rw [e2, e1, List.length_append, add_mul]; omega, ?_⟩, by omega⟩
      rw [e1]
      refine ⟨Fin.snoc (α := fun _ => List α) l e, ?_, fun i => ?_⟩
      · rw [e2, h3, List.ofFn_succ']; simp
      · induction i using Fin.lastCases with
        | last => simpa using e4
        | cast i => simpa using h4 i
    · rw [hd out j h]
      subst h
      simp only [WP.spec_ok]
      exact ⟨l, h3, h4⟩
  · exact ⟨by simp, by simp, Fin.elim0, (List.append_nil _).symm, fun i => i.elim0⟩

/-- Round `j < n` pushes one entry that satisfies `Q j`. -/
theorem ppush_loop {α : Type} (body : alloc.vec.Vec α × Usize →
      Result (ControlFlow (alloc.vec.Vec α × Usize) (alloc.vec.Vec α)))
    (n : ℕ) (Q : ℕ → α → Prop) (init : alloc.vec.Vec α)
    (hc : ∀ out (j : Usize), j.val < n → out.val.length ≤ init.val.length + j.val →
      body (out, j) ⦃ r => ∃ out' j' e, r = cont (out', j') ∧ j'.val = j.val + 1 ∧
        out'.val = out.val ++ [e] ∧ Q j.val e ⦄)
    (hd : ∀ out (j : Usize), j.val = n → body (out, j) = .ok (done out)) :
    loop body (init, 0#usize) ⦃ r => ∃ l : Fin n → α,
      r.val = init.val ++ List.ofFn l ∧ ∀ i : Fin n, Q i (l i) ⦄ := by
  apply WP.spec_mono (append_loop body n 1 (fun j e => ∃ a, e = [a] ∧ Q j a) init ?_ hd)
  · rintro r ⟨l, h1, h2⟩
    choose f hf hq using h2
    refine ⟨f, ?_, hq⟩
    rw [h1, show l = fun i => [f i] from funext hf]
    congr 1
    rw [show (fun i => [f i]) = (fun a => [a]) ∘ f from rfl, ← List.map_ofFn]
    induction List.ofFn f <;> simp_all
  · intro out j h1 h2
    apply WP.spec_mono (hc out j h1 (by simpa using h2))
    rintro r ⟨out', j', e, e0, e1, e2, e3⟩
    exact ⟨out', j', [e], e0, e1, e2, by simp, e, rfl, e3⟩

theorem Fps.ofFn {L : Usize} {p n : ℕ} {l : Fin n → fp.Fp L} {f : Fin n → ZMod p}
    (h : ∀ i, Fp.Rep p (l i) (f i)) : Fps p (List.ofFn l) f :=
  ⟨by simp, fun i _ => by simpa using h i⟩

theorem Fps.getAt {L : Usize} {p n : ℕ} {v : List (fp.Fp L)} {f : Fin n → ZMod p} (h : Fps p v f)
    {i : ℕ} (hi : i < v.length) : Fp.Rep p v[i] (f ⟨i, h.len ▸ hi⟩) := h.rep ⟨i, h.len ▸ hi⟩ hi

/-- Entry `i * k + u` of rows of length `k` laid end to end. -/
theorem getElem!_flatten_ofFn {α : Type} [Inhabited α] {n k : ℕ} (l : Fin n → List α)
    (hl : ∀ i, (l i).length = k) (i : Fin n) {u : ℕ} (hu : u < k) :
    (List.ofFn l).flatten[i.val * k + u]! = (l i)[u]! := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    induction i using Fin.cases with
    | zero => simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (hl 0 ▸ hu)]
    | succ i =>
      rw [← ih (fun i => l i.succ) (fun i => hl _) i]
      simp only [List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [hl, Fin.val_succ, add_mul]; omega), hl]
      congr 2
      rw [Fin.val_succ, add_mul]; omega

theorem length_flatten_ofFn {α : Type} {n k : ℕ} (l : Fin n → List α)
    (hl : ∀ i, (l i).length = k) : (List.ofFn l).flatten.length = n * k := by
  simp [List.length_flatten, List.map_ofFn, Function.comp_def, hl]

end Sylvanite.Impl
