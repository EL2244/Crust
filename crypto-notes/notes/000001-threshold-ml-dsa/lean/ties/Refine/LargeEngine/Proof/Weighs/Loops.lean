import Refine.LargeEngine.Proof.Framed.Steps
/-! # Loops that append and loops that add -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


variable {T S σ : Type}
/-- A loop whose turn i appends items that read as g i. -/
theorem flat_loop (R : T → S → Prop) (g : ℕ → List S) (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (n : Usize) (v : alloc.vec.Vec T) (pre : List S) (h0 : List.Forall₂ R v.val pre)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') →
      List.Forall₂ R x.val (pre ++ (List.range i.val).flatMap g) →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ List.Forall₂ R x'.val (pre ++ (List.range i.val).flatMap g ++ g i.val) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => List.Forall₂ R r.val (pre ++ (List.range n.val).flatMap g) ⦄ := by
  refine index_loop body (fun k x => List.Forall₂ R x.val (pre ++ (List.range k).flatMap g)) _ _ _ _ (by simp) (by simpa using h0) ?_ ?_
  · intro i it it' x hi nx p
    refine spec_mono (hs i it it' x hi nx p) ?_
    rintro _ ⟨x', rfl, h⟩
    exact ⟨_, rfl, by simpa [List.range_succ] using h⟩
  · intro it it' x nx p
    exact spec_mono (hd it it' x nx) fun _ e => ⟨x, e, p⟩
/-- What a turn that appends one item gives. -/
def Pushed (R : T → S → Prop) (it : Span) (x : alloc.vec.Vec T) (s : S) (r : ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)) : Prop :=
  ∃ (x' : alloc.vec.Vec T) (y : T), r = cont (it, x') ∧ x'.val = x.val ++ [y] ∧ R y s
theorem pushed {R : T → S → Prop} {it : Span} {x : alloc.vec.Vec T} {s : S} {y : T} (h : x.val.length < Usize.max) (hy : R y s) :
    (do let x' ← alloc.vec.Vec.push x y; ok (cont (it, x'))) ⦃ r => Pushed R it x s r ⦄ :=
  spec_bind (alloc.vec.Vec.push_spec x y h) fun x' e => (spec_ok _).2 ⟨x', y, rfl, e, hy⟩
/-- A loop whose turn i appends one item that reads as f i. -/
theorem map_loop (R : T → S → Prop) (f : ℕ → S) (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (n : Usize) (v : alloc.vec.Vec T) (pre : List S) (h0 : List.Forall₂ R v.val pre) (cap : pre.length + n.val < 2 ^ 32)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') → x.val.length < Usize.max →
      body (it, x) ⦃ r => Pushed R it' x (f i.val) r ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => List.Forall₂ R r.val (pre ++ (List.range n.val).map f) ⦄ := by
  rw [List.map_eq_flatMap]
  refine flat_loop R _ body n v pre h0 (fun i it it' x hi nx p => ?_) hd
  have := p.length_eq
  rw [← List.map_eq_flatMap, List.length_append, List.length_map, List.length_range] at this
  refine spec_mono (hs i it it' x hi nx (by have := @usize_big; omega)) ?_
  rintro _ ⟨x', y, rfl, e, hy⟩
  exact ⟨_, rfl, e ▸ List.rel_append p (.cons hy .nil)⟩
/-- A loop whose turn i adds d i to the values that the state holds. -/
theorem add_loop {M : Type} [AddCommMonoid M] (V : σ → M → Prop) (d : ℕ → M) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (n : Usize)
    (s : σ) (f : M) (h0 : V s f)
    (hs : ∀ (i : Usize) it it' x g, i.val < n.val → nextOf it = ok (some i, it') → V x g →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ V x' (g + d i.val) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => V r (f + ∑ i ∈ range n.val, d i) ⦄ := by
  refine index_loop body (fun k x => V x (f + ∑ i ∈ range k, d i)) _ _ _ _ (by simp) (by simpa using h0) ?_ ?_
  · intro i it it' x hi nx p
    refine spec_mono (hs i it it' x _ hi nx p) ?_
    rintro _ ⟨x', rfl, h⟩
    exact ⟨_, rfl, by rwa [sum_range_succ, ← add_assoc]⟩
  · intro it it' x nx p
    exact spec_mono (hd it it' x nx) fun _ e => ⟨x, e, p⟩
theorem new_val (T : Type) : (alloc.vec.Vec.new T).val = [] := rfl
theorem forall₂_at {R : T → S → Prop} {a : List T} {b : List S} [Inhabited T] (h : List.Forall₂ R a b) {i : ℕ} (hi : i < b.length) (z : S) :
    R a[i]! (b.getD i z) := by
  have hi' := hi.trans_eq h.length_eq.symm
  rw [getElem!_pos a i hi', List.getD_eq_getElem _ _ hi]
  exact h.get hi' hi

/-! ## Rows of scalars -/
variable {ρ : Ring}
/-- n scalars with the values f. -/
def Cells (ρ : Ring) (n : ℕ) (l : List U64) (f : ℕ → ℤ) : Prop := l.length = n ∧ IsRow ρ l f
theorem Cells.at {n l f p} (h : Cells ρ n l f) (hp : p < n) : IsScalar ρ l[p]! (f p) := h.2.bang (h.1 ▸ hp)
theorem Cells.add {n l f p} (h : Cells ρ n l f) (hp : p < n) {v : U64} {y : ℤ} (hv : IsScalar ρ v (f p + y)) :
    Cells ρ n (l.set p v) (f + Pi.single p y) := by
  refine ⟨by simpa using h.1, row_iff.2 fun c hc => ?_⟩
  rw [bang_set _ (h.1 ▸ hp), Pi.add_apply, Pi.single_apply]
  split
  · rename_i e; rwa [e]
  · rw [add_zero]; exact h.at (by simpa [h.1] using hc)
theorem cells_zero (ρ : Ring) (n : ℕ) : Cells ρ n (List.replicate n 0#u64) 0 :=
  ⟨by simp, fun c hc => by rw [List.getElem_replicate]; exact scalar_zero ρ⟩
theorem cells_of_zero {m : base.Matrix} {a b : ℕ} (h : IsMat ρ m (.zero a b)) (hh : m.high.val = []) : Cells ρ (a * b) m.at.val 0 := by
  refine ⟨h.length, row_iff.2 fun p hp => ?_⟩
  obtain ⟨r, hr, c, hc, rfl⟩ := split_index (h.length ▸ hp)
  exact h.entry (fun _ => hh) hr hc
theorem Cells.mat {m : base.Matrix} {M : Mat} {f} (h : Cells ρ (M.rows * M.cols) m.at.val f) (hr : m.rows.val = M.rows) (hc : m.cols.val = M.cols)
    (caps : M.rows < 2 ^ 16 ∧ M.cols < 2 ^ 16) (hh : m.high.val = [])
    (e : ∀ r < M.rows, ∀ c < M.cols, (f (r * M.cols + c) : ZMod (pub ρ)) = M.val r c) : IsMat ρ m M :=
  isMat_of_entries hr hc caps h.1 hh fun r u c v => (h.at (index_lt u v)).congr (e r u c v)
theorem single_at {cols r c r' c' : ℕ} (hc : c < cols) (hc' : c' < cols) (y : ℤ) :
    (Pi.single (r' * cols + c') y : ℕ → ℤ) (r * cols + c) = if r' = r ∧ c' = c then y else 0 := by
  rw [Pi.single_apply]
  refine if_congr ⟨fun e => ?_, fun e => by rw [e.1, e.2]⟩ rfl rfl
  obtain rfl : r' = r := by rw [← block_div r hc, e, block_div r' hc']
  omega
theorem lanes_le (ρ : Ring) : 1 ≤ lanes ρ ∧ lanes ρ ≤ 4 := by cases ρ <;> simp [lanes]
theorem planes_ok [Fact Words64] (ρ : Ring) : ∃ w : Usize, base.Ring.planes ρ = ok w ∧ w.val = coords ρ := spec_imp_exists (Ring.planes_spec ρ)
theorem lanes_ok [Fact Words64] (ρ : Ring) : ∃ w : Usize, base.Ring.lanes ρ = ok w ∧ w.val = lanes ρ := spec_imp_exists (Ring.lanes_spec ρ)
theorem bits_ok [Fact Words64] (ρ : Ring) : ∃ w : Usize, base.Ring.bits ρ = ok w ∧ w.val = bitsOf ρ := spec_imp_exists (Ring.bits_spec ρ)

end Refine.LargeEngine.Proof.Frames
