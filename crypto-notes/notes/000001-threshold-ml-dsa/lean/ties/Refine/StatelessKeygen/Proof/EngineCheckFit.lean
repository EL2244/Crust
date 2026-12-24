import Refine.StatelessKeygen.Proof.EngineCheckSums
import Refine.StatelessKeygen.Proof.EngineCheckBase
/-! # The line that meets three vectors -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open Check

namespace Check
theorem read_array {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize a i ⦃ x => x = a.val[i.val]! ∧ x ∈ a.val ∧ a.val[i.val]? = some x ⦄ := by
  have l : i.val < a.val.length := by simpa using h
  step as ⟨x, e⟩
  exact ⟨by rw [e, getElem!_pos a.val i.val l], e ▸ List.getElem_mem l, by rw [e, List.getElem?_eq_getElem l]⟩
theorem scalars_eq {ty : UScalarTy} (inst : core.cmp.PartialEq (UScalar ty) (UScalar ty))
    (h : ∀ x y, inst.ne x y ⦃ b => b = true ↔ x ≠ y ⦄) (a b : Slice (UScalar ty)) :
    core.slice.cmp.PartialEqSlice.eq inst a b ⦃ r => r = true ↔ a.val = b.val ⦄ :=
  spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec inst a b (fun x y => by simpa using h x y)) fun r e => by
    rw [e]; exact ⟨fun h => by rw [h], fun h => by ext1; exact h⟩
theorem whole_vec {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) v () ⦃ s => s.val = v.val ⦄ := (spec_ok v.slice).2 rfl
end Check

theorem on_line_spec (a : Usize) (u : Slice U32) (b : Usize) (v : Slice U32) (i : Usize) (z : Slice U32) (ha : a.val < 4)
    (hb : b.val < 4) (hi : i.val < 4) (hu : Low u.val) (hv : Low v.val) (hz : Low z.val) :
    engine.on_line a u b v i z ⦃ r => r = true ↔ (vals u.val).length = (vals v.val).length ∧
      line a.val (vals u.val) b.val (vals v.val) (point i.val) = vals z.val ⦄ := by
  unfold engine.on_line
  refine choose (fun c => choose (fun d => ?_) fun d => (spec_ok _).2 ⟨nofun, fun h => ?_⟩) fun c =>
    (spec_ok _).2 ⟨nofun, fun h => absurd (by have := h.1; simp at this; scalar_tac) c⟩
  · step as ⟨s, es⟩
    step as ⟨t, et⟩
    step as ⟨x, lx, ex⟩
    step with interpolate_two s t x a b u v (by rw [es]; rfl) (by rw [et]; rfl) ha hb hu hv lx as ⟨y, ly, ey, _⟩
    step with whole_vec y as ⟨w, ew⟩
    refine spec_mono (scalars_eq _ (by simp) w z) fun r e => ?_
    rw [e, ← ex, ← ey, vals_inj ly hz, ew]
    simp; scalar_tac
  · have := congrArg List.length h.2
    have l := h.1
    simp [line] at this l
    exact absurd (by scalar_tac) d
theorem met_spec (v : RustVectors) (a b : Usize) (ha : a.val < 4) (hb : b.val < 4) (hv : LowVectors v) :
    engine.met v a b ⦃ r => ∀ i < 4, (r.val[i]! = true ↔ OnLine (toVectors v) a.val b.val i) ⦄ := by
  unfold engine.met engine.met_loop
  refine spec_mono (fill_loop _ (fun i x => x = true ↔ OnLine (toVectors v) a.val b.val i) _ _ _ (by simp) (by simp [parties])
    ?_ ?_) fun r h i hi => h.1 i (by simp) (by rwa [parties])
  · intro i it it' on _ hi e _ _
    rw [parties] at hi
    simp only [engine.met_loop.body, e, bind_tc_ok]
    step with read_array v a ha as ⟨x, _, mx, ex⟩
    step with read_array v b hb as ⟨y, _, my, ey⟩
    step with read_array v i hi as ⟨z, _, mz, ez⟩
    have put (c : Bool) (h : c = true ↔ OnLine (toVectors v) a.val b.val i.val) : (do
        let a1 ← Array.update on i c
        ok (cont (it', a1)) : Result (ControlFlow (Span × Std.Array Bool 4#usize) (Std.Array Bool 4#usize))) ⦃ r =>
          ∃ c, (c = true ↔ OnLine (toVectors v) a.val b.val i.val) ∧ r = cont (it', on.set i c) ⦄ := by
      step as ⟨w, ew⟩
      exact ⟨c, h, by rw [ew]⟩
    rcases x with _ | x
    · simp only [bind_tc_ok]
      exact put false (by simp [OnLine, toVectors, ex])
    rcases y with _ | y
    · simp only [bind_tc_ok]
      exact put false (by simp [OnLine, toVectors, ey])
    rcases z with _ | z
    · simp only [bind_tc_ok]
      exact put false (by simp [OnLine, toVectors, ez])
    simp only [bind_assoc_eq, bind_tc_ok]
    step with on_line_spec a x.deref b y.deref i z.deref ha hb hi (by simpa using hv x mx) (by simpa using hv y my)
      (by simpa using hv z mz) as ⟨c, ec⟩
    exact put c (by rw [ec]; simp [OnLine, toVectors, ex, ey, ez]; exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩)
  · intro it it' x e
    simp [engine.met_loop.body, e]

/-- What fit holds once it has tried the pairs l. -/
def Tried (v : RustVectors) (l : List (ℕ × ℕ)) (r : Option (Std.Array Usize 2#usize × Std.Array Bool 4#usize)) : Prop :=
  r.map (fun p => ((p.1.val[0]!).val, (p.1.val[1]!).val)) =
    l.find? (fun p => 3 ≤ (List.range 4).countP (OnLine (toVectors v) p.1 p.2 ·)) ∧
  ∀ p ∈ r, (p.1.val[0]!).val < (p.1.val[1]!).val ∧ (p.1.val[1]!).val < 4 ∧
    ∀ i < 4, (p.2.val[i]! = true ↔ OnLine (toVectors v) (p.1.val[0]!).val (p.1.val[1]!).val i)
/-- The pairs (a, b) with a < b < k. -/
def partners (a k : ℕ) : List (ℕ × ℕ) := (List.range' (a + 1) (k - (a + 1))).map (a, ·)
theorem fit_row (v : RustVectors) (hv : LowVectors v) (a s : Usize) (ha : a.val < 4) (hs : s.val = a.val + 1) (l found)
    (h : Tried v l found) : engine.fit_loop0_loop0 ⟨s, params.PARTIES⟩ v found a ⦃ r => Tried v (l ++ partners a.val 4) r ⦄ := by
  have h4 := parties
  have big := usize_big
  unfold engine.fit_loop0_loop0
  refine index_loop _ (fun k r => a.val < k ∧ Tried v (l ++ partners a.val k) r) _ _ _ _ (by omega)
    ⟨by omega, by simpa [partners, hs] using h⟩ ?_ ?_
  · rintro b it it' r hb e ⟨lt, t⟩
    rw [h4] at hb
    have next : l ++ partners a.val (b.val + 1) = l ++ partners a.val b.val ++ [(a.val, b.val)] := by
      rw [partners, partners, show b.val + 1 - (a.val + 1) = b.val - (a.val + 1) + 1 by omega, List.range'_concat]
      simp; omega
    simp only [engine.fit_loop0_loop0.body, e, bind_tc_ok]
    rcases r with _ | p
    · simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      step with met_spec v a b ha hb hv as ⟨on, eo⟩
      step with read_array on 0#usize (by simp) as ⟨b0, e0, _⟩
      step as ⟨i0, f0⟩
      step with read_array on 1#usize (by simp) as ⟨b1, e1, _⟩
      step as ⟨i1, f1⟩
      have := b0.toNat_le; have := b1.toNat_le
      step as ⟨s1, g1⟩
      step with read_array on 2#usize (by simp) as ⟨b2, e2, _⟩
      step as ⟨i2, f2⟩
      have := b2.toNat_le
      step as ⟨s2, g2⟩
      step with read_array on 3#usize (by simp) as ⟨b3, e3, _⟩
      step as ⟨i3, f3⟩
      have := b3.toNat_le
      step as ⟨s3, g3⟩
      have count : s3.val = (List.range 4).countP (OnLine (toVectors v) a.val b.val ·) := by
        have d (i : ℕ) (hi : i < 4) : decide (OnLine (toVectors v) a.val b.val i) = on.val[i]! := by
          rw [Bool.eq_iff_iff, decide_eq_true_eq, eo i hi]
        have e0 : b0 = on.val[0]! := e0
        have e1 : b1 = on.val[1]! := e1
        have e2 : b2 = on.val[2]! := e2
        have e3 : b3 = on.val[3]! := e3
        simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.countP_cons, List.countP_nil,
          d 0 (by omega), d 1 (by omega), d 2 (by omega), d 3 (by omega), ← e0, ← e1, ← e2, ← e3]
        rw [g3, g2, g1, f0, f1, f2, f3]
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
      have none' := t.1.symm
      refine choose (fun c => (spec_ok _).2 ⟨_, rfl, by omega, ?_, ?_⟩) fun c => (spec_ok _).2 ⟨_, rfl, by omega, ?_, by simp⟩
      · rw [next, List.find?_append, none', List.find?_singleton, if_pos (by rw [← count]; simpa using c)]; rfl
      · rintro p ⟨⟩
        exact ⟨lt, hb, eo⟩
      · rw [next, List.find?_append, none', List.find?_singleton, if_neg (by rw [← count]; simpa using c)]; rfl
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_, t.2⟩
      rw [next, List.find?_append, ← t.1]; rfl
  · rintro it it' r e ⟨-, t⟩
    simp only [engine.fit_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h4 ▸ t⟩
@[step] theorem fit_spec (v : RustVectors) (hv : LowVectors v) : engine.fit v ⦃ r =>
    r.map (fun p => ((p.1.val[0]!).val, (p.1.val[1]!).val)) = fitted (toVectors v) ∧
    ∀ p ∈ r, (p.1.val[0]!).val < (p.1.val[1]!).val ∧ (p.1.val[1]!).val < 4 ∧
      ∀ i < 4, (p.2.val[i]! = true ↔ OnLine (toVectors v) (p.1.val[0]!).val (p.1.val[1]!).val i) ⦄ := by
  have h4 := parties
  have big := usize_big
  unfold engine.fit engine.fit_loop0
  refine index_loop _ (fun k r => Tried v ((List.range k).flatMap (partners · 4)) r) _ _ _ _ (by simp)
    ⟨by simp, by simp⟩ ?_ ?_
  · intro a it it' r ha e t
    rw [h4] at ha
    simp only [engine.fit_loop0.body, e, bind_tc_ok]
    step as ⟨s, es⟩
    step with fit_row v hv a s ha es _ r t as ⟨r', t'⟩
    exact ⟨_, rfl, by rwa [List.range_succ, List.flatMap_append, List.flatMap_singleton]⟩
  · intro it it' r e t
    simp only [engine.fit_loop0.body, e, bind_tc_ok]
    rw [h4] at t
    exact (spec_ok _).2 ⟨_, rfl, t⟩

end Refine.StatelessKeygen
