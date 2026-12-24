import Refine.MoulinMajorityFull.Proof.KeyOpenTzCols
import Refine.MoulinMajorityFull.Proof.Slots
open Common Moulin
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof

theorem Fps.push {l : List U64} {k : ℕ} {f : ℕ → Fp} (h : Fps l k f) {y : U64} (hy : Fp1 y (f k)) :
    Fps (l ++ [y]) (k + 1) f := by
  refine ⟨by simp [h.1], fun x hx => ?_⟩
  rw [getElem!_pos _ x (by simp [h.1]; omega)]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with lt | rfl
  · rw [List.getElem_append_left (h.1 ▸ lt)]
    exact h.get (h.1 ▸ lt)
  · rw [List.getElem_append_right h.1.le]
    simpa [h.1] using hy

def centredAt (A : Mat) (j : Fin 6) (c : Fin 5) (i : ℕ) : Fp :=
  if h : i < 256 then ((A j c ⟨i, h⟩).valMinAbs : Fp) else 0

theorem column_loop_spec (entry : alloc.vec.Vec I64) {A : Mat} {j : Fin 6} {c : Fin 5}
    (he : IntsAre entry.val fun i : Fin 256 => (A j c i).valMinAbs) (s : alloc.vec.Vec field.Fp) (hs : s.val = []) :
    key.column_loop ⟨0#usize, 256#usize⟩ entry s ⦃ r => Fps r.val 256 (centredAt A j c) ⦄ := by
  have hl : entry.val.length = 256 := by
    have := congrArg List.length he
    rw [ints, List.length_map, List.length_ofFn] at this
    exact this
  unfold key.column_loop
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec field.Fp) => Fps s.val k (centredAt A j c)) _ _ _ _ (by simp)
    (by rw [hs]; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩) ?_ ?_
  · intro i it it' s hi e hs
    have hi' : i.val < 256 := by simpa using hi
    unfold key.column_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    have hxv : x.val = (A j c ⟨i.val, hi'⟩).valMinAbs := by
      have := congrArg (·[i.val]?) he
      simp only [ints, List.getElem?_map, List.getElem?_ofFn, List.getElem?_eq_getElem (hl ▸ hi'), Option.map_some,
        dif_pos hi', Option.some.injEq] at this
      rw [hx, this]
    step as ⟨y, y1⟩
    step as ⟨s', hs'⟩
    refine ⟨s', rfl, ?_⟩
    rw [hs']
    refine hs.push ?_
    rw [hxv] at y1
    rw [centredAt, dif_pos hi']
    exact y1
  · intro it it' s e hs
    unfold key.column_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by simpa using hs⟩

@[step] theorem column_spec {m : fips.Matrix} {rho : Fin 32 → Fin 256} {A : Mat} (h : MatrixIs m rho A)
    (j c : Usize) (j' : Fin 6) (c' : Fin 5) (hj : j.val = j') (hc : c.val = c') :
    key.column m j c ⦃ r => Fps r.val 256 fun k => ntt (fun i : Fin 256 => centredAt A j' c' i) (.ofNat 256 k) ⦄ := by
  unfold key.column
  step with coefficients_spec h j c j' c' hj hc as ⟨e, he⟩
  step with column_loop_spec e he (alloc.vec.Vec.with_capacity field.Fp 256#usize) rfl as ⟨s, hs⟩
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  step with Circ.forward_spec _ (centredAt A j' c') hs as ⟨r, hr⟩
  exact hr

end Refine.MoulinMajorityFull
