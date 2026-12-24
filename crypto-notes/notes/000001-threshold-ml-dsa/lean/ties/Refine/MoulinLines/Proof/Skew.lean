import Refine.MoulinLines.Proof.Correlate
/-! # The product with the skew part of the mixer -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

/-- Entry (i, j) of S, where the mixer is I + S. -/
def skewAt (H i j : ℕ) : Fp := if i = 0 then if j = 0 then 0 else 1 else if j = 0 then -1 else chi (H - 1) (j - i)
theorem mixer_eq {M : Profile} (h : 4 ≤ M.lines) (i j : M.Line) :
    (M.mixer i j : Fp) = (if i = j then 1 else 0) + skewAt M.lines i j := by
  unfold Profile.mixer skewAt chi
  by_cases e : i = j
  · subst e
    split_ifs <;> simp_all [jacobiSym.zero_left (show 1 < M.lines - 1 by omega)]
  · have : i.val ≠ j.val := fun c => e (Fin.ext c)
    split_ifs <;> simp_all
theorem skew_sum {H : ℕ} (h : 4 ≤ H) (f : ℕ → Fp) (i : ℕ) : ∑ j ∈ range H, skewAt H i j * f j = if i = 0 then
    ∑ j ∈ range (H - 1), f (j + 1) else ∑ j ∈ range (H - 1), chi (H - 1) (j - (i - 1 : ℕ)) * f (j + 1) - f 0 := by
  rw [show range H = range (H - 1 + 1) by congr 1; omega, sum_range_succ']
  rcases i with _ | i <;> simp [skewAt, sub_eq_add_neg]

open paley
theorem skew_loop_spec (x : Slice U64) (sums out : alloc.vec.Vec U64) (piece last : Usize) {c N : ℕ} {f g : ℕ → Fp}
    (hx : Fps x.val (last.val + 1) f) (hs : Fps sums.val N g) (ho : Fps out.val (last.val + 1) fun _ => 0) (hc : 0 < c)
    (hp : piece.val = c) (hN : ∀ i < last.val, 2 * c * (i / c) + 2 * c ≤ N) :
    Paley.skew_loop ⟨0#usize, last⟩ x sums piece out ⦃ r => Fps (held r) (last.val + 1) fun i =>
      if i = 0 then ∑ j ∈ range last.val, f (j + 1) else g (2 * c * ((i - 1) / c) + c - 1 + (i - 1) % c) - f 0 ⦄ := by
  unfold Paley.skew_loop
  refine Circ.span_loop _ (fun k (s : alloc.vec.Vec U64) => Fps s.val (last.val + 1) fun i => if i = 0 then
    ∑ j ∈ range k, f (j + 1) else if i ≤ k then g (2 * c * ((i - 1) / c) + c - 1 + (i - 1) % c) - f 0 else 0) _ _ _ _
    (by simp) (ho.congr fun i _ => by simp; omega) ?_ ?_
  · intro i it it' s _ hi e h
    have h1 := hx.1
    have h2 := hs.1
    have h3 := h.1
    have h4 := hN _ hi
    have h5 := Nat.mod_lt i.val hc
    have h6 := sums.property
    have h7 := s.property
    simp only [Paley.skew_loop.body, e, secret_deref, secret_deref_mut, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    step as ⟨i1, hi1⟩
    step as ⟨v, hv⟩
    have fu : Fp1 u (∑ j ∈ range i.val, f (j + 1)) := by simpa [hu] using h.get (i := 0) (by omega)
    have fv : Fp1 v (f (i.val + 1)) := hi1 ▸ hv ▸ hx.get _
    step with Circ.add_spec _ _ _ _ fu fv as ⟨a, ha⟩
    step as ⟨w, back, hw, hback⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have h8 : i2.val * i3.val = 2 * c * (i.val / c) := by rw [hi2, hi3, hp]
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    rw [hp] at hi7
    step as ⟨i8, hi8⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    have fy : Fp1 y (g (2 * c * (i.val / c) + c - 1 + i.val % c)) := by
      rw [show 2 * c * (i.val / c) + c - 1 + i.val % c = i8.val by omega, hy]; exact hs.get _
    have fz : Fp1 z (f 0) := hz ▸ hx.get _
    step with Circ.sub_spec _ _ _ _ fy fz as ⟨b, hb⟩
    step as ⟨i9, hi9⟩
    have h' := h.set 0 ha
    subst hback
    step as ⟨w', back', hw', hback'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback', alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, hi9]
    refine (h'.set _ hb).congr fun k _ => ?_
    by_cases c1 : k = i.val + 1
    · simp [c1]
    by_cases c0 : k = 0
    · simp [c0, sum_range_succ]
    · simp only [if_neg c1, if_neg c0, show k ≤ i.val + 1 ↔ k ≤ i.val by omega]
  · intro it it' s e h
    simp only [Paley.skew_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h.congr fun i hi => if_congr Iff.rfl rfl (if_pos (by omega))⟩

theorem skew_spec (h64 : Words64) {U : Paley} {H n : ℕ} (h : Made U H n) (x : Slice U64) {f : ℕ → Fp} (hx : Fps x.val H f) :
    Paley.skew U x ⦃ r => Fps (held r) H fun i => ∑ j ∈ range H, skewAt H i j * f j ⦄ := by
  have hL : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  have h1 := hx.1
  have h2 := h.order
  have h3 := h.four
  unfold Paley.skew
  step
  step as ⟨s, hs, hs'⟩
  have fs : Fps s.val (H - 1) fun j => f (j + 1) :=
    ⟨by simp [hs, h1], fun i hi => by rw [hs, List.getElem!_drop, add_comm]; exact hx.2 _ (by omega)⟩
  step with correlate_spec h64 h s fs as ⟨g, sums, hg, hg'⟩
  step with length_spec h.tabled as ⟨length, hl⟩
  step as ⟨piece, hpiece⟩
  step with zeros_spec as ⟨v, hv⟩
  simp only [secret_new, bind_tc_ok]
  step as ⟨last, hlast⟩
  obtain rfl : H = last.val + 1 := by omega
  refine spec_mono (skew_loop_spec x sums v piece last hx (hL ▸ hg) (h2 ▸ hv) (Nat.two_pow_pos n) (by omega) fun i hi => ?_)
    fun r hr => Fps.congr hr fun i hi => ?_
  · rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (piece_lt hi)
  · rw [skew_sum h3, ← hL]
    split
    · rfl
    · rw [hg' _ (by omega)]
end Refine.MoulinLines
