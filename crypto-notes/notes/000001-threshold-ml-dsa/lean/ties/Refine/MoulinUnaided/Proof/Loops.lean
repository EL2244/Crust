import Refine.MoulinUnaided.Proof.Read
/-! # Loops that sum and loops that fill a vector -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_core Finset

/-- A loop over o..o + m that adds g k to its state at the turn o + k. -/
theorem sum_loop {σ M : Type} [AddCommMonoid M] (R : σ → M → Prop) {m : ℕ} (g : Fin m → M)
    (body : Span × σ → Result (ControlFlow (Span × σ) σ)) {a b : Usize} {o : ℕ} (ha : a.val = o) (hb : b.val = o + m)
    {s : σ} {y : M} (h0 : R s y)
    (hs : ∀ (i : Usize) (k : Fin m) it it' s y, i.val = o + k → nextOf it = ok (some i, it') → R s y →
      body (it, s) ⦃ t => ∃ s', t = cont (it', s') ∧ R s' (y + g k) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨a, b⟩, s) ⦃ s' => R s' (y + ∑ k, g k) ⦄ := by
  refine index_loop body (fun i s => o ≤ i ∧ R s (y + ∑ k ∈ range (i - o), if h : k < m then g ⟨k, h⟩ else 0))
    _ a b s (by omega) ⟨ha.ge, by simpa [ha] using h0⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hk : i.val - o < m := by omega
    refine spec_mono (hs i ⟨_, hk⟩ it it' s _ (by dsimp only; omega) e h2) ?_
    rintro _ ⟨s', rfl, h⟩
    refine ⟨s', rfl, by omega, ?_⟩
    rwa [show i.val + 1 - o = i.val - o + 1 by omega, sum_range_succ, dif_pos hk, ← add_assoc]
  · rintro it it' s e ⟨-, h⟩
    rw [hd it it' s e]
    refine (spec_ok _).2 ⟨s, rfl, ?_⟩
    rw [hb, Nat.add_sub_cancel_left, sum_range] at h
    simpa using h

/-- A loop over 0..n whose turn k brings c more places of a list into relation with x. -/
theorem fill_upto {α β σ : Type} [Inhabited α] (R : α → β → Prop) (val : σ → List α) (c : ℕ) {m : ℕ} (x : Fin m → β)
    (body : Span × σ → Result (ControlFlow (Span × σ) σ)) {b : Usize} {n : ℕ} (hb : b.val = n) {s : σ} (h0 : val s = [])
    (hs : ∀ (i : Usize) it it' s, i.val < n → nextOf it = ok (some i, it') → Upto R (c * i.val) (val s) x →
      body (it, s) ⦃ t => ∃ s', t = cont (it', s') ∧ Upto R (c * i.val + c) (val s') x ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, b⟩, s) ⦃ s' => Upto R (c * n) (val s') x ⦄ := by
  refine index_loop body (fun i s => Upto R (c * i) (val s) x) _ _ b s (by simp) (by simpa [h0] using Upto.nil) ?_ ?_
  · intro i it it' s hi e h
    exact hs i it it' s (hb ▸ hi) e h
  · intro it it' s e h
    rw [hd it it' s e]
    exact (spec_ok _).2 ⟨s, rfl, hb ▸ h⟩
/-- A loop over 0..n that pushes one value a turn. -/
theorem push_loop {α β σ : Type} [Inhabited α] (R : α → β → Prop) (val : σ → List α) {n : ℕ} (x : Fin n → β)
    (body : Span × σ → Result (ControlFlow (Span × σ) σ)) {b : Usize} (hb : b.val = n) {s : σ} (h0 : val s = [])
    (hs : ∀ (i : Usize) it it' s (hi : i.val < n), nextOf it = ok (some i, it') → (val s).length = i.val →
      body (it, s) ⦃ t => ∃ s' a, t = cont (it', s') ∧ val s' = val s ++ [a] ∧ R a (x ⟨i, hi⟩) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, b⟩, s) ⦃ s' => Upto R n (val s') x ⦄ := by
  refine spec_mono (fill_upto R val 1 x body hb h0 (fun i it it' s hi e h => ?_) hd) fun _ h => by simpa using h
  rw [one_mul] at h ⊢
  refine spec_mono (hs i it it' s hi e h.1) ?_
  rintro _ ⟨s', a, rfl, h1, h2⟩
  exact ⟨s', rfl, h1 ▸ h.push hi h2⟩

theorem Upto.append {α β : Type} [Inhabited α] {R : α → β → Prop} {n k c : ℕ} {l l' : List α} {x : Fin n → β}
    (h : Upto R k l x) (hl : l'.length = c) (h' : ∀ (j : ℕ) (_ : j < c) (hk : k + j < n), R l'[j]! (x ⟨k + j, hk⟩)) :
    Upto R (k + c) (l ++ l') x := by
  refine ⟨by simp [h.1, hl], fun j hj => ?_⟩
  by_cases e : j.val < k
  · have h1 : j.val < l.length := h.1 ▸ e
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left h1, ← getElem!_pos l j.val h1]
    exact h.2 j e
  · have h1 : l.length ≤ j.val := by rw [h.1]; omega
    have h2 : j.val - l.length < l'.length := by rw [h.1, hl]; omega
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right h1, ← getElem!_pos l' _ h2, h.1]
    have := h' (j.val - k) (by omega) (by have := j.isLt; omega)
    rwa [show (⟨k + (j.val - k), _⟩ : Fin n) = j from Fin.ext (by dsimp only; omega)] at this

/-- The ends r w and (r + 1) w of row r. -/
theorem row_ends {β : Type} {r W : Usize} {n w : ℕ} (hr : r.val < n) (hW : W.val = w) (hn : n ≤ Usize.max)
    (hnw : n * w ≤ Usize.max) {k : Usize → Usize → Result β} {post : β → Prop}
    (h : ∀ a b : Usize, a.val = r.val * w → b.val = r.val * w + w → k a b ⦃ post ⦄) :
    (do let a ← r * W; let i ← r + 1#usize; let b ← i * W; k a b) ⦃ post ⦄ := by
  have b2 : (r.val + 1) * w ≤ n * w := Nat.mul_le_mul_right w hr
  have b1 : r.val * w ≤ (r.val + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ _)
  refine spec_bind (Usize.mul_spec (by rw [hW]; omega)) fun a ha => ?_
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i hi => ?_
  have hi' : i.val = r.val + 1 := by simpa using hi
  refine spec_bind (Usize.mul_spec (by rw [hW, hi']; omega)) fun b hb => ?_
  exact h a b (by rw [ha, hW]) (by rw [hb, hi', hW]; ring)
theorem flat_eq {α : Type} {n w : ℕ} (f : Fin n → Fin w → α) {i : ℕ} (hi : i < n * w) (r : Fin n) (k : Fin w)
    (h : i = r.val * w + k.val) : flat f ⟨i, hi⟩ = f r k := by
  subst h; exact flat_at f r.isLt k.isLt hi
end Refine.MoulinUnaided
