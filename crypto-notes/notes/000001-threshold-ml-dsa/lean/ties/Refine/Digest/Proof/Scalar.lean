import Refine.Digest.Statement
import Rust.Std.Spec

/-! # Arithmetic modulo P on words, and loops entry by entry -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest

theorem P_val : P = 69201603452929 := by norm_num [P]

@[step] theorem P_spec : ring.P ⦃ r => r.val = P ⦄ := by
  unfold ring.P
  step as ⟨r, er⟩
  rw [er, P_val]

theorem cast_add_P (a : ℕ) : ((a + P : ℕ) : ZMod P) = a := by simp

@[step] theorem add_spec (a b : U64) (ha : a.val < P) (hb : b.val < P) :
    ring.add a b ⦃ r => r.val < P ∧ (r.val : ZMod P) = a.val + b.val ⦄ := by
  unfold ring.add
  have hP := P_val
  step as ⟨s, es⟩
  step as ⟨p, ep⟩
  split_ifs with c
  · step as ⟨p', ep'⟩
    step as ⟨r, er⟩
    refine ⟨by scalar_tac, ?_⟩
    rw [← Nat.cast_add, show a.val + b.val = r.val + P by scalar_tac, cast_add_P]
  · simp only [spec_ok]
    exact ⟨by scalar_tac, by rw [es, Nat.cast_add]⟩

@[step] theorem sub_spec (a b : U64) (ha : a.val < P) (hb : b.val < P) :
    ring.sub a b ⦃ r => r.val < P ∧ (r.val : ZMod P) = a.val - b.val ⦄ := by
  unfold ring.sub
  have hP := P_val
  split_ifs with c
  · step as ⟨r, er⟩
    refine ⟨by scalar_tac, ?_⟩
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, show r.val + b.val = a.val by scalar_tac]
  · step as ⟨p, ep⟩
    step as ⟨s, es⟩
    step as ⟨r, er⟩
    refine ⟨by scalar_tac, ?_⟩
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, show r.val + b.val = a.val + P by scalar_tac, cast_add_P]

/-- Barrett's estimate of x / P is short by at most 2. -/
theorem barrett (x : ℕ) (hx : x < 2 ^ 92) :
    x / 2 ^ 45 * 71555569669851 / 2 ^ 47 * 69201603452929 ≤ x ∧
      x < x / 2 ^ 45 * 71555569669851 / 2 ^ 47 * 69201603452929 + 3 * 69201603452929 := by
  omega

@[step] theorem mul_spec (a b : U64) (ha : a.val < P) (hb : b.val < P) :
    ring.mul a b ⦃ r => r.val < P ∧ (r.val : ZMod P) = a.val * b.val ⦄ := by
  unfold ring.mul
  have hP := P_val
  have hx : a.val * b.val < 2 ^ 92 :=
    calc a.val * b.val < 2 ^ 46 * 2 ^ 46 := Nat.mul_lt_mul'' (by omega) (by omega)
      _ = 2 ^ 92 := by norm_num
  obtain ⟨lo, hi⟩ := barrett _ hx
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  have vi : i.val = a.val := by rw [ei]; simp
  have vi1 : i1.val = b.val := by rw [ei1]; simp
  have : i.val * i1.val ≤ U128.max := by rw [vi, vi1, U128.max_eq]; omega
  step with U128.mul_spec as ⟨x, ex⟩
  rw [vi, vi1] at ex
  rw [← ex] at hx lo hi
  step as ⟨i2, e2⟩
  rw [Nat.shiftRight_eq_div_pow] at e2
  step as ⟨i3, e3⟩
  have v3 : i3.val = x.val / 2 ^ 45 := by
    rw [e3, UScalar.cast_val_eq, e2]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨i4, e4⟩
  have v4 : i4.val = x.val / 2 ^ 45 := by rw [e4, ← v3]; simp
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  rw [Nat.shiftRight_eq_div_pow, e5, v4] at e6
  step as ⟨t, et⟩
  have vt : t.val = x.val / 2 ^ 45 * 71555569669851 / 2 ^ 47 := by
    rw [et, UScalar.cast_val_eq, e6]; exact Nat.mod_eq_of_lt (by simp; omega)
  rw [← vt] at lo hi
  step as ⟨i7, e7⟩
  have v7 : i7.val = t.val := by rw [e7]; simp
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  have v9 : i9.val = 69201603452929 := by rw [e9, ← hP, ← e8]; simp
  have : i7.val * i9.val ≤ U128.max := by rw [v7, v9, U128.max_eq]; omega
  step with U128.mul_spec as ⟨i10, e10⟩
  rw [v7, v9] at e10
  step as ⟨i11, e11⟩
  step as ⟨r, er⟩
  have vr : r.val = i11.val := by rw [er, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  have key (y k : ℕ) (h : y + k * P = x.val) : (y : ZMod P) = a.val * b.val := by
    rw [← Nat.cast_mul, ← ex, ← h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  step as ⟨p, ep⟩
  split_ifs with c
  · step as ⟨p1, ep1⟩
    step as ⟨r1, er1⟩
    step as ⟨p2, ep2⟩
    split_ifs with c'
    · step as ⟨p3, ep3⟩
      step as ⟨r2, er2⟩
      exact ⟨by scalar_tac, key _ (t.val + 2) (by rw [hP]; scalar_tac)⟩
    · simp only [spec_ok]
      exact ⟨by scalar_tac, key _ (t.val + 1) (by rw [hP]; scalar_tac)⟩
  · simp only [bind_tc_ok]
    step as ⟨p2, ep2⟩
    rw [if_neg (by scalar_tac)]
    simp only [spec_ok]
    exact ⟨by scalar_tac, key _ t.val (by rw [hP]; scalar_tac)⟩

/-- Entry x of an array, modulo P. -/
def fv (w : Words256) (x : ℕ) : ZMod P := (w.val[x]!.val : ℕ)
theorem number_lt (t : Row) : t.number < 18 := by revert t; decide

theorem poly_apply (w : Words256) (u : Fin 256) : poly w u = fv w u := rfl

theorem reduced_iff (w : Words256) : Reduced w ↔ ∀ j < 256, w.val[j]!.val < P := by
  have hl : w.val.length = 256 := w.property
  refine ⟨fun h j hj => ?_, fun h x hx => ?_⟩
  · rw [getElem!_pos _ _ (by omega)]; exact h _ (List.getElem_mem _)
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := h j (by omega)
    rwa [getElem!_pos w.val j hj] at this
theorem Reduced.at {w : Words256} (h : Reduced w) {j : ℕ} (hj : j < 256) : w.val[j]!.val < P := (reduced_iff w).1 h j hj

/-- A read of place i. -/
theorem read_spec {T : Type} [Inhabited T] {N : Usize} (w : Array T N) (i : Usize) (h : i.val < N.val) :
    w.index_usize i ⦃ x => x = w.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]
theorem set_get {T : Type} [Inhabited T] {N : Usize} (w : Array T N) (i : Usize) (v : T) (j : ℕ) (h : i.val < N.val) :
    (w.set i v).val[j]! = if j = i.val then v else w.val[j]! := by
  have : w.val.length = N.val := w.property
  simp only [Array.set_val_eq]
  split_ifs with c
  · subst c; simp_lists
  · simp_lists
theorem Reduced.set {w : Words256} (h : Reduced w) (i : Usize) (v : U64) (hi : i.val < 256) (hv : v.val < P) :
    Reduced (w.set i v) :=
  (reduced_iff _).2 fun j hj => by rw [set_get w i v j hi]; split_ifs; exacts [hv, h.at hj]
theorem fv_set (w : Words256) (i : Usize) (v : U64) (j : ℕ) (h : i.val < 256) :
    fv (w.set i v) j = if j = i.val then (v.val : ZMod P) else fv w j := by
  unfold fv; rw [set_get w i v j h]; split_ifs <;> rfl

/-- A loop that writes at each place j a residue of g j, and reads the array at j alone. -/
theorem entry_loop (body : Rust.Span × Words256 → Result (ControlFlow (Rust.Span × Words256) Words256)) (s : Words256)
    (g : ℕ → ZMod P)
    (hs : ∀ (i : Usize) it it' (x : Words256), i.val < 256 → Rust.nextOf it = .ok (some i, it') →
      x.val[i.val]! = s.val[i.val]! →
      body (it, x) ⦃ r => ∃ v : U64, (v.val < P ∧ (v.val : ZMod P) = g i.val) ∧ r = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, Rust.nextOf it = .ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, 256#usize⟩, s) ⦃ r => Reduced r ∧ ∀ j < 256, fv r j = g j ⦄ := by
  refine spec_mono (Rust.fill_loop body (fun j v => v.val < P ∧ (v.val : ZMod P) = g j) _ _ s (by simp) (by simp)
    (fun i it it' x _ hi e _ h => hs i it it' x hi e (h _ (Or.inr le_rfl))) hd) fun r h => ?_
  exact ⟨(reduced_iff r).2 fun j hj => (h.1 j (by simp) hj).1, fun j hj => (h.1 j (by simp) hj).2⟩

@[step] theorem add_to_spec (s a : Words256) (hs : Reduced s) (ha : Reduced a) :
    ring.add_to s a ⦃ r => Reduced r ∧ poly r = poly s + poly a ⦄ := by
  refine spec_mono (entry_loop _ s (fun j => fv s j + fv a j) (fun i it it' x hi e h => ?_) fun it it' x e => ?_)
    fun r h => ⟨h.1, Poly.ext fun u => h.2 u u.isLt⟩
  · simp only [ring.add_to_loop.body, e, bind_tc_ok]
    step with read_spec as ⟨y, ey⟩
    step with read_spec as ⟨z, ez⟩
    rw [h] at ey
    have := hs.at hi; have := ha.at hi
    step as ⟨v, v0, v1⟩
    step as ⟨w, ew⟩
    exact ⟨v, v0, by rw [v1, ey, ez]; rfl, by rw [ew]⟩
  · simp only [ring.add_to_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl

@[step] theorem take_from_spec (s a : Words256) (hs : Reduced s) (ha : Reduced a) :
    ring.take_from s a ⦃ r => Reduced r ∧ poly r = poly s - poly a ⦄ := by
  refine spec_mono (entry_loop _ s (fun j => fv s j - fv a j) (fun i it it' x hi e h => ?_) fun it it' x e => ?_)
    fun r h => ⟨h.1, Poly.ext fun u => h.2 u u.isLt⟩
  · simp only [ring.take_from_loop.body, e, bind_tc_ok]
    step with read_spec as ⟨y, ey⟩
    step with read_spec as ⟨z, ez⟩
    rw [h] at ey
    have := hs.at hi; have := ha.at hi
    step as ⟨v, v0, v1⟩
    step as ⟨w, ew⟩
    exact ⟨v, v0, by rw [v1, ey, ez]; rfl, by rw [ew]⟩
  · simp only [ring.take_from_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl

theorem add_product_values (s a b : Words256) (hs : Reduced s) (ha : Reduced a) (hb : Reduced b) :
    ring.add_product s a b ⦃ r => Reduced r ∧ ∀ j < 256, fv r j = fv s j + fv a j * fv b j ⦄ := by
  refine entry_loop _ s _ (fun i it it' x hi e h => ?_) fun it it' x e => ?_
  · simp only [ring.add_product_loop.body, e, bind_tc_ok]
    step with read_spec as ⟨y, ey⟩
    step with read_spec as ⟨z, ez⟩
    step with read_spec as ⟨z', ez'⟩
    rw [h] at ey
    have := hs.at hi; have := ha.at hi; have := hb.at hi
    step as ⟨t, t0, t1⟩
    step as ⟨v, v0, v1⟩
    step as ⟨w, ew⟩
    exact ⟨v, v0, by rw [v1, t1, ey, ez, ez']; rfl, by rw [ew]⟩
  · simp only [ring.add_product_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl

theorem scale_values (s : Words256) (hs : Reduced s) :
    ring.intt_loop1 ⟨0#usize, 256#usize⟩ s ⦃ r => Reduced r ∧ ∀ j < 256, fv r j = (68931284689441 : ℕ) * fv s j ⦄ := by
  refine entry_loop _ s _ (fun i it it' x hi e h => ?_) fun it it' x e => ?_
  · simp only [ring.intt_loop1.body, e, bind_tc_ok]
    step with read_spec as ⟨y, ey⟩
    rw [h] at ey
    have := hs.at hi; have := P_val
    step as ⟨v, v0, v1⟩
    step as ⟨w, ew⟩
    exact ⟨v, v0, by rw [v1, ey]; rfl, by rw [ew]⟩
  · simp only [ring.intt_loop1.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl

end Refine.Digest
