import Refine.LargeEngine.Statement.Readings
import Rust.Std.Spec
/-! # Loops that write one place in each turn -/
namespace Refine.LargeEngine.Proof.Turns
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ControlFlow

variable {T : Type} [Inhabited T]
theorem get_set (l : List T) (k : ℕ) (v : T) (hk : k < l.length) (j : ℕ) : (l.set k v)[j]! = if j = k then v else l[j]! := by
  split
  · rename_i c; subst c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hk]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem slice_at (a : Slice T) (i : Usize) (h : i.val < a.val.length) : Slice.index_usize a i ⦃ r => r = a.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec a i h) fun _ e => by rw [e, getElem!_pos]
theorem array_at {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) : Array.index_usize a i ⦃ r => r = a.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using h)) fun _ e => by rw [e, getElem!_pos]
omit [Inhabited T] in
theorem slice_put (a : Slice T) (i : Usize) (v : T) (h : i.val < a.val.length) : Slice.update a i v ⦃ r => r.val = a.val.set i.val v ⦄ :=
  spec_mono (Slice.update_spec a i v h) fun _ e => by rw [e]; simp
omit [Inhabited T] in
theorem array_put {N : Usize} (a : Array T N) (i : Usize) (v : T) (h : i.val < N.val) :
    Array.update a i v ⦃ r => r.val = a.val.set i.val v ⦄ :=
  spec_mono (Array.update_spec a i v (by simpa using h)) fun _ e => by rw [e]; simp
theorem nats_getD {ty : UScalarTy} (l : List (UScalar ty)) (i : ℕ) : (nats l).getD i 0 = (l[i]!).val := by
  by_cases h : i < l.length <;> simp [nats, h]

/-- Turn i writes place o + i of a slice. -/
theorem slice_loop (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T))) (P : ℕ → T → Prop) (o : ℕ) (n : Usize)
    (s : Slice T) (hn : o + n.val ≤ s.val.length)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = s.val.length →
      x.val[o + i.val]! = s.val[o + i.val]! → body (it, x) ⦃ r => ∃ y v, r = cont (it', y) ∧ y.val = x.val.set (o + i.val) v ∧ P i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => r.val.length = s.val.length ∧ (∀ j < n.val, P j r.val[o + j]!) ∧
      ∀ j, j < o ∨ o + n.val ≤ j → r.val[j]! = s.val[j]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = s.val.length ∧ (∀ j < k, P j x.val[o + j]!) ∧
    ∀ j, j < o ∨ o + k ≤ j → x.val[j]! = s.val[j]!) _ _ n s (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' x hi e h0 (h2 _ (by omega))) ?_
    rintro _ ⟨y, v, rfl, hy, hv⟩
    refine ⟨_, rfl, by simp [hy, h0], fun j hj => ?_, fun j hj => ?_⟩
    · rw [hy, get_set _ _ _ (by omega)]
      split
      · rwa [show j = i.val by omega]
      · exact h1 j (by omega)
    · rw [hy, get_set _ _ _ (by omega), if_neg (by omega)]; exact h2 j (by omega)
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ h' => ⟨x, h', h⟩

/-- Turn i writes the places i and n + i of a slice. -/
theorem halves_loop (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T))) (P Q : ℕ → T → Prop) (n : Usize)
    (s : Slice T) (hn : s.val.length = 2 * n.val)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = s.val.length →
      x.val[i.val]! = s.val[i.val]! → x.val[n.val + i.val]! = s.val[n.val + i.val]! →
      body (it, x) ⦃ r => ∃ y v w, r = cont (it', y) ∧ y.val = (x.val.set i.val v).set (n.val + i.val) w ∧ P i.val v ∧ Q i.val w ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => r.val.length = s.val.length ∧ ∀ j < n.val, P j r.val[j]! ∧ Q j r.val[n.val + j]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = s.val.length ∧ (∀ j < k, P j x.val[j]! ∧ Q j x.val[n.val + j]!) ∧
    ∀ j, k ≤ j → j < n.val → x.val[j]! = s.val[j]! ∧ x.val[n.val + j]! = s.val[n.val + j]!) _ _ n s (by simp)
    ⟨rfl, by simp, fun _ _ _ => ⟨rfl, rfl⟩⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' x hi e h0 (h2 _ le_rfl hi).1 (h2 _ le_rfl hi).2) ?_
    rintro _ ⟨y, v, w, rfl, hy, hv, hw⟩
    have g : ∀ j, y.val[j]! = if j = n.val + i.val then w else if j = i.val then v else x.val[j]! := fun j => by
      rw [hy, get_set _ _ _ (by simp; omega), get_set _ _ _ (by omega)]
    refine ⟨_, rfl, by simp [hy, h0], fun j hj => ?_, fun j hj hj' => ?_⟩
    · rw [g, g]
      by_cases c : j = i.val
      · rw [if_neg (by omega), if_pos c, if_pos (by omega), c]; exact ⟨hv, hw⟩
      · rw [if_neg (by omega), if_neg c, if_neg (by omega), if_neg (by omega)]; exact h1 j (by omega)
    · rw [g, g, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact h2 j (by omega) hj'
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ h' => ⟨x, h', h.1, h.2.1⟩

/-- Turn i writes place i of two arrays. -/
theorem pair_loop {N : Usize} (body : Span × Array T N × Array T N → Result (ControlFlow (Span × Array T N × Array T N) (Array T N × Array T N)))
    (P Q : ℕ → T → Prop) (a b : Array T N)
    (hs : ∀ (i : Usize) it it' (x y : Array T N), i.val < N.val → nextOf it = ok (some i, it') → x.val[i.val]! = a.val[i.val]! →
      y.val[i.val]! = b.val[i.val]! → body (it, x, y) ⦃ r => ∃ (x' y' : Array T N) (v w : T), r = cont (it', x', y') ∧
        x'.val = x.val.set i.val v ∧ y'.val = y.val.set i.val w ∧ P i.val v ∧ Q i.val w ⦄)
    (hd : ∀ it it' x y, nextOf it = ok (none, it') → body (it, x, y) ⦃ r => r = done (x, y) ⦄) :
    loop body (⟨0#usize, N⟩, a, b) ⦃ r => ∀ j < N.val, P j r.1.val[j]! ∧ Q j r.2.val[j]! ⦄ := by
  refine index_loop body (fun k x => (∀ j < k, P j x.1.val[j]! ∧ Q j x.2.val[j]!) ∧
    ∀ j, k ≤ j → x.1.val[j]! = a.val[j]! ∧ x.2.val[j]! = b.val[j]!) _ _ N (a, b) (by simp) ⟨by simp, fun _ _ => ⟨rfl, rfl⟩⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' x y hi e (h2 _ le_rfl).1 (h2 _ le_rfl).2) ?_
    rintro _ ⟨x', y', v, w, rfl, hx, hy, hv, hw⟩
    have lx : i.val < x.val.length := by rw [x.property]; exact hi
    have ly : i.val < y.val.length := by rw [y.property]; exact hi
    refine ⟨_, rfl, fun j hj => ?_, fun j hj => ?_⟩ <;> dsimp only <;> rw [hx, hy, get_set _ _ _ lx, get_set _ _ _ ly]
    · by_cases c : j = i.val
      · rw [if_pos c, if_pos c, c]; exact ⟨hv, hw⟩
      · rw [if_neg c, if_neg c]; exact h1 j (by omega)
    · rw [if_neg (by omega), if_neg (by omega)]; exact h2 j (by omega)
  · rintro it it' ⟨x, y⟩ e h
    exact spec_mono (hd it it' x y e) fun _ h' => ⟨_, h', h.1⟩

omit [Inhabited T] in
/-- The blocks of N items of a slice. -/
theorem chunks (N : Usize) (hN : 0 < N.val) (s : Slice T) (cols : ℕ) (h : s.val.length = cols * N.val) :
    ∃ c r, core.slice.Slice.as_chunks N s = ok (c, r) ∧ c.val.length = cols ∧
      ∀ k (hk : k < c.val.length), (c.val[k]).val = (s.val.drop (N.val * k)).take N.val := by
  obtain ⟨c, r, e, hc⟩ := as_chunks_spec N hN s
  rw [h, Nat.mul_div_cancel _ hN] at hc
  have hl : c.val.length = cols := by simpa using congrArg List.length hc
  refine ⟨c, r, e, hl, fun k hk => ?_⟩
  have := congrArg (·[k]?) hc
  simpa [List.getElem?_eq_getElem hk, hl ▸ hk] using this
theorem chunk_get (l : List T) (a n j : ℕ) (h : j < n) : ((l.drop a).take n)[j]! = l[a + j]! := by
  simp [List.getElem!_eq_getElem?_getD, h]

end Refine.LargeEngine.Proof.Turns
