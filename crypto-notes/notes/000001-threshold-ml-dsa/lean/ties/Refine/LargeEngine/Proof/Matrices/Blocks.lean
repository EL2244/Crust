import Refine.LargeEngine.Proof.Matrices.Plain
/-! Blocks of words in a product with a matrix. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Apply
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
variable {ρ : Ring} {ty : UScalarTy}

theorem inside_iff {n a b r r' j : ℕ} (hb : b ≤ n) (hj : j < n) :
    r * n + a ≤ r' * n + j ∧ r' * n + j < r * n + b ↔ r' = r ∧ a ≤ j ∧ j < b := by
  rcases lt_trichotomy r' r with u | rfl | u
  · have := succ_mul_le (n := n) u; omega
  · omega
  · have := succ_mul_le (n := n) u; omega
theorem setSlice_twice {α : Type} (l s : List α) {a : ℕ} (h : a + s.length ≤ l.length) :
    l.setSlice! a ((l.drop a).setSlice! 0 s) = l.setSlice! a s := by
  have e : ((l.drop a).setSlice! 0 s).length = l.length - a := by simp
  rw [setSlice_eq l _ (by omega), e, List.drop_of_length_le (l := l) (i := a + _) (by omega), setSlice_eq (l.drop a) s (by simp; omega), setSlice_eq l s h]
  simp

/-- Rows of w words, whose lanes are T where the work is done and U where it is not. -/
structure Mid (ρ : Ring) (rows w : ℕ) (T U : ℕ → ℕ → ZMod (size ρ)) (done : ℕ → ℕ → Prop) (v : List (UScalar ty)) : Prop where
  length : v.length = rows * w
  reduced : Reduced ρ v
  new : ∀ r < rows, ∀ j < per ρ * w, done r j → see ρ v (r * (per ρ * w) + j) = T r j
  old : ∀ r < rows, ∀ j < per ρ * w, ¬ done r j → see ρ v (r * (per ρ * w) + j) = U r j
variable {rows w : ℕ} {T U : ℕ → ℕ → ZMod (size ρ)} {done done' : ℕ → ℕ → Prop} {v s : List (UScalar ty)}
theorem Mid.congr (h : Mid ρ rows w T U done v) (e : ∀ r < rows, ∀ j < per ρ * w, done' r j ↔ done r j) : Mid ρ rows w T U done' v :=
  ⟨h.length, h.reduced, fun r u j k d => h.new r u j k ((e r u j k).1 d), fun r u j k d => h.old r u j k fun d' => d ((e r u j k).2 d')⟩
theorem Mid.put (h : Mid ρ rows w T U done v) {r a : ℕ} (hr : r < rows) (ha : a + s.length ≤ w) (hs : Reduced ρ s)
    (e : ∀ i < per ρ * s.length, see ρ s i = T r (per ρ * a + i)) : Mid ρ rows w T U
      (fun r' j => done r' j ∨ r' = r ∧ per ρ * a ≤ j ∧ j < per ρ * (a + s.length)) (v.setSlice! (r * w + a) s) := by
  have room : r * w + a + s.length ≤ v.length := by have := succ_mul_le (n := w) hr; rw [h.length]; omega
  have key : ∀ r' j, j < per ρ * w → see ρ (v.setSlice! (r * w + a) s) (r' * (per ρ * w) + j) =
      if r' = r ∧ per ρ * a ≤ j ∧ j < per ρ * (a + s.length) then T r' j else see ρ v (r' * (per ρ * w) + j) := fun r' j hj => by
    rw [see_setSlice _ _ room, Nat.add_assoc, Nat.mul_add, Nat.mul_add _ (r * w), Nat.mul_left_comm (per ρ) r]
    simp only [inside_iff (Nat.mul_le_mul_left (per ρ) ha) hj]
    split
    · obtain ⟨rfl, u, u'⟩ := ‹_ ∧ _›
      rw [Nat.mul_add] at u'
      rw [e _ (by omega)]; congr 1; omega
    · rfl
  refine ⟨by simp [h.length], h.reduced.setSlice hs _, fun r' u j k d => ?_, fun r' u j k d => ?_⟩ <;> rw [key r' j k]
  · split
    · rfl
    · exact h.new r' u j k (d.resolve_right ‹_›)
  · rw [if_neg fun z => d (.inr z), h.old r' u j k fun z => d (.inl z)]
theorem see_read (v : List (UScalar ty)) (r w a len : ℕ) {i : ℕ} (hi : i < per ρ * len) :
    see ρ ((v.drop (r * w + a)).slice 0 len) i = see ρ v (r * (per ρ * w) + (per ρ * a + i)) := by
  rw [see_slice, if_pos (by simpa), see_drop]; congr 1; ring

/-- The first len words of each plane go to the blocks. -/
theorem cut_spec (inst : core.marker.Copy (UScalar ty)) (blocks x : Slice (UScalar ty)) (size w len : Usize) (cols : ℕ)
    (h0 : 0 < size.val) (hl : len.val ≤ size.val) (hb : blocks.val.length = cols * size.val) (hr : Reduced ρ blocks.val)
    (hx : Reduced ρ x.val) (room : ∀ c < cols, c * w.val + len.val ≤ x.val.length) : base.cut inst blocks size x w len ⦃ r =>
      r.val.length = cols * size.val ∧ Reduced ρ r.val ∧ ∀ c < cols, ∀ i < per ρ * len.val,
        see ρ r.val (c * (per ρ * size.val) + i) = see ρ x.val (c * (per ρ * w.val) + i) ⦄ := by
  have := blocks.property
  have := x.property
  unfold base.cut base.cut_loop
  step as ⟨n, hn⟩
  replace hn : n.val = cols := by rw [hn, Slice.len_val, Slice.length, hb, Nat.mul_div_cancel _ h0]
  refine index_loop _ (fun k (s : Slice (UScalar ty)) => Mid ρ cols size.val (fun c i => see ρ x.val (c * (per ρ * w.val) + i))
    (fun c i => see ρ blocks.val (c * (per ρ * size.val) + i)) (fun c i => c < k ∧ i < per ρ * len.val) s.val) _ _ _ _ (by simp)
    ⟨hb, hr, fun _ _ _ _ d => absurd d.1 (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩ (fun c it it' s hc e hs => ?_) fun it it' s e hs => ?_
  · rw [hn] at hc
    have := succ_mul_le (n := size.val) hc
    have := room _ hc
    have := hs.length
    simp only [base.cut_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨t, back, ht, ht', hb⟩
    step as ⟨a, ha⟩
    step as ⟨s1, h1, h1'⟩
    have : len.val ≤ s1.length := by rw [h1', Slice.length]; omega
    step as ⟨s2, h2, h2'⟩
    have : t.length = s2.length := by omega
    step as ⟨s3, h3⟩
    have l : s2.val.length = len.val := h2'
    refine ⟨_, rfl, ?_⟩
    rw [hb, h3, Slice.setSlice!_val, hi, ← Nat.add_zero (c.val * size.val)]
    refine (hs.put hc (by omega) (by rw [h2, h1]; exact (hx.drop _).slice _ _) fun z hz => ?_).congr fun r _ z _ => by
      rw [l]; simp only [Nat.mul_zero, Nat.zero_add]; omega
    rw [h2, h1, ha, ← Nat.add_zero (c.val * w.val), see_read _ _ _ _ _ (l ▸ hz)]
  · simp only [base.cut_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hs.length, hs.reduced, fun c u i k => hs.new c u i (k.trans_le (Nat.mul_le_mul_left _ hl)) ⟨hn ▸ u, k⟩⟩

end Refine.LargeEngine.Proof.Apply
