import Refine.Yedoma.Statement.Give
import Refine.Yedoma.Proof.Basics
import Rust.Std.Spec
/-! # Lists that a party copies or gathers -/
namespace Refine.Yedoma.Proof.Give
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Sign

theorem get_pos {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h
theorem nats_getD (l : List U32) (i : ℕ) : (nats l).getD i 0 = (l[i]!).val := by
  simp only [nats, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem!_eq_getElem?_getD]
  cases l[i]? <;> rfl
theorem nats_get (l : List U32) (i : ℕ) : (nats l)[i]! = (l[i]!).val := by
  rw [← nats_getD, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
theorem sizes_get (l : List Usize) (i : ℕ) : (nats l)[i]! = (l[i]!).val := by
  simp only [nats, List.getElem?_map, List.getElem!_eq_getElem?_getD]
  cases l[i]? <;> rfl

@[step] theorem unflatten_spec (src : Slice U32) (out : Slice Mldsa.Poly) (h : 256 * out.val.length ≤ src.val.length) :
    give.unflatten src out ⦃ r => r.val.length = out.val.length ∧
      ∀ i < out.val.length, (r.val[i]!).val = (src.val.drop (256 * i)).take 256 ⦄ := by
  unfold give.unflatten give.unflatten_loop
  refine index_loop _ (fun k (x : Slice Mldsa.Poly) => x.val.length = out.val.length ∧
    ∀ i < k, (x.val[i]!).val = (src.val.drop (256 * i)).take 256) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨hl, hx⟩
    have hi : i.val < out.val.length := by simpa using hi
    have := src.property
    simp only [give.unflatten_loop.body, e, bind_tc_ok]
    step*
    · have := a.property; scalar_tac
    · have hs : s2.val.length = 256 := by rw [s2_post]; scalar_tac
      refine ⟨_, rfl, by simp [*], fun j hj => ?_⟩
      subst index_mut_back_post to_slice_mut_back_post s2_post
      by_cases c : j = i.val
      · subst c
        simp only [Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (show i.val < x.val.length by omega),
          Option.getD_some]
        rw [Array.from_slice_val _ _ (by simpa using hs), s1_post, List.slice, i1_post, i3_post, i2_post]
        congr 1; omega
      · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using hx j (by omega)
  · rintro it it' x e ⟨hl, hx⟩
    simp only [give.unflatten_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl, by simpa using hx⟩

/-- A loop that pushes g i at turn i. -/
theorem push_loop (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) (alloc.vec.Vec U32))) (g : ℕ → ℕ)
    (a b : Usize) (s : alloc.vec.Vec U32) (hab : a.val ≤ b.val) (h0 : s.val = [])
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec U32), a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      x.val.length < Usize.max → body (it, x) ⦃ r => ∃ x' v, r = cont (it', x') ∧ x'.val = x.val ++ [v] ∧ v.val = g i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => nats r.val = (List.range' a.val (b.val - a.val)).map g ⦄ := by
  refine index_loop body (fun k x => a.val ≤ k ∧ nats x.val = (List.range' a.val (k - a.val)).map g) _ a b s hab
    ⟨le_rfl, by simp [h0, nats]⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hl : x.val.length = i.val - a.val := by simpa [nats] using congrArg List.length h2
    refine spec_mono (hs i it it' x h1 hi e (by scalar_tac)) ?_
    rintro _ ⟨x', v, rfl, e1, e2⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.range'_concat, List.map_append, ← h2, e1]
    simp [nats, e2, show a.val + (i.val - a.val) = i.val by omega]
  · rintro it it' x e ⟨-, h2⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h2⟩

theorem gather_spec (values : Slice U32) (places : Slice Usize) (first n : Usize) (h : first.val + n.val ≤ places.val.length)
    (hp : ∀ i ∈ nats places.val, i < values.val.length) :
    give.gather values places first n ⦃ r => nats r.val = (((nats places.val).drop first.val).take n.val).map ((nats values.val)[·]!) ⦄ := by
  unfold give.gather give.gather_loop
  have := places.property
  step as ⟨e, he⟩
  refine spec_mono (push_loop _ (fun k => (nats values.val)[(nats places.val)[k]!]!) _ _ _ (by omega) rfl ?_ ?_) fun r hr => ?_
  · intro i it it' x h1 h2 e hx
    have hi : i.val < places.val.length := by omega
    have := hp (places.val[i.val]).val (by simp only [nats, List.mem_map]; exact ⟨_, List.getElem_mem hi, rfl⟩)
    simp only [give.gather_loop.body, e, bind_tc_ok]
    step*
    exact ⟨_, _, rfl, by assumption, by rw [nats_get, sizes_get, get_pos hi, get_pos this]; simp [i1_post, i_post]⟩
  · intro it it' x e
    simp [give.gather_loop.body, e]
  · rw [hr, he]
    apply List.ext_getElem (by simp [nats]; omega)
    intro k h1 h2
    have : first.val + k < places.val.length := by simp at h1; omega
    simp [nats, this]

theorem flat_index {α : Type} {β : Type} [Inhabited β] (l : List β) (size : ℕ) (g : β → ℕ → α) :
    l.flatMap (fun j => (List.range size).map (g j)) = (List.range' 0 (size * l.length)).map fun k => g l[k / size]! (k % size) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.flatMap_append, ih, List.length_append, List.length_singleton, Nat.mul_succ, ← List.range'_append_1, List.map_append]
    congr 1
    · refine List.map_congr_left fun k hk => ?_
      have hk : k < size * l.length := by simpa using hk
      have : k / size < l.length := Nat.div_lt_of_lt_mul hk
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left this]
    · apply List.ext_getElem (by simp)
      intro k h1 h2
      have hk : k < size := by simpa using h1
      simp [Nat.mul_add_div (show 0 < size by omega), Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]

theorem inner_spec (b : Slice U32) (held : Slice Usize) (size : Usize) {n : ℕ} (hb : b.val.length = n * size.val) (h0 : 0 < size.val)
    (hh : ∀ j ∈ nats held.val, j < n) (hl : held.val.length ≤ n) :
    give.inner b held size ⦃ r => nats r.val = (nats held.val).flatMap fun j => ((nats b.val).drop (size.val * j)).take size.val ⦄ := by
  unfold give.inner give.inner_loop
  have := b.property
  have hm : size.val * held.val.length ≤ n * size.val := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hl
  have key : ∀ j < n, size.val * j + size.val ≤ n * size.val := fun j hj => by
    rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hj
  step as ⟨i1, h1⟩
  step as ⟨i3, h3⟩
  refine spec_mono (push_loop _ (fun k => (nats b.val)[size.val * (nats held.val)[k / size.val]! + k % size.val]!) _ _ _ (by simp) rfl ?_ ?_)
    fun r hr => ?_
  · intro i it it' x _ h2 e hx
    have hi : i.val / size.val < held.val.length := Nat.div_lt_of_lt_mul (by simpa [h3] using h2)
    have := key _ (hh (held.val[i.val / size.val]).val (by simp only [nats, List.mem_map]; exact ⟨_, List.getElem_mem hi, rfl⟩))
    have := Nat.mod_lt i.val h0
    simp only [give.inner_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    simp only [hj] at hj1
    step as ⟨j2, hj2⟩
    step as ⟨j3, hj3⟩
    step as ⟨j4, hj4⟩
    have : j4.val < b.val.length := by rw [hj4, hj2, hj1]; omega
    step*
    exact ⟨_, _, rfl, by assumption, by
      rw [nats_get, sizes_get, get_pos hi, ← hj1, ← hj2, ← hj3, ← hj4, get_pos this, i5_post]⟩
  · intro it it' x e
    simp [give.inner_loop.body, e]
  · rw [hr, h3, show held.len.val = (nats held.val).length by simp [nats],
      show (0#usize).val = 0 from rfl, Nat.sub_zero, ← flat_index (nats held.val) size.val fun j k => (nats b.val)[size.val * j + k]!]
    refine List.flatMap_congr fun j hj => ?_
    have := key j (hh j hj)
    apply List.ext_getElem (by simp [nats]; omega)
    intro k h1 h2
    have : size.val * j + k < b.val.length := by simp at h1; omega
    simp [nats, this]

theorem outer_spec (a : Slice U32) (held : Slice Usize) (rows : Usize) {n : ℕ} (ha : a.val.length = n * rows.val)
    (hh : ∀ j ∈ nats held.val, j < n) (hl : held.val.length ≤ n) :
    give.outer a held rows ⦃ r => nats r.val =
      (List.range rows.val).flatMap fun i => (nats held.val).map fun j => (nats a.val)[rows.val * j + i]! ⦄ := by
  unfold give.outer give.outer_loop
  have := a.property
  have hm : rows.val * held.val.length ≤ n * rows.val := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hl
  have key : ∀ j < n, rows.val * j + rows.val ≤ n * rows.val := fun j hj => by
    rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hj
  step as ⟨i1, h1⟩
  step as ⟨i3, h3⟩
  refine spec_mono (push_loop _ (fun k => (nats a.val)[rows.val * (nats held.val)[k % held.val.length]! + k / held.val.length]!) _ _ _
    (by simp) rfl ?_ ?_) fun r hr => ?_
  · intro i it it' x _ h2 e hx
    have h2 : i.val < rows.val * held.val.length := by simpa [h3] using h2
    have h0 : 0 < held.val.length := Nat.pos_of_ne_zero fun c => by simp [c] at h2
    have hi := Nat.mod_lt i.val h0
    have := key _ (hh (held.val[i.val % held.val.length]).val (by simp only [nats, List.mem_map]; exact ⟨_, List.getElem_mem hi, rfl⟩))
    have : i.val / held.val.length < rows.val := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    simp only [give.outer_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have hj : j.val = i.val % held.val.length := by simpa using hj
    step as ⟨j1, hj1⟩
    simp only [hj] at hj1
    step as ⟨j2, hj2⟩
    step as ⟨j3, hj3⟩
    have hj3 : j3.val = i.val / held.val.length := by simpa using hj3
    step as ⟨j4, hj4⟩
    have : j4.val < a.val.length := by rw [hj4, hj2, hj1]; omega
    step*
    exact ⟨_, _, rfl, by assumption, by
      rw [nats_get, sizes_get, get_pos hi, ← hj1, ← hj2, ← hj3, ← hj4, get_pos this, i7_post]⟩
  · intro it it' x e
    simp [give.outer_loop.body, e]
  · have e : ∀ i, ((nats held.val).map fun j => (nats a.val)[rows.val * j + i]!) =
        (List.range held.val.length).map fun k => (nats a.val)[rows.val * (nats held.val)[k]! + i]! := fun i => by
      apply List.ext_getElem (by simp [nats])
      intro k h1 h2
      have : k < held.val.length := by simpa using h2
      simp [nats, this]
    simp only [e]
    rw [hr, flat_index, h3, List.length_range, Nat.mul_comm rows.val]
    refine List.map_congr_left fun k hk => ?_
    have hk : k < held.val.length * rows.val := by simpa using hk
    simp [Nat.div_lt_of_lt_mul hk]

end Refine.Yedoma.Proof.Give
