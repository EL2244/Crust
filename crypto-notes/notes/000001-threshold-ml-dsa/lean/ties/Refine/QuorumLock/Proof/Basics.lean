import Refine.QuorumLock.Statement
import Rust.Std.Spec
/-! # Reads of cells, loops that push, and the sizes of a setting -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust quorum_lock

section
variable {T : Type} [Inhabited T]
@[step] theorem array_get {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using h)) fun _ e => by rw [e, getElem!_pos]
@[step] theorem slice_get (a : Slice T) (i : Usize) (h : i.val < a.val.length) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec a i h) fun _ e => by rw [e, getElem!_pos]
@[step] theorem vec_get (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (alloc.vec.Vec.index_usize_spec a i h) fun _ e => by rw [e, getElem!_pos]

theorem get_set {l : List T} {i : ℕ} (h : i < l.length) (v : T) (j : ℕ) : (l.set i v)[j]! = if j = i then v else l[j]! := by
  by_cases c : j = i
  · subst c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), c]
theorem get_repeat {N : Usize} (v : T) {j : ℕ} (h : j < N.val) : (Std.Array.repeat N v).val[j]! = v := by
  simp [Std.Array.repeat, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, h]
theorem get_mem {l : List T} {j : ℕ} (h : j < l.length) : l[j]! ∈ l := by
  rw [getElem!_pos l j h]; exact List.getElem_mem h
end

/-- A loop that pushes one value at each turn i, which meets P i. -/
theorem push_loop {T : Type} (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop) (b : Usize) (s : alloc.vec.Vec T) (h0 : s.val = [])
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < b.val → nextOf it = ok (some i, it') → x.val.length = i.val →
      body (it, x) ⦃ r => ∃ v y, P i.val v ∧ y.val = x.val ++ [v] ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.val.length = b.val ∧ ∀ j v, r.val[j]? = some v → P j v ⦄ := by
  refine index_loop body (fun k x => x.val.length = k ∧ ∀ j v, x.val[j]? = some v → P j v) _ _ _ _ (by simp) (by simp [h0]) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' x hi e h1) ?_
    rintro _ ⟨v, y, hv, hy, rfl⟩
    refine ⟨_, rfl, by simp [hy, h1], fun j w hw => ?_⟩
    rw [hy, List.getElem?_append] at hw
    split at hw
    · exact h2 j w hw
    · obtain ⟨c, rfl⟩ : j - x.val.length = 0 ∧ v = w := by
        rcases h : j - x.val.length with _ | k <;> simp [h] at hw ⊢
        exact hw
      rwa [show j = i.val by omega]
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ c => ⟨x, c, h⟩

theorem pushed {T : Type} [Inhabited T] {l : List T} {P : ℕ → T → Prop} (h : ∀ j v, l[j]? = some v → P j v) {j : ℕ}
    (hj : j < l.length) : P j l[j]! := h j _ (by rw [getElem!_pos l j hj, List.getElem?_eq_getElem hj])

@[simp] theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem each_ok {Z : Type} (g : Z → Result Z) (h : ∀ x, ∃ y, g x = ok y) : ∀ l, ∃ m, zeroize.each g l = ok m
  | [] => ⟨_, rfl⟩
  | x :: l => by
    obtain ⟨y, e⟩ := h x
    obtain ⟨m, e'⟩ := each_ok g h l
    exact ⟨_, by simp only [zeroize.each, e, e', bind_tc_ok]; rfl⟩

@[step] theorem wipe_spec (v : alloc.vec.Vec Elem) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (Array.Insts.ZeroizeZeroize 9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v ⦃ _ => True ⦄ := by
  obtain ⟨m, e⟩ := each_ok (Array.Insts.ZeroizeZeroize 9#usize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)).zeroize (fun a => by
      obtain ⟨m, e⟩ := each_ok (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩) a.val
      exact ⟨_, by simp only [Array.Insts.ZeroizeZeroize.zeroize, e, bind_tc_ok]; rfl⟩) v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e]

theorem Valid.f_lt {p : Params} (h : Valid p) : 3 * p.f.val < p.n.val := by have := h.pos; have := h.third; omega

@[step] theorem t_spec (p : Params) (h : Valid p) : Params.t p ⦃ r => r.val = p.n.val - p.f.val ⦄ := by
  unfold Params.t
  have := h.f_lt
  step*

@[step] theorem vote_len_spec (p : Params) (h : Valid p) :
    Params.vote_len p ⦃ r => r.val = 40 + 26 * (p.f.val + 1) + p.tag.val * p.n.val + p.payload.val ⦄ := by
  unfold Params.vote_len field.BYTES
  have := h.f_lt; have := h.most; have := h.payload
  have : p.tag.val * p.n.val ≤ 32 * 200 := Nat.mul_le_mul h.tag h.most
  step*

@[step] theorem share_len_spec (p : Params) (h : Valid p) :
    Params.share_len p ⦃ r => r.val = 26 * (p.terms.val + 1) * (p.n.val + 1) ⦄ := by
  unfold Params.share_len field.BYTES
  have := h.most; have := h.terms
  have : 26 * (p.terms.val + 1) * (p.n.val + 1) ≤ 156 * 201 := Nat.mul_le_mul (by omega) (by omega)
  step*
  all_goals simp_all
  all_goals scalar_tac

@[step] theorem max_payload_spec : MAX_PAYLOAD ⦃ r => r.val = 2 ^ 20 ⦄ := by
  unfold MAX_PAYLOAD
  have := System.Platform.numBits_eq
  step as ⟨i, hi, _⟩
  · rcases this with h | h <;> simp [h]
  · rw [hi, Nat.mod_eq_of_lt] <;> rcases this with h | h <;> simp [Usize.size, Usize.numBits, UScalarTy.numBits, h]

theorem params_refine' : ParamsRefine := by
  refine ⟨fun n x k b => ?_, fun n x => by unfold Params.new K TAG; rfl⟩
  unfold Params.weakened MAX_N K
  step*
  exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩

end Refine.QuorumLock
