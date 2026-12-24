import Refine.GraupelFhe.Proof.Base
/-! # Vectors cut into chunks of one width -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

variable {T : Type}

/-- Chunk j of width w. -/
def chunk (w j : ℕ) (l : List T) : List T := (l.drop (w * j)).take w
theorem chunk_length {w j : ℕ} {l : List T} (h : w * j + w ≤ l.length) : (chunk w j l).length = w := by
  simp only [chunk, List.length_take, List.length_drop]; omega
theorem chunk_get [Inhabited T] {w j k : ℕ} (l : List T) (hk : k < w) : (chunk w j l)[k]! = l[w * j + k]! := by
  simp only [chunk, List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos hk, List.getElem?_drop]
theorem chunk_congr {w j : ℕ} {l l' : List T} (h : ∀ k < w, l[w * j + k]? = l'[w * j + k]?) : chunk w j l = chunk w j l' := by
  refine List.ext_getElem? fun k => ?_
  simp only [chunk, List.getElem?_take, List.getElem?_drop]
  split_ifs with c
  · exact h k c
  · rfl
/-- The list l' is l with chunk j replaced by u. -/
def Put (w j : ℕ) (l' l u : List T) : Prop :=
  l'.length = l.length ∧ chunk w j l' = u ∧ ∀ j', j' ≠ j → chunk w j' l' = chunk w j' l
theorem setSlice_get? (l u : List T) (a : ℕ) (h : a + u.length ≤ l.length) (m : ℕ) :
    (l.setSlice! a u)[m]? = if a ≤ m ∧ m < a + u.length then u[m - a]? else l[m]? := by
  simp only [List.setSlice!, List.getElem?_append, List.length_take, List.length_append, List.getElem?_take,
    List.getElem?_drop]
  rw [show min a l.length = a by omega, show min u.length (l.length - a) = u.length by omega, Nat.min_self]
  split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem put_setSlice {w j : ℕ} {l u : List T} (hl : w * j + w ≤ l.length) (hu : u.length = w) :
    Put w j (l.setSlice! (w * j) u) l u := by
  refine ⟨by simp, List.ext_getElem? fun k => ?_, fun j' hj => chunk_congr fun k hk => ?_⟩
  · simp only [chunk, List.getElem?_take, List.getElem?_drop]
    split_ifs with c
    · rw [setSlice_get? _ _ _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · exact (List.getElem?_eq_none (by omega)).symm
  · rw [setSlice_get? _ _ _ (by omega), if_neg]
    rcases Nat.lt_or_gt_of_ne hj with c | c
    · have := Nat.mul_le_mul_left w (show j' + 1 ≤ j from c); rw [Nat.mul_add] at this; omega
    · have := Nat.mul_le_mul_left w (show j + 1 ≤ j' from c); rw [Nat.mul_add] at this; omega

theorem Put.trans {w j : ℕ} {l l₁ l₂ u u' : List T} (h : Put w j l₁ l u) (h' : Put w j l₂ l₁ u') : Put w j l₂ l u' :=
  ⟨h'.1.trans h.1, h'.2.1, fun j' hj => (h'.2.2 j' hj).trans (h.2.2 j' hj)⟩
theorem put_head {w j : ℕ} {l u : List T} (hl : w * j + w ≤ l.length) (hu : u.length ≤ w) :
    Put w j (l.setSlice! (w * j) u) l ((chunk w j l).setSlice! 0 u) := by
  have h := put_setSlice (u := (chunk w j l).setSlice! 0 u) hl (by simp [chunk_length hl])
  rwa [show l.setSlice! (w * j) ((chunk w j l).setSlice! 0 u) = l.setSlice! (w * j) u from List.ext_getElem? fun m => by
    rw [setSlice_get? _ _ _ (by simp [chunk_length hl]; omega), setSlice_get? _ _ _ (by rw [chunk_length hl]; omega),
      setSlice_get? _ _ _ (by omega)]
    simp only [List.length_setSlice!, chunk_length hl]
    simp only [chunk, List.getElem?_take, List.getElem?_drop]
    split_ifs <;> first | rfl | omega | (congr 1; omega)] at h
theorem chunk_replicate {w j n : ℕ} (h : w * j + w ≤ n) (x : T) : chunk w j (List.replicate n x) = List.replicate w x := by
  simp only [chunk, List.drop_replicate, List.take_replicate]; congr 1; omega

theorem chunk_mut (s : Slice T) (a b : Usize) (w j : ℕ) (ha : a.val = w * j) (hb : b.val = w * j + w)
    (hl : w * j + w ≤ s.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨a, b⟩ s ⦃ t back =>
      t.val = chunk w j s.val ∧ ∀ u : Slice T, u.val.length = w → Put w j (back u).val s.val u.val ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ s (by scalar_tac) (by scalar_tac)) ?_
  rintro ⟨t, back⟩ ⟨h1, -, h3⟩
  refine ⟨by rw [h1, List.slice, chunk]; simp only [ha, hb, Nat.add_sub_cancel_left], fun u hu => ?_⟩
  rw [h3]; simp only [ha, Slice.setSlice!_val]; exact put_setSlice hl hu
theorem vec_chunk_mut (s : alloc.vec.Vec T) (a b : Usize) (w j : ℕ) (ha : a.val = w * j) (hb : b.val = w * j + w)
    (hl : w * j + w ≤ s.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ t back =>
      t.val = chunk w j s.val ∧ ∀ u : Slice T, u.val.length = w → Put w j (back u).val s.val u.val ⦄ := by
  obtain ⟨⟨t, back⟩, e, h⟩ := spec_imp_exists (chunk_mut s.slice a b w j ha hb hl)
  simp only [alloc.vec.Vec.index_mut, e, bind_tc_ok]
  exact (spec_ok _).2 h
theorem vec_head_mut (s : alloc.vec.Vec T) (b : Usize) (hl : b.val ≤ s.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨b⟩ ⦃ t back =>
      t.val.length = b.val ∧ ∀ u : Slice T, (back u).val = s.val.setSlice! 0 u.val ⦄ := by
  obtain ⟨⟨t, back⟩, e, h⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨b⟩ s.slice hl)
  simp only [alloc.vec.Vec.index_mut, e, bind_tc_ok]
  exact (spec_ok _).2 h.2
theorem inv_cast {p q : ℕ} [NeZero p] (h : q = p) (x : ℕ) : (((x : ZMod q)⁻¹.val : ℕ) : ZMod p) = (x : ZMod p)⁻¹ := by
  subst h; exact ZMod.natCast_zmod_val _
/-- A part that is read. -/
theorem part_read (s : Slice T) (a b : Usize) (hab : a.val ≤ b.val) (hl : b.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a, b⟩ s ⦃ t =>
      t.val = (s.val.drop a.val).take (b.val - a.val) ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ s (by scalar_tac) (by scalar_tac)) fun _ h => h.1
theorem chunk_read (s : Slice T) (a b : Usize) (w j : ℕ) (ha : a.val = w * j) (hb : b.val = w * j + w)
    (hl : w * j + w ≤ s.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a, b⟩ s ⦃ t => t.val = chunk w j s.val ⦄ :=
  spec_mono (part_read s a b (by omega) (by omega)) fun _ h => by rw [h, ha, hb, Nat.add_sub_cancel_left, chunk]
theorem vec_part_read (s : alloc.vec.Vec T) (a b : Usize) (hab : a.val ≤ b.val) (hl : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ t =>
      t.val = (s.val.drop a.val).take (b.val - a.val) ⦄ := part_read s.slice a b hab hl
theorem vec_chunk_read (s : alloc.vec.Vec T) (a b : Usize) (w j : ℕ) (ha : a.val = w * j) (hb : b.val = w * j + w)
    (hl : w * j + w ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ t => t.val = chunk w j s.val ⦄ :=
  chunk_read s.slice a b w j ha hb hl
theorem from_read (s : Slice T) (a : Usize) (hl : a.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨a⟩ s ⦃ t => t.val = s.val.drop a.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ s hl) fun _ h => h.1
theorem vec_from_read (s : alloc.vec.Vec T) (a : Usize) (hl : a.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ t => t.val = s.val.drop a.val ⦄ :=
  from_read s.slice a hl
theorem zz_mut {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = .ok (x.val, fun v => ⟨v⟩) := rfl
theorem zz_ref {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = .ok x.val := rfl

/-- The chunks below k meet P, and the others are those of l₀. -/
def Chunks (w k : ℕ) (P : ℕ → List T → Prop) (l l₀ : List T) : Prop :=
  l.length = l₀.length ∧ (∀ j < k, P j (chunk w j l)) ∧ ∀ j, k ≤ j → chunk w j l = chunk w j l₀
theorem Chunks.zero {w : ℕ} {P : ℕ → List T → Prop} {l : List T} : Chunks w 0 P l l :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
theorem Chunks.step {w k : ℕ} {P : ℕ → List T → Prop} {l l₀ l' u : List T} (h : Chunks w k P l l₀) (hp : Put w k l' l u)
    (hu : P k u) : Chunks w (k + 1) P l' l₀ :=
  ⟨hp.1.trans h.1, fun j hj => if c : j = k then by rw [c, hp.2.1]; exact hu else by
    rw [hp.2.2 j c]; exact h.2.1 j (by omega), fun j hj => by rw [hp.2.2 j (by omega)]; exact h.2.2 j (by omega)⟩

/-- A loop that writes place i of a slice at turn i, from its first value there. -/
theorem slice_fill [Inhabited T] (body : Rust.Span × Slice T → Result (ControlFlow (Rust.Span × Slice T) (Slice T)))
    (P : ℕ → T → Prop) (b : Usize) (s : Slice T) (hb : b.val ≤ s.val.length)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < b.val → Rust.nextOf it = .ok (some i, it') → x.val.length = s.val.length →
      x.val[i.val]! = s.val[i.val]! → body (it, x) ⦃ r => ∃ v, P i.val v ∧ r = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, Rust.nextOf it = .ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.val.length = s.val.length ∧ ∀ j < b.val, P j r.val[j]! ⦄ := by
  refine Rust.index_loop body (fun k x => x.val.length = s.val.length ∧ (∀ j < k, P j x.val[j]!) ∧
    ∀ j, k ≤ j → x.val[j]! = s.val[j]!) _ _ b s (by simp) ⟨rfl, fun j h => by simp at h, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' x hi e h0 (h2 _ le_rfl)) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hl : i.val < x.val.length := by omega
    refine ⟨_, rfl, by simpa using h0, fun j hj => ?_, fun j hj => ?_⟩
    · by_cases c : j = i.val
      · subst c; simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hv
      · have := h1 j (by omega)
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using this
    · have c : i.val ≠ j := by omega
      have := h2 j (by omega)
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne c] using this
  · rintro it it' x e ⟨h0, h1, -⟩
    exact spec_mono (hd it it' x e) fun r hr => ⟨x, hr, h0, h1⟩
/-- A read, with the value in the form that invariants use. -/
theorem slice_at [Inhabited T] (s : Slice T) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i ⦃ x => x = s.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec s i h) fun x e => by rw [e, getElem!_pos s.val i.val h]
theorem array_at [Inhabited T] {n : Usize} (s : Array T n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize s i ⦃ x => x = s.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec s i (by simpa using h)) fun x e => by rw [e, getElem!_pos s.val i.val (by simpa using h)]
theorem vec_at [Inhabited T] (s : alloc.vec.Vec T) (i : Usize) (h : i.val < s.val.length) :
    alloc.vec.Vec.index_usize s i ⦃ x => x = s.val[i.val]! ⦄ :=
  spec_mono (alloc.vec.Vec.index_usize_spec s i h) fun x e => by rw [e, getElem!_pos s.val i.val h]

variable {p : ℕ}
theorem res_chunk {w j : ℕ} {l : List U32} {f : ℕ → ZMod p} (hl : w * j + w ≤ l.length)
    (h : ∀ k < w, l[w * j + k]!.val = (f k).val) : Res (chunk w j l) w f :=
  ⟨chunk_length hl, fun k hk => by rw [chunk_get _ hk, h k hk]⟩
theorem Res.of_chunk {w j : ℕ} {l : List U32} {f : ℕ → ZMod p} (h : Res (chunk w j l) w f) (k : ℕ) (hk : k < w) :
    l[w * j + k]!.val = (f k).val := by rw [← chunk_get _ hk, h.2 k hk]
theorem pre_drop {a n : ℕ} {l : List U32} {f : ℕ → ZMod p} (hl : a + n ≤ l.length)
    (h : ∀ k < n, l[a + k]!.val = (f k).val) : Pre (l.drop a) n f :=
  ⟨by rw [List.length_drop]; omega, fun k hk => by
    rw [← h k hk]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]⟩
theorem res_head {N n : ℕ} {x : List U32} {c : ℕ → ZMod p} (hx : Res x n c) (hn : n ≤ N) :
    Res ((List.replicate N 0#u32).setSlice! 0 x) N fun k => if k < n then c k else 0 := by
  have hxl := hx.1
  refine ⟨by simp, fun k hk => ?_⟩
  rw [List.getElem!_eq_getElem?_getD, setSlice_get? _ _ _ (by simp; omega)]
  by_cases d : k < n
  · simp only [if_pos d]
    rw [if_pos (by omega), ← hx.2 k d, List.getElem!_eq_getElem?_getD, Nat.sub_zero]
  · simp only [if_neg d]
    rw [if_neg (by omega), List.getElem?_replicate, if_pos hk]; simp
theorem res_zeros (N : ℕ) : Res (p := p) (List.replicate N 0#u32) N fun _ => 0 :=
  ⟨by simp, fun k hk => by simp [hk]⟩
theorem row_eq : kernel.ROW = 256#usize := by unfold kernel.ROW; rfl
theorem limbs_eq : opening.LIMBS = 6#usize := by unfold opening.LIMBS; rfl
theorem degree_eq : opening.DEGREE = .ok 15360#usize := by
  unfold opening.DEGREE; rw [row_eq]
  obtain ⟨x, e, h⟩ := spec_imp_exists (Usize.mul_spec (x := 60#usize) (y := 256#usize) (by scalar_tac))
  rw [e]; congr 1; scalar_tac
theorem primes_val : ∀ i < 6, opening.PRIMES.val[i]!.val = prime i := by unfold opening.PRIMES; decide +kernel

end Refine.GraupelFhe
