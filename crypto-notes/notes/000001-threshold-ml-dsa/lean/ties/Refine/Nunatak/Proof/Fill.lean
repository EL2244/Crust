import Refine.Nunatak.Statement.Values
import Rust.Std.Spec
import Refine.Mldsa.Proof.Basic
/-! # Reads, writes and loops on vectors of words -/
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust

variable {T : Type} [Inhabited T]

theorem vec_read (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]
theorem slice_read (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]
theorem vec_write (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut_usize v i ⦃ x back =>
      x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, ex, eb⟩
  refine ⟨by rw [ex, getElem!_pos], fun y => by rw [eb]; simp⟩
theorem set_at (l : List T) (i j : ℕ) (y : T) (h : i < l.length) : (l.set i y)[j]! = if j = i then y else l[j]! := by
  split_ifs with e
  · subst e; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem zeros {ty : UScalarTy} (inst : core.clone.Clone (UScalar ty)) (hc : ∀ x, inst.clone x = ok x) (z : UScalar ty) (n : Usize) :
    alloc.vec.from_elem inst z n ⦃ v => v.val = List.replicate n.val z ⦄ := by
  step as ⟨v, ev⟩
  exact ev

/-- A loop over a..b that writes entry i in its turn i, and leaves the entries outside a..b as they are in s. -/
theorem vec_fill {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (put : alloc.vec.Vec T → σ)
    (fin : alloc.vec.Vec T → β) (P : ℕ → T → Prop) (a b : Usize) (s : alloc.vec.Vec T) (hab : a.val ≤ b.val)
    (hb : b.val ≤ s.val.length)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      x.val.length = s.val.length → x.val[i.val]! = s.val[i.val]! →
      body (it, put x) ⦃ r => ∃ (v : T) (y : alloc.vec.Vec T), P i.val v ∧ y.val = x.val.set i.val v ∧ r = cont (it', put y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, put x) ⦃ r => r = done (fin x) ⦄) :
    loop body (⟨a, b⟩, put s) ⦃ r => ∃ y : alloc.vec.Vec T, r = fin y ∧ y.val.length = s.val.length ∧
      (∀ j, a.val ≤ j → j < b.val → P j y.val[j]!) ∧ ∀ j, j < a.val ∨ b.val ≤ j → y.val[j]! = s.val[j]! ⦄ := by
  refine index_loop body (fun k z => ∃ x : alloc.vec.Vec T, z = put x ∧ a.val ≤ k ∧ x.val.length = s.val.length ∧
    (∀ j, a.val ≤ j → j < k → P j x.val[j]!) ∧ ∀ j, j < a.val ∨ k ≤ j → x.val[j]! = s.val[j]!) _ a b _ hab
    ⟨s, rfl, le_rfl, rfl, fun j h h' => by omega, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨x, rfl, h0, hl, h1, h2⟩
    refine spec_mono (hs i it it' x h0 hi e hl (h2 _ (.inr le_rfl))) ?_
    rintro _ ⟨v, y, hv, ey, rfl⟩
    refine ⟨_, rfl, y, rfl, by omega, by simp [ey, hl], fun j hj hj' => ?_, fun j hj => ?_⟩
    · rw [ey, set_at _ _ _ _ (by omega)]; split_ifs with c
      exacts [c ▸ hv, h1 j hj (by omega)]
    · rw [ey, set_at _ _ _ _ (by omega), if_neg (by omega)]; exact h2 j (by omega)
  · rintro it it' _ e ⟨x, rfl, _, hl, h1, h2⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨_, h, x, rfl, hl, h1, h2⟩

theorem nats_iff {ty : UScalarTy} {n : ℕ} {l : List (UScalar ty)} {f : Fin n → ℕ} :
    nats l = List.ofFn f ↔ l.length = n ∧ ∀ i : Fin n, (l[i.val]!).val = f i := by
  constructor
  · intro h
    have hl : l.length = n := by simpa using congrArg List.length h
    refine ⟨hl, fun i => ?_⟩
    have := congrArg (·[i.val]!) h
    simpa [nats, hl] using this
  · rintro ⟨hl, h⟩
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    have := h ⟨i, by simpa using h2⟩
    simp only [nats, List.getElem_map, List.getElem_ofFn]
    rwa [getElem!_pos l i (by simpa using h1)] at this
theorem ints_iff {ty : IScalarTy} {n : ℕ} {l : List (IScalar ty)} {f : Fin n → ℤ} :
    IntsAre l f ↔ l.length = n ∧ ∀ i : Fin n, (l[i.val]!).val = f i := by
  constructor
  · intro h
    have hl : l.length = n := h.length
    refine ⟨hl, fun i => ?_⟩
    have := congrArg (·[i.val]!) h
    simpa [ints, hl] using this
  · rintro ⟨hl, h⟩
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    have := h ⟨i, by simpa using h2⟩
    simp only [ints, List.getElem_map, List.getElem_ofFn]
    rwa [getElem!_pos l i (by simpa using h1)] at this
theorem below_iff {ty : UScalarTy} {m n : ℕ} {l : List (UScalar ty)} {x : Fin n → ZMod m} :
    Below m l x ↔ l.length = n ∧ ∀ i : Fin n, (l[i.val]!).val = (x i).val := nats_iff
/-- A word below m whose residue is y holds the value of y. -/
theorem val_of_cast {m a : ℕ} [NeZero m] {y : ZMod m} (h : a < m) (e : (a : ZMod m) = y) : a = y.val := by
  rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt h]

theorem each_ends {Z : Type} (f : Z → Result Z) (h : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons a l ih =>
    unfold zeroize.each
    exact spec_bind (h a) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
theorem wipe_vec {Z : Type} (inst : zeroize.Zeroize Z) (h : ∀ x, inst.zeroize x ⦃ _ => True ⦄) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v ⦃ _ => True ⦄ :=
  spec_bind (each_ends _ h _) fun _ _ => (spec_ok _).2 trivial

end Refine.Nunatak
