import Refine.RimeEarned.Proof.FixedSet.Describe
import Refine.RimeEarned.Proof.Frame
import Refine.RimeEarned.Proof.Bits
/-! # Tools for key generation -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns}

/-! ## Results -/
theorem branch_ok {α ε : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result α ε) = ok (.Continue x) := rfl
theorem branch_err {α ε : Type} (e : ε) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) = ok (.Break (.Err e)) := rfl
theorem residual_err {α : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem cases_of {α β : Type} {P : α → β → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s) :
    (∃ a b, r = .Ok a ∧ s = .ok b ∧ P a b) ∨ ∃ e, r = .Err e ∧ s = .error (why e) := by
  cases r <;> cases s
  · exact h.elim
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, rfl, congrArg _ (Eq.symm h)⟩
  · exact h.elim
theorem then_ok {α ε β : Type} {a : α} {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible ε) α → Result β}
    {post : β → Prop} (h : f (.Continue a) ⦃ post ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α ε) >>= f) ⦃ post ⦄ := by rwa [branch_ok, bind_tc_ok]
theorem then_err {α ε β : Type} {e : ε} {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible ε) α → Result β}
    {post : β → Prop} (h : f (.Break (.Err e)) ⦃ post ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) >>= f) ⦃ post ⦄ := by rwa [branch_err, bind_tc_ok]
theorem then_leave {β γ : Type} {e : Abort} {g : Res β → Result γ} {post : γ → Prop} (h : g (.Err e) ⦃ post ⦄) :
    (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual β (core.convert.FromSame Abort) (.Err e) >>= g)
      ⦃ post ⦄ := by rwa [residual_err, bind_tc_ok]
theorem leave_spec {β : Type} {e : Abort} {post : Res β → Prop} (h : post (.Err e)) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual β (core.convert.FromSame Abort) (.Err e) ⦃ post ⦄ := by
  rw [residual_err]; exact (spec_ok _).2 h
theorem try_then {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s)
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res γ)}
    {g : β → Except Why δ} (hb : ∀ e, f (.Break (.Err e)) = ok (.Err e))
    (hc : ∀ a b, s = .ok b → P a b → f (.Continue a) ⦃ (Gives Q · (g b)) ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ (Gives Q · (s >>= g)) ⦄ := by
  rcases cases_of h with ⟨a, b, rfl, rfl, hp⟩ | ⟨e, rfl, rfl⟩
  · rw [branch_ok, bind_tc_ok]; exact hc a b rfl hp
  · rw [branch_err, bind_tc_ok, hb]; exact (spec_ok _).2 rfl
theorem gives_mono {α β : Type} {P Q : α → β → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s)
    (hp : ∀ a b, s = .ok b → P a b → Q a b) : Gives Q r s := by
  rcases cases_of h with ⟨a, b, rfl, rfl, c⟩ | ⟨e, rfl, rfl⟩
  exacts [hp a b rfl c, rfl]
theorem ok_bind {α β : Type} (a : α) (f : α → Except Why β) : (Except.ok a >>= f) = f a := rfl
theorem err_bind {α β : Type} (w : Why) (f : α → Except Why β) : (Except.error w >>= f) = .error w := rfl
theorem pure_ok {α : Type} (a : α) : (pure a : Except Why α) = .ok a := rfl

/-! ## Words and strings -/
theorem kem_val : ext.KEM.val = 1568 := by unfold ext.KEM; rfl
theorem signature_val : ext.SIGNATURE.val = 4627 := by unfold ext.SIGNATURE; rfl
@[step] theorem from16_spec (x : U16) : lift (core.convert.num.FromUsizeU16.from x) ⦃ r => r.val = x.val ⦄ := by simp [lift]
theorem cast16 (a : Usize) (h : a.val < 2 ^ 16) : (UScalar.cast .U16 a).val = a.val := by scalar_tac
theorem whole {T : Type} {N : Usize} (a : Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl
theorem length_of {l : List U8} {x : Bytes} (h : bytes l = x) : l.length = x.length := by rw [← h, bytes_length]
theorem arr_bytes {N : Usize} {a : Array U8 N} {x : Bytes} (h : bytes a.val = x) : bytes a.to_slice.val = x := by simpa using h
theorem arr_length {N : Usize} {a : Array U8 N} {x : Bytes} (h : bytes a.val = x) : x.length = N.val := by
  rw [← h, bytes_length]; exact a.property
theorem deref_bytes {w : alloc.vec.Vec U8} {x : Bytes} (h : bytes w.val = x) : bytes (alloc.vec.Vec.deref w).val = x := by
  rw [deref_val, h]
theorem join_bytes {a b : Slice U8} {x y : Bytes} (ha : bytes a.val = x) (hb : bytes b.val = y) (h : x.length + y.length ≤ 2 ^ 31) :
    pack.join a b ⦃ r => bytes r.val = x ++ y ⦄ := by
  have := usize_big; have := length_of ha; have := length_of hb
  exact spec_mono (join_spec a b (by simp only [Slice.length]; omega)) fun r hr => by rw [hr, bytes_append, ha, hb]
theorem extend_bytes {a : alloc.vec.Vec U8} {b : Slice U8} {x y : Bytes} (ha : bytes a.val = x) (hb : bytes b.val = y)
    (h : x.length + y.length ≤ 2 ^ 31) : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 a b ⦃ r => bytes r.val = x ++ y ⦄ := by
  have := usize_big; have := length_of ha; have := length_of hb
  exact spec_mono (extend_spec a b (by omega)) fun r hr => by rw [hr, bytes_append, ha, hb]
theorem vec_bytes {s : Slice U8} {x : Bytes} (h : bytes s.val = x) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ r => bytes r.val = x ⦄ := spec_mono (to_vec_spec s) fun r hr => by rw [hr, h]
theorem same_bytes {a b : Slice U8} {x y : Bytes} (ha : bytes a.val = x) (hb : bytes b.val = y) :
    wipe.same a b ⦃ r => (r = true ↔ x = y) ⦄ := spec_mono (same_spec a b) fun r hr => by rw [hr, ← ha, ← hb, bytes_inj]
theorem slice_to {s : Slice U8} {x : Bytes} (h : bytes s.val = x) (e : Usize) (he : e.val ≤ x.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := e } ⦃ r => bytes r.val = x.take e.val ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, ← bytes_take]; simp [List.slice]
theorem slice_from {s : Slice U8} {x : Bytes} (h : bytes s.val = x) (a : Usize) (ha : a.val ≤ x.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s { start := a } ⦃ r => bytes r.val = x.drop a.val ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, ← bytes_drop]
theorem slice_part {s : Slice U8} {x : Bytes} (h : bytes s.val = x) (a e : Usize) {n : ℕ} (hn : e.val = a.val + n) (he : e.val ≤ x.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := a, «end» := e }
      ⦃ r => bytes r.val = part x a.val n ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, part, ← bytes_drop, ← bytes_take]; simp [List.slice, hn]
theorem owned_length (v : List (alloc.vec.Vec U8)) : (owned v).length = v.length := by simp [owned]
theorem owned_get (v : List (alloc.vec.Vec U8)) {k : ℕ} (hk : k < v.length) : bytes v[k].val = (owned v)[k]! := by
  rw [getElem!_pos _ _ (by simpa [owned])]; simp [owned]
theorem flat_succ {α : Type} (f : ℕ → List α) {a k : ℕ} (h : a ≤ k) :
    (List.range' a (k + 1 - a)).flatMap f = (List.range' a (k - a)).flatMap f ++ f k := by
  rw [show k + 1 - a = k - a + 1 by omega, List.range'_concat, List.flatMap_append]
  simp [show a + (k - a) = k by omega]
theorem map_succ {α : Type} (f : ℕ → α) {a k : ℕ} (h : a ≤ k) :
    (List.range' a (k + 1 - a)).map f = (List.range' a (k - a)).map f ++ [f k] := by
  rw [show k + 1 - a = k - a + 1 by omega, List.range'_concat, List.map_append]
  simp [show a + (k - a) = k by omega]
theorem flat_length {α : Type} {f : ℕ → List α} {a n m : ℕ} (h : ∀ j, a ≤ j → j < a + n → (f j).length = m) :
    ((List.range' a n).flatMap f).length = m * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.flatMap_append, List.length_append, ih fun j h1 h2 => h j h1 (by omega)]
    simp [h (a + n) (by omega) (by omega), Nat.mul_succ]
theorem flat_le {α : Type} {f : ℕ → List α} {a n m : ℕ} (h : ∀ j, a ≤ j → j < a + n → (f j).length ≤ m) :
    ((List.range' a n).flatMap f).length ≤ m * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih fun j h1 h2 => h j h1 (by omega)
    have := h (a + n) (by omega) (by omega)
    rw [List.range'_concat, List.flatMap_append, List.length_append]
    simp only [one_mul, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.mul_succ]; omega

/-! ## Frames of short parts -/
/-- A frame with parts of at most 2^20 bytes each. -/
def Short (f : frame.Framed) (hd : Head) (l : List Bytes) : Prop := IsFrame f hd l ∧ f.input.length ≤ 64 + l.length * (2 ^ 20 + 8)
theorem hk_short {tag : Slice U8} (t : String) (ht : bytes tag.val = ascii t) (hl : tag.length ≤ 40) :
    frame.hk tag ⦃ f => Short f (.hk t) [] ⦄ := spec_mono (hk_spec tag t ht hl) fun _ h => ⟨h.1, by simp [h.2]⟩
theorem hr_short {set P} (hs : Mldsa.par set = P) {tag : Slice U8} (t : String) (ht : bytes tag.val = ascii t) (hl : tag.length ≤ 40) :
    frame.hr set tag ⦃ f => Short f (.hr P t) [] ⦄ := spec_mono (hr_spec set tag t ht hl) fun _ h => ⟨hs ▸ h.1, by simp [h.2]⟩
theorem part_short {f hd l} (h : Short f hd l) {y : Slice U8} {b : Bytes} (hy : bytes y.val = b) (hb : b.length ≤ 2 ^ 20)
    (hl : l.length < 16 := by simp) : frame.Framed.part f y ⦃ f' => Short f' hd (l ++ [b]) ⦄ := by
  have := usize_big; have e := length_of hy; have h2 := h.2
  have : l.length * (2 ^ 20 + 8) ≤ 16 * (2 ^ 20 + 8) := Nat.mul_le_mul_right _ hl.le
  refine spec_mono (part_spec h.1 y (by simp only [Slice.length]; omega)) fun f' h' => ⟨hy ▸ h'.1, ?_⟩
  rw [h'.2, List.length_append, Nat.add_mul]; simp only [Slice.length, List.length_singleton]; omega
theorem word_short {f hd l} (h : Short f hd l) (y : U16) {j : ℕ} (hy : y.val = j) (hl : l.length < 16 := by simp) :
    frame.Framed.word f y ⦃ f' => Short f' hd (l ++ [le 2 j]) ⦄ := by
  have := usize_big; have h2 := h.2
  have : l.length * (2 ^ 20 + 8) ≤ 16 * (2 ^ 20 + 8) := Nat.mul_le_mul_right _ hl.le
  refine spec_mono (word_spec h.1 y (by omega)) fun f' h' => ⟨hy ▸ h'.1, ?_⟩
  rw [h'.2, List.length_append, Nat.add_mul]; simp only [List.length_singleton]; omega
@[simp] theorem HK_length (t l n) : (φ.HK t l n).length = n := by simp [Fns.HK, Fns.headed]
@[simp] theorem HR_length (P t l n) : (φ.HR P t l n).length = n := by simp [Fns.HR, Fns.headed]

/-! ## The least party that fails -/
/-- The word names the least of the parties 1 to k that fails, or is zero. -/
def Names (w : U16) (k : ℕ) (p : ℕ → Prop) : Prop := w.val = ((List.range' 1 k).find? (¬ p ·)).getD 0
theorem names_zero (p : ℕ → Prop) : Names 0#u16 0 p := rfl
theorem first_spec {w j : U16} {k : ℕ} {p : ℕ → Prop} {b : Bool} (h : Names w k p) (hj : j.val = k + 1) (hb : b = true ↔ p (k + 1)) :
    transcript.first w j b ⦃ (Names · (k + 1) p) ⦄ := by
  unfold transcript.first Names at *
  rw [List.range'_concat, List.find?_append, one_mul, Nat.add_comm 1 k]
  cases e : (List.range' 1 k).find? (¬ p ·) with
  | none =>
    rw [e] at h
    rw [if_pos (UScalar.eq_of_val_eq h)]
    split
    · next c => simp [hb.1 c, h]
    · next c => simp [mt hb.2 c, hj]
  | some m =>
    rw [e] at h
    have := (List.mem_range'_1.1 (List.mem_of_find?_eq_some e)).1
    rw [if_neg fun c => by rw [c] at h; simp at h; omega]
    simpa using h
theorem names_pass {w : U16} {k : ℕ} {p : ℕ → Prop} (h : Names w k p) (hp : p (k + 1)) : Names w (k + 1) p := by
  unfold Names at *
  rw [List.range'_concat, List.find?_append, one_mul, Nat.add_comm 1 k, h]
  cases (List.range' 1 k).find? (¬ p ·) <;> simp [hp]
theorem require_spec {w : U16} {k : ℕ} {p : ℕ → Prop} (h : Names w k p) :
    transcript.require w ⦃ (Gives (fun _ _ => True) · (blame k p)) ⦄ := by
  unfold transcript.require Names blame at *
  cases e : (List.range' 1 k).find? (¬ p ·) with
  | none => rw [e] at h; rw [if_pos (UScalar.eq_of_val_eq h)]; exact (spec_ok _).2 trivial
  | some m =>
    rw [e] at h
    have := (List.mem_range'_1.1 (List.mem_of_find?_eq_some e)).1
    rw [if_neg fun c => by rw [c] at h; simp at h; omega]
    exact (spec_ok _).2 (congrArg Why.party h)
theorem blame_ok {k : ℕ} {p : ℕ → Prop} {z} (h : blame k p = .ok z) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ k) : p j := by
  unfold blame at h
  cases e : (List.range' 1 k).find? (¬ p ·) with
  | none => simpa using List.find?_eq_none.1 e j (List.mem_range'_1.2 ⟨h1, by omega⟩)
  | some m => rw [e] at h; cases h
theorem nobody_spec {w : U16} {k : ℕ} {p : ℕ → Prop} (h : Names w k p) :
    transcript.nobody w ⦃ (Gives (fun _ _ => True) · (quiet k p)) ⦄ := by
  unfold transcript.nobody Names quiet at *
  cases e : (List.range' 1 k).find? (¬ p ·) with
  | none =>
    rw [e] at h; rw [if_pos (UScalar.eq_of_val_eq h), need_pos fun j hj => by simpa using List.find?_eq_none.1 e j hj]
    exact (spec_ok _).2 trivial
  | some m =>
    rw [e] at h
    have hm := List.mem_of_find?_eq_some e
    have := (List.mem_range'_1.1 hm).1
    rw [if_neg fun c => by rw [c] at h; simp at h; omega, need_neg fun c => by simpa [c m hm] using List.find?_some e]
    exact (spec_ok _).2 rfl
theorem quiet_ok {k : ℕ} {p : ℕ → Prop} {z} (h : quiet k p = .ok z) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ k) : p j := by
  unfold quiet at h
  by_contra c
  rw [need_neg fun a => c (a j (List.mem_range'_1.2 ⟨h1, by omega⟩))] at h; cases h
theorem quiet_and (k : ℕ) (p q : ℕ → Prop) : (quiet k fun j => p j ∧ q j) = quiet k p >>= fun _ => quiet k q := by
  unfold quiet
  by_cases a : ∀ j ∈ List.range' 1 k, p j
  · rw [need_pos a, ok_bind, propext (forall₂_congr fun j hj => and_iff_right (a j hj))]
  · rw [need_neg a, need_neg fun c => a fun j hj => (c j hj).1]; rfl
theorem quiet_congr {k : ℕ} {p q : ℕ → Prop} (h : ∀ j, 1 ≤ j → j ≤ k → (p j ↔ q j)) : quiet k p = quiet k q := by
  unfold quiet
  rw [propext (forall₂_congr fun j hj => h j (List.mem_range'_1.1 hj).1 (by have := List.mem_range'_1.1 hj; omega))]
/-- A loop over the places a below n that names the least party a + 1 that fails. -/
theorem names_loop (body : Span × U16 → Result (ControlFlow (Span × U16) U16)) (p : ℕ → Prop) (n : Usize)
    (hs : ∀ (a : Usize) it it' w, a.val < n.val → nextOf it = ok (some a, it') → Names w a.val p →
      body (it, w) ⦃ r => ∃ w', r = cont (it', w') ∧ Names w' (a.val + 1) p ⦄)
    (hd : ∀ it it' w, nextOf it = ok (none, it') → body (it, w) = ok (done w)) :
    loop body (⟨0#usize, n⟩, 0#u16) ⦃ (Names · n.val p) ⦄ :=
  index_loop body (fun k w => Names w k p) _ _ _ _ (by simp) (names_zero p) hs
    fun it it' w e h => by rw [hd it it' w e]; exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The party a + 1 as a word. -/
theorem party_spec (a : Usize) (h : a.val < 17) : (UScalar.cast .U16 a + 1#u16 : Result U16) ⦃ j => j.val = a.val + 1 ⦄ := by
  have := cast16 a (by omega)
  step; omega
/-- A loop over the parties from a on and below b that appends f j. -/
theorem append_loop (body : Stretch .U16 × alloc.vec.Vec U8 → Result (ControlFlow (Stretch .U16 × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (f : ℕ → Bytes) (a b : U16) (out : alloc.vec.Vec U8) {x : Bytes} (hx : bytes out.val = x) (hab : a.val ≤ b.val)
    (hs : ∀ (j : U16) it it' o, a.val ≤ j.val → j.val < b.val →
      core.iter.range.IteratorRange.next core.iter.range.StepU16 it = ok (some j, it') →
      bytes o.val = x ++ (List.range' a.val (j.val - a.val)).flatMap f →
      body (it, o) ⦃ r => ∃ o', r = cont (it', o') ∧ bytes o'.val = bytes o.val ++ f j.val ⦄)
    (hd : ∀ it it' o, core.iter.range.IteratorRange.next core.iter.range.StepU16 it = ok (none, it') → body (it, o) = ok (done o)) :
    loop body (⟨a, b⟩, out) ⦃ r => bytes r.val = x ++ (List.range' a.val (b.val - a.val)).flatMap f ⦄ := by
  refine span_loop steps16 body (fun k o => bytes o.val = x ++ (List.range' a.val (k - a.val)).flatMap f) _ a b out (by simp [hx]) ?_ ?_
  · intro j it it' o h1 h2 e h
    refine spec_mono (hs j it it' o h1 h2 e h) ?_
    rintro _ ⟨o', rfl, h'⟩
    exact .inl ⟨_, rfl, by rw [h', h, flat_succ f h1, List.append_assoc]⟩
  · intro it it' o e h
    rw [hd it it' o e]; exact (spec_ok _).2 ⟨_, rfl, by rwa [max_eq_right hab] at h⟩
end Refine.RimeEarned.FixedSet.Keygen
