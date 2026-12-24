import Refine.Ogive.Proof.Bytes.Frame
import Refine.Ogive.Proof.Bytes.Bits
import Refine.Ogive.Proof.Sets.Sets
/-! # Tools for key generation -/
noncomputable section
namespace Refine.Ogive.Keygen
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly AllRed read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns}

/-! ## Results -/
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
theorem try_then {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {r : Res α} {s : Step β} (h : Gave P r s)
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res γ)}
    {g : β → Step δ} (hb : ∀ e, f (.Break (.Err e)) = ok (.Err e))
    (hc : ∀ a b, s = .ok b → P a b → f (.Continue a) ⦃ (Gave Q · (g b)) ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ (Gave Q · (s >>= g)) ⦄ := by
  rcases h.cases with ⟨a, b, rfl, rfl, hp⟩ | ⟨e, rfl, rfl⟩
  · rw [branch_ok, bind_tc_ok]; exact hc a b rfl hp
  · rw [branch_err, bind_tc_ok, hb]; exact (spec_ok _).2 rfl
theorem gave_mono {α β : Type} {P Q : α → β → Prop} {r : Res α} {s : Step β} (h : Gave P r s)
    (hp : ∀ a b, s = .ok b → P a b → Q a b) : Gave Q r s := by
  rcases h.cases with ⟨a, b, rfl, rfl, c⟩ | ⟨e, rfl, rfl⟩
  exacts [hp a b rfl c, rfl]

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
theorem deref_nats {w : alloc.vec.Vec U16} {x : List ℕ} (h : nats w.val = x) : nats (alloc.vec.Vec.deref w).val = x := by
  rw [deref_val, h]
theorem empty_bytes : bytes (Array.to_slice (Std.Array.empty U8)).val = [] := rfl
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
    wipe.same a b ⦃ r => (r = true ↔ x = y) ⦄ := spec_mono (same_spec a b) fun r hr => by rw [hr, ha, hb, decide_eq_true_iff]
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
theorem slice_range {s : Slice U8} {x : Bytes} (h : bytes s.val = x) (a e : Usize) {n : ℕ} (hn : e.val = a.val + n) (he : e.val ≤ x.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := a, «end» := e }
      ⦃ r => bytes r.val = part x a.val n ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, part, ← bytes_drop, ← bytes_take]; simp [List.slice, hn]
theorem vec_to {v : alloc.vec.Vec U8} {b : Bytes} (h : bytes v.val = b) (n : Usize) (hn : n.val ≤ b.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) v { «end» := n } ⦃ r => bytes r.val = b.take n.val ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, ← bytes_take]; simp [List.slice]
theorem vec_part {v : alloc.vec.Vec U8} {b : Bytes} (h : bytes v.val = b) (a e : Usize) {n : ℕ} (hn : e.val = a.val + n) (he : e.val ≤ b.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := a, «end» := e } ⦃ r => bytes r.val = part b a.val n ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, part, ← bytes_drop, ← bytes_take]; simp [List.slice, hn]
theorem owned_length (v : List (alloc.vec.Vec U8)) : (owned v).length = v.length := by simp [owned]
theorem owned_get (v : List (alloc.vec.Vec U8)) {k : ℕ} (hk : k < v.length) : bytes v[k].val = (owned v)[k]! := by
  rw [getElem!_pos _ _ (by simpa [owned])]; simp [owned]
theorem owned_spec {l : Slice (alloc.vec.Vec U8)} {L : List Bytes} (h : owned l.val = L) (a : Usize) (ha : a.val < L.length) :
    Slice.index_usize l a ⦃ y => bytes y.val = L[a.val]! ⦄ := by
  subst h
  have := owned_length l.val
  step as ⟨y, hy⟩
  rw [hy, owned_get]
theorem owned_vec {v : alloc.vec.Vec (alloc.vec.Vec U8)} {L : List Bytes} (h : owned v.val = L) (a : Usize) (ha : a.val < L.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) v a ⦃ y => bytes y.val = L[a.val]! ⦄ := by
  subst h
  have := owned_length v.val
  step as ⟨y, hy⟩
  rw [hy, owned_get]
theorem nats_spec {l : Slice U16} {L : List ℕ} (h : nats l.val = L) (a : Usize) (ha : a.val < L.length) :
    Slice.index_usize l a ⦃ y => y.val = L[a.val] ⦄ := by
  subst h
  have : a.val < l.val.length := by simpa using ha
  step as ⟨y, hy⟩
  simp [hy, nats]
theorem nats_vec {l : alloc.vec.Vec U16} {L : List ℕ} (h : nats l.val = L) (a : Usize) (ha : a.val < L.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U16) l a ⦃ y => y.val = L[a.val] ⦄ := by
  subst h
  have : a.val < l.val.length := by simpa using ha
  step as ⟨y, hy⟩
  simp [hy, nats]
theorem flat_succ {α : Type} (f : ℕ → List α) {a k : ℕ} (h : a ≤ k) :
    (List.range' a (k + 1 - a)).flatMap f = (List.range' a (k - a)).flatMap f ++ f k := by
  rw [show k + 1 - a = k - a + 1 by omega, List.range'_concat, List.flatMap_append]
  simp [show a + (k - a) = k by omega]
theorem map_succ {α : Type} (f : ℕ → α) {a k : ℕ} (h : a ≤ k) :
    (List.range' a (k + 1 - a)).map f = (List.range' a (k - a)).map f ++ [f k] := by
  rw [show k + 1 - a = k - a + 1 by omega, List.range'_concat, List.map_append]
  simp [show a + (k - a) = k by omega]
theorem flat_len {α β : Type} {f : β → List α} {l : List β} {m : ℕ} (h : ∀ j ∈ l, (f j).length = m) : (l.flatMap f).length = m * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, h a (by simp), ih fun j hj => h j (by simp [hj])]; simp [Nat.mul_succ, Nat.add_comm]
theorem flat_most {α β : Type} {f : β → List α} {l : List β} {m : ℕ} (h : ∀ j ∈ l, (f j).length ≤ m) : (l.flatMap f).length ≤ m * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp); have := ih fun j hj => h j (by simp [hj])
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem flat_length {α : Type} {f : ℕ → List α} {a n m : ℕ} (h : ∀ j, a ≤ j → j < a + n → (f j).length = m) :
    ((List.range' a n).flatMap f).length = m * n := by
  rw [flat_len fun j hj => h j (List.mem_range'_1.1 hj).1 (List.mem_range'_1.1 hj).2, List.length_range']
theorem flat_le {α : Type} {f : ℕ → List α} {a n m : ℕ} (h : ∀ j, a ≤ j → j < a + n → (f j).length ≤ m) :
    ((List.range' a n).flatMap f).length ≤ m * n := by
  simpa using flat_most fun j hj => h j (List.mem_range'_1.1 hj).1 (List.mem_range'_1.1 hj).2
theorem map_at {α : Type} [Inhabited α] (f : ℕ → α) {T a : ℕ} (h : a < T) : ((List.range' 1 T).map f)[a]! = f (a + 1) := by
  rw [getElem!_pos _ _ (by simpa)]; simp [Nat.add_comm]
theorem length_at {L : List Bytes} {lens : List ℕ} (h : L.map List.length = lens) {a : ℕ} (ha : a < lens.length) :
    a < L.length ∧ (L[a]!).length = lens[a] := by
  subst h
  have : a < L.length := by simpa using ha
  exact ⟨this, by rw [getElem!_pos L a this]; simp⟩
/-- Entry k of a list of strings of one length, in their join. -/
theorem part_flat {β : Type} {f : β → Bytes} {l : List β} {m k : ℕ} (h : ∀ j ∈ l, (f j).length = m) (hk : k < l.length) :
    part (l.flatMap f) (m * k) m = f l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    have ha := h a (by simp)
    rcases k with _ | k
    · simp [part, ← ha]
    · rw [List.flatMap_cons, part, show m * (k + 1) = (f a).length + m * k by rw [ha]; ring, List.drop_append, List.drop_eq_nil_of_le (by omega),
        List.nil_append, Nat.add_sub_cancel_left]
      exact ih (fun j hj => h j (by simp [hj])) (by simpa using hk)

/-! ## Frames -/
theorem put (hX : Computes φ) {f hd l} (h : IsFrame f hd l) {y : Slice U8} {b : Bytes} (hy : bytes y.val = b) :
    frame.Framed.part f y ⦃ f' => IsFrame f' hd (l ++ [b]) ⦄ := hy ▸ part_spec hX h y
theorem put_word (hX : Computes φ) {f hd l} (h : IsFrame f hd l) (y : U16) {j : ℕ} (hy : y.val = j) :
    frame.Framed.word f y ⦃ f' => IsFrame f' hd (l ++ [le 2 j]) ⦄ := hy ▸ word_spec hX h y
theorem h_of (hX : Computes φ) {fm : params.Form} {F : Form} (e : form fm = F) (tag : String) {n : Usize} {l : List U8} {hl}
    (ht : bytes l = ascii tag := by decide) (h52 : tag.length ≤ 52 := by decide) :
    frame.h fm (Array.make n l hl).to_slice ⦃ f => IsFrame f (F.head ++ tag) [] ⦄ := e ▸ h_lit hX fm tag ht h52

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
    transcript.require w ⦃ (Gave (fun _ _ => True) · (need (∀ j ∈ List.range' 1 k, p j) .nobody)) ⦄ := by
  unfold transcript.require Names at *
  cases e : (List.range' 1 k).find? (¬ p ·) with
  | none =>
    rw [e] at h
    rw [if_pos (UScalar.eq_of_val_eq h), need_pos fun j hj => by simpa using List.find?_eq_none.1 e j hj]; exact (spec_ok _).2 trivial
  | some m =>
    rw [e] at h
    have hm := List.mem_of_find?_eq_some e
    have := (List.mem_range'_1.1 hm).1
    rw [if_neg fun c => by rw [c] at h; simp at h; omega, need_neg fun c => absurd (c m hm) (by simpa using List.find?_some e)]
    exact (spec_ok _).2 rfl
theorem all_ok {k : ℕ} {p : ℕ → Prop} {w z} (h : need (∀ j ∈ List.range' 1 k, p j) w = .ok z) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ k) : p j := by
  by_contra c
  rw [need_neg fun a => c (a j (List.mem_range'_1.2 ⟨h1, by omega⟩))] at h; cases h
theorem all_congr {k : ℕ} {p q : ℕ → Prop} {w} (h : ∀ j, 1 ≤ j → j ≤ k → (p j ↔ q j)) :
    need (∀ j ∈ List.range' 1 k, p j) w = need (∀ j ∈ List.range' 1 k, q j) w :=
  congrArg (need · w) (propext (forall₂_congr fun j hj => h j (List.mem_range'_1.1 hj).1 (by have := (List.mem_range'_1.1 hj).2; omega)))
theorem all_both {α : Type} {l : List ℕ} {p q : ℕ → Prop} {w} (g : Unit → Step α) : (need (∀ j ∈ l, p j ∧ q j) w >>= g) =
    (need (∀ j ∈ l, p j) w >>= fun _ => need (∀ j ∈ l, q j) w >>= g) := by
  by_cases a : ∀ j ∈ l, p j
  · by_cases b : ∀ j ∈ l, q j
    · rw [need_pos a, need_pos b, need_pos fun j h => ⟨a j h, b j h⟩]; rfl
    · rw [need_pos a, need_neg b, need_neg fun c => b fun j h => (c j h).2]; rfl
  · rw [need_neg a, need_neg fun c => a fun j h => (c j h).1]; rfl
theorem convict_spec {w : U16} {k : ℕ} {p : ℕ → Prop} (h : Names w k p) :
    transcript.convict w ⦃ (Gave (fun _ _ => True) · (blame (List.range' 1 k) p)) ⦄ := by
  unfold transcript.convict Names blame at *
  cases e : (List.range' 1 k).find? (¬ p ·) with
  | none => rw [e] at h; rw [if_pos (UScalar.eq_of_val_eq h)]; exact (spec_ok _).2 trivial
  | some m =>
    rw [e] at h
    have := (List.mem_range'_1.1 (List.mem_of_find?_eq_some e)).1
    rw [if_neg fun c => by rw [c] at h; simp at h; omega]
    exact (spec_ok _).2 (congrArg Why.party h)
theorem blame_ok {k : ℕ} {p : ℕ → Prop} {z} (h : blame (List.range' 1 k) p = .ok z) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ k) : p j := by
  unfold blame at h
  cases e : (List.range' 1 k).find? (¬ p ·) with
  | none => simpa using List.find?_eq_none.1 e j (List.mem_range'_1.2 ⟨h1, by omega⟩)
  | some m => rw [e] at h; cases h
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
/-- A loop over the entries of a list L that appends f of each. -/
theorem list_loop (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (f : ℕ → Bytes) (L : List ℕ) (n : Usize) (hn : n.val = L.length) (out : alloc.vec.Vec U8) {x : Bytes} (hx : bytes out.val = x)
    (hs : ∀ (m : Usize) it it' o (hm : m.val < L.length), nextOf it = ok (some m, it') → bytes o.val = x ++ (L.take m.val).flatMap f →
      body (it, o) ⦃ r => ∃ o', r = cont (it', o') ∧ bytes o'.val = bytes o.val ++ f L[m.val] ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) = ok (done o)) :
    loop body (⟨0#usize, n⟩, out) ⦃ r => bytes r.val = x ++ L.flatMap f ⦄ := by
  refine index_loop body (fun k o => bytes o.val = x ++ (L.take k).flatMap f) _ _ _ _ (by simp) (by simp [hx]) ?_ ?_
  · intro m it it' o hm e h
    refine spec_mono (hs m it it' o (by omega) e h) ?_
    rintro _ ⟨o', rfl, h'⟩
    exact ⟨_, rfl, by rw [h', h, List.take_succ_eq_append_getElem (by omega), List.flatMap_append]; simp⟩
  · intro it it' o e h
    rw [hd it it' o e]; exact (spec_ok _).2 ⟨_, rfl, by rwa [hn, List.take_length] at h⟩
end Refine.Ogive.Keygen
