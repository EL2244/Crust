import Refine.Stateless.Proof.KeysShape
import Refine.Stateless.Proof.Code
import Refine.Nunatak.Proof.ValuesBase
import Refine.Mldsa.Proof.Claim
import Rust.Std.SpecBits
/-! # Reading stored keys -/
noncomputable section
namespace Refine.Stateless.Stored
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nunatak_stateless
open Refine.Nunatak (RustTag set_at zeros slice_read vec_write Q_val at_array)

def u2 (l : List U8) (a : ℕ) : ℕ := (l[a]!).val + 256 * (l[a + 1]!).val
def u3 (l : List U8) (a : ℕ) : ℕ := (l[a]!).val + 256 * (l[a + 1]!).val + 65536 * (l[a + 2]!).val
def seg (l : List U8) (a n : ℕ) : List U8 := (l.drop a).take n
theorem push_at {T : Type} [Inhabited T] (l : List T) (x : T) (j : ℕ) : (l ++ [x])[j]! = if j = l.length then x else l[j]! := by
  split_ifs with c
  · simp [c]
  · rcases Nat.lt_or_gt_of_ne c with c | c
    · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left c]
    · simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (show (l ++ [x]).length ≤ j by simp; omega),
        List.getElem?_eq_none c.le]
/-- The count of parties below j other than me. -/
def slot (me j : ℕ) : ℕ := if j ≤ me then j else j - 1

theorem const {x : Result Usize} {n : ℕ} (h : x ⦃ r => r.val = n ⦄) : x ⦃ r => r.val = n ⦄ := h
theorem parties : params.PARTIES.val = 4 := by unfold params.PARTIES; rfl
theorem three : keys.VALUE_BYTES.val = 3 := by unfold keys.VALUE_BYTES; rfl
theorem two : keys.LOW_BYTES.val = 2 := by unfold keys.LOW_BYTES; rfl
theorem pk_len : params.PK_LEN.val = 1952 := by unfold params.PK_LEN; rfl
@[step] theorem piece_len : keys.PIECE_LEN ⦃ r => r.val = 2816 ⦄ := by
  have := nonce_len; have := commit_len
  unfold keys.PIECE_LEN; step*
@[step] theorem lasting_len : tags.LASTING ⦃ r => r.val = 2816 ⦄ := by
  have := poly_val
  have : params.KEY_POLYS.val = 11 := by unfold params.KEY_POLYS; rfl
  unfold tags.LASTING; step*
@[step] theorem tag_bytes : nunatak.tags.TAG_BYTES ⦃ r => r.val = 27 ⦄ := by
  have : nunatak.params.TAG_ROWS.val = 9 := by unfold nunatak.params.TAG_ROWS; rfl
  unfold nunatak.tags.TAG_BYTES; step*
@[step] theorem pk_at : keys.PK_AT ⦃ r => r.val = 353 ⦄ := by
  have := parties
  unfold keys.PK_AT; step*
@[step] theorem t0_at : keys.T0_AT ⦃ r => r.val = 2305 ⦄ := by
  have := pk_len
  unfold keys.T0_AT; step*
@[step] theorem pieces_at : keys.PIECES_AT ⦃ r => r.val = 5377 ⦄ := by
  have := two; have := commit_len
  unfold keys.PIECES_AT; step*
@[step] theorem tags_at : keys.TAGS_AT ⦃ r => r.val = 30721 ⦄ := by
  have := three; have := parties
  unfold keys.TAGS_AT; step*
theorem marks_len : keys.MARKS.val = 4 := by unfold keys.MARKS; rfl
theorem name_bytes : link.NAME_BYTES.val = 64 := by unfold link.NAME_BYTES; rfl
@[step] theorem set_bytes : keys.SET_BYTES ⦃ r => r.val = 76032 ⦄ := by unfold keys.SET_BYTES; step*
@[step] theorem names_len : keys.NAMES ⦃ r => r.val = 256 ⦄ := by
  have := parties; have := name_bytes
  unfold keys.NAMES; step*
@[step] theorem tail_len : keys.TAIL ⦃ r => r.val = 68 ⦄ := by unfold keys.TAIL; step*
@[step] theorem encoded_len : keys.ENCODED_LEN ⦃ r => r.val = 258885 ⦄ := by
  have := parties
  unfold keys.ENCODED_LEN; step*
@[step] theorem longest : keys.LONGEST ⦃ r => r.val = 487241 ⦄ := by
  have := parties; have := marks_len
  unfold keys.LONGEST; step*
theorem forms : keys.NEITHER.val = 0 ∧ keys.LOWER.val = 1 ∧ keys.HIGHER.val = 2 ∧ keys.BOTH.val = 3 ∧ keys.SHARED.val = 4 := by
  unfold keys.NEITHER keys.LOWER keys.HIGHER keys.BOTH keys.SHARED; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem rank_eq : rank = slot := rfl
/-- The lower and the higher giver for the verifier w at the party me. -/
def lower (me w : ℕ) : ℕ := ((List.range 4).filter fun g => g ≠ me ∧ g ≠ w)[0]!
def higher (me w : ℕ) : ℕ := ((List.range 4).filter fun g => g ≠ me ∧ g ≠ w)[1]!
theorem givers_are {me w : ℕ} (hme : me < 4) (hw : w < 4) (ne : w ≠ me) : lower me w < higher me w ∧ higher me w < 4 ∧
    lower me w ≠ me ∧ lower me w ≠ w ∧ higher me w ≠ me ∧ higher me w ≠ w ∧ 2 * lower me w + me + w < 6 ∧
    ¬ 2 * higher me w + me + w < 6 ∧ ∀ g < 4, g ≠ me → g ≠ w → g = lower me w ∨ g = higher me w := by
  interval_cases me <;> interval_cases w <;> first | exact absurd rfl ne | decide

@[step] theorem below_spec (a b : U32) (ha : a.val < 2 ^ 31) (hb : b.val < 2 ^ 31) :
    keys.below a b ⦃ r => r.val = if a.val < b.val then 1 else 0 ⦄ := by
  unfold keys.below
  step as ⟨i, ei⟩
  step as ⟨r, er⟩
  rw [er, ei, ← top_of_sub (k := 31) rfl ha hb]; rfl
theorem flag {o f x n : U32} {c : Prop} [Decidable c] (hf : f.val = if c then 1 else 0) (hx : x = 1#u32 ^^^ f)
    (hn : n = o ||| x) : n.val = 0 ↔ o.val = 0 ∧ c := by
  rw [hn, UScalar.val_or, Nat.or_eq_zero_iff, hx, UScalar.val_xor, hf]
  split <;> simp [*]
theorem u3_lt (l : List U8) (a : ℕ) : u3 l a < 2 ^ 24 := by
  have := (l[a]!).hBounds; have := (l[a + 1]!).hBounds; have := (l[a + 2]!).hBounds
  simp only [u3, UScalarTy.numBits] at *; omega
theorem u2_lt (l : List U8) (a : ℕ) : u2 l a < 2 ^ 16 := by
  have := (l[a]!).hBounds; have := (l[a + 1]!).hBounds
  simp only [u2, UScalarTy.numBits] at *; omega
theorem wide (x : U8) : (UScalar.cast .U32 x).val = x.val := by
  have := x.hBounds
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits] at *; omega)
@[step] theorem value_at_spec (b : Slice U8) (a : Usize) (h : a.val + 3 ≤ b.val.length) :
    keys.value_at b a ⦃ r => r.val = u3 b.val a.val ⦄ := by
  have := b.property
  unfold keys.value_at
  step with slice_read as ⟨x, ex⟩
  step as ⟨x', ex'⟩
  step as ⟨i, ei⟩
  step with slice_read as ⟨y, ey⟩
  step as ⟨y', ey'⟩
  have hx := x.hBounds; have hy := y.hBounds
  simp only [UScalarTy.numBits] at hx hy
  step as ⟨s, es⟩
  step as ⟨o, eo⟩
  step as ⟨j, ej⟩
  step with slice_read as ⟨z, ez⟩
  step as ⟨z', ez'⟩
  have hz := z.hBounds
  simp only [UScalarTy.numBits] at hz
  step as ⟨w, ew⟩
  have e1 : s.val = y.val * 2 ^ 8 := by
    rw [es, ey', wide, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  have e2 : w.val = z.val * 2 ^ 16 := by
    rw [ew, ez', wide, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  have e3 : o.val = x.val + y.val * 2 ^ 8 := by
    rw [eo, or_high (k := 8) (by rw [ex', wide]; omega) e1, ex', wide]
  rw [or_high (k := 16) (by omega) e2, e3, u3, ← ei, ← ej, ← ex, ← ey, ← ez]; omega

theorem read_values_spec (b : Slice U8) (a n : Usize) (h : a.val + 3 * n.val ≤ b.val.length) :
    keys.read_values b a n ⦃ v o => v.val.length = n.val ∧ (∀ i < n.val, (v.val[i]!).val = u3 b.val (a.val + 3 * i)) ∧
      (o.val = 0 ↔ ∀ i < n.val, u3 b.val (a.val + 3 * i) < q) ⦄ := by
  have := b.property; have := three; have := Q_val
  unfold keys.read_values keys.read_values_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec U32 × U32) => x.1.val.length = k ∧
    (∀ i < k, (x.1.val[i]!).val = u3 b.val (a.val + 3 * i)) ∧ (x.2.val = 0 ↔ ∀ i < k, u3 b.val (a.val + 3 * i) < q))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨v, o⟩ hi e ⟨h1, h2, h3⟩
    simp only [keys.read_values_loop.body, e, bind_tc_ok]
    dsimp only at h1 h2 h3
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨x, ex⟩
    have hx := u3_lt b.val i2.val
    step as ⟨f, ef⟩
    step as ⟨g, eg⟩
    step as ⟨o', eo⟩
    step as ⟨v', ev⟩
    have ea : i2.val = a.val + 3 * i.val := by rw [e2, e1, three]
    refine ⟨_, rfl, by simp [ev, h1], fun j hj => ?_, ?_⟩
    · rw [ev]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · rw [← h2 j c]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (h1 ▸ c)]
      · rw [← ea, ← ex, ← h1]; simp
    · rw [flag ef (UScalar.eq_of_val_eq eg) (UScalar.eq_of_val_eq eo), h3, Nat.forall_lt_succ_right, ex, ea, Q_val]
  · rintro it it' ⟨v, o⟩ e h
    simp only [keys.read_values_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem tag_row (b : Slice U8) (a k : Usize) (o : U32) (t : RustTag) (h : a.val + 27 * k.val + 27 ≤ b.val.length) :
    keys.read_tags_loop0_loop0 ⟨0#usize, nunatak.params.TAG_ROWS⟩ b a o k t ⦃ o' t' =>
      (∀ r < 9, (t'.val[r]!).val = u3 b.val (a.val + 27 * k.val + 3 * r)) ∧
      (o'.val = 0 ↔ o.val = 0 ∧ ∀ r < 9, u3 b.val (a.val + 27 * k.val + 3 * r) < q) ⦄ := by
  have := b.property; have := three; have := Q_val
  have rows : nunatak.params.TAG_ROWS.val = 9 := by unfold nunatak.params.TAG_ROWS; rfl
  unfold keys.read_tags_loop0_loop0
  refine index_loop _ (fun n (x : U32 × RustTag) => (∀ r < n, (x.2.val[r]!).val = u3 b.val (a.val + 27 * k.val + 3 * r)) ∧
    (x.1.val = 0 ↔ o.val = 0 ∧ ∀ r < n, u3 b.val (a.val + 27 * k.val + 3 * r) < q)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro r it it' ⟨o', t'⟩ hi e ⟨h2, h3⟩
    simp only [keys.read_tags_loop0_loop0.body, e, bind_tc_ok]
    dsimp only at h2 h3
    rw [rows] at hi
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have ea : i4.val = a.val + 27 * k.val + 3 * r.val := by rw [e4, e2, e1, e0, e3, three]
    step as ⟨x, ex⟩
    step as ⟨t1, et⟩
    step with at_array as ⟨y, ey⟩
    have exy : y = x := by rw [ey, et, Std.Array.set_val_eq, set_at _ _ _ _ (by simpa using hi), if_pos rfl]
    have hx := u3_lt b.val i4.val
    subst exy
    step as ⟨f, ef⟩
    step as ⟨g, eg⟩
    step as ⟨o'', eo⟩
    refine ⟨_, rfl, fun j hj => ?_, ?_⟩
    · rw [et, Std.Array.set_val_eq, set_at _ _ _ _ (by simpa using hi)]
      split_ifs with c
      · rw [ex, ea, c]
      · exact h2 j (by omega)
    · rw [flag ef (UScalar.eq_of_val_eq eg) (UScalar.eq_of_val_eq eo), h3, Nat.forall_lt_succ_right, ex, ea, Q_val, and_assoc]
  · rintro it it' ⟨o', t'⟩ e h
    simp only [keys.read_tags_loop0_loop0.body, e, bind_tc_ok]
    rw [rows] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem read_tags_spec (b : Slice U8) (a : Usize) (h : a.val + 76032 ≤ b.val.length) :
    keys.read_tags b a ⦃ v o => v.val.length = 2816 ∧
      (∀ k < 2816, ∀ r < 9, ((v.val[k]!).val[r]!).val = u3 b.val (a.val + 27 * k + 3 * r)) ∧
      (o.val = 0 ↔ ∀ k < 2816, ∀ r < 9, u3 b.val (a.val + 27 * k + 3 * r) < q) ⦄ := by
  have := b.property
  unfold keys.read_tags keys.read_tags_loop0
  step as ⟨n, en⟩
  step as ⟨m, em⟩
  refine index_loop _ (fun n (x : alloc.vec.Vec RustTag × U32) => x.1.val.length = n ∧
    (∀ k < n, ∀ r < 9, ((x.1.val[k]!).val[r]!).val = u3 b.val (a.val + 27 * k + 3 * r)) ∧
    (x.2.val = 0 ↔ ∀ k < n, ∀ r < 9, u3 b.val (a.val + 27 * k + 3 * r) < q)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨v, o⟩ hi e ⟨h1, h2, h3⟩
    simp only [keys.read_tags_loop0.body, e, bind_tc_ok]
    dsimp only at h1 h2 h3
    step with tag_row b a k o _ (by omega) as ⟨o', t, e1, e2⟩
    step as ⟨v', ev⟩
    refine ⟨_, rfl, by simp [ev, h1], fun j hj => ?_, by rw [e2, h3, Nat.forall_lt_succ_right (n := k.val)]⟩
    rw [ev, push_at, h1]
    split_ifs with c
    exacts [c ▸ e1, h2 j (by omega)]
  · rintro it it' ⟨v, o⟩ e h
    simp only [keys.read_tags_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, em ▸ h⟩
theorem signed (v : U32) (h : v.val < 2 ^ 16) :
    (UScalar.hcast .I32 (core.num.U32.wrapping_sub 4096#u32 v)).val = 4096 - (v.val : ℤ) := by
  have e : (core.num.U32.wrapping_sub 4096#u32 v).val = (4096 + (2 ^ 32 - v.val)) % 2 ^ 32 := by
    simp [U32.size, U32.numBits]
  rw [UScalar.hcast_val_eq, e]
  simp only [IScalarTy.numBits, Int.bmod]
  split <;> omega
theorem read_low_spec (b : Slice U8) (h : 5377 ≤ b.val.length) :
    keys.read_low b ⦃ t o => t.val.length = 1536 ∧ (∀ i < 1536, (t.val[i]!).val = 4096 - (u2 b.val (2305 + 2 * i) : ℤ)) ∧
      (o.val = 0 ↔ ∀ i < 1536, u2 b.val (2305 + 2 * i) < 8192) ⦄ := by
  have := b.property; have hc := commit_len
  unfold keys.read_low keys.read_low_loop
  step as ⟨z, ez⟩
  refine index_loop _ (fun n (x : alloc.vec.Vec I32 × U32) => x.1.val.length = 1536 ∧
    (∀ i < n, (x.1.val[i]!).val = 4096 - (u2 b.val (2305 + 2 * i) : ℤ)) ∧
    (x.2.val = 0 ↔ ∀ i < n, u2 b.val (2305 + 2 * i) < 8192)) _ _ _ _ (by simp) ⟨by rw [ez, List.length_replicate, hc], by simp⟩ ?_ ?_
  · rintro i it it' ⟨t, o⟩ hi e ⟨h1, h2, h3⟩
    simp only [keys.read_low_loop.body, e, bind_tc_ok]
    dsimp only at h1 h2 h3
    rw [hc] at hi
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with slice_read as ⟨x, ex⟩
    step as ⟨x', ex'⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step with slice_read as ⟨y, ey⟩
    step as ⟨y', ey'⟩
    have hx := x.hBounds; have hy := y.hBounds
    simp only [UScalarTy.numBits] at hx hy
    step as ⟨s, es⟩
    step as ⟨w, ew⟩
    step as ⟨v, ev⟩
    have e10 : s.val = y.val * 2 ^ 8 := by
      rw [es, ey', wide, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
    have e11 : v.val = u2 b.val (2305 + 2 * i.val) := by
      rw [ev, ew, or_high (k := 8) (by rw [ex', wide]; omega) e10, ex', wide, u2, ex, ey,
        show i3.val = 2305 + 2 * i.val by omega, show i9.val = 2305 + 2 * i.val + 1 by omega]; omega
    have hv := u2_lt b.val (2305 + 2 * i.val)
    step as ⟨f, ef⟩
    step as ⟨g, eg⟩
    step as ⟨o', eo⟩
    step as ⟨d, ed⟩
    step with vec_write as ⟨_, back, _, eb⟩
    step as ⟨n, en⟩
    refine ⟨_, rfl, by simp [eb, h1], fun j hj => ?_, ?_⟩
    · rw [eb, set_at _ _ _ _ (by omega)]
      split_ifs with c
      · rw [en, ed, signed v (by omega), e11, c]
      · exact h2 j (by omega)
    · rw [flag ef (UScalar.eq_of_val_eq eg) (UScalar.eq_of_val_eq eo), h3, Nat.forall_lt_succ_right, e11]
  · rintro it it' ⟨t, o⟩ e h
    simp only [keys.read_low_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hc ▸ h⟩
@[step] theorem nonzero_spec (k : Std.Array U8 32#usize) :
    keys.nonzero k ⦃ r => r.val = 0 ↔ ∀ i < 32, (k.val[i]!).val = 0 ⦄ := by
  unfold keys.nonzero keys.nonzero_loop
  have key := index_loop (fun x : Span × U32 => keys.nonzero_loop.body k x.1 x.2)
    (fun n x => x.val < 2 ^ 8 ∧ (x.val = 0 ↔ ∀ i < n, (k.val[i]!).val = 0))
    (fun x => x.val < 2 ^ 8 ∧ (x.val = 0 ↔ ∀ i < 32, (k.val[i]!).val = 0)) 0#usize 32#usize 0#u32 (by simp) (by simp) ?_ ?_
  · step with key as ⟨x, h1, h2⟩
    step as ⟨i, ei⟩
    step as ⟨r, er⟩
    have z : (0#u32).val = 0 := rfl
    rw [er, ei, ← h2, show (core.num.U32.wrapping_sub 0#u32 x).val >>> 31 = _ from top_of_sub (k := 31) rfl (by simp) (by omega)]
    split <;> omega
  · intro i it it' x hi e ⟨h1, h2⟩
    simp only [keys.nonzero_loop.body, e, bind_tc_ok]
    step with at_array as ⟨y, ey⟩
    step as ⟨y', ey'⟩
    step as ⟨z, ez⟩
    have hy := y.hBounds
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [ez, UScalar.val_or, ey', wide]; exact Nat.or_lt_two_pow h1 hy
    · rw [ez, UScalar.val_or, Nat.or_eq_zero_iff, h2, Nat.forall_lt_succ_right, ey', wide, ey]
  · intro it it' x e h
    simp only [keys.nonzero_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem below_any (a b : U32) :
    keys.below a b ⦃ r => a.val < 2 ^ 31 → b.val < 2 ^ 31 → r.val = if a.val < b.val then 1 else 0 ⦄ := by
  unfold keys.below
  step as ⟨i, ei⟩
  step as ⟨r, er⟩
  rw [er, ei, ← top_of_sub (k := 31) rfl ‹a.val < 2 ^ 31› ‹b.val < 2 ^ 31›]; rfl
theorem t1_at_spec (pk : Slice U8) (i : Usize) (l : pk.val.length = 1952) (hi : i.val < 1536) :
    keys.t1_at pk i ⦃ r => r.val = Nunatak.bitsAt 10 (bytes pk.val) 32 i.val ⦄ := by
  unfold keys.t1_at
  step as ⟨bit, eb⟩
  step as ⟨a, ea⟩
  step as ⟨p, ep⟩
  step with slice_read as ⟨x, ex⟩
  step as ⟨x', ex'⟩
  step as ⟨p', ep'⟩
  step with slice_read as ⟨y, ey⟩
  step as ⟨y', ey'⟩
  have hx := x.hBounds; have hy := y.hBounds
  simp only [UScalarTy.numBits] at hx hy
  step as ⟨s, es⟩
  step as ⟨w, ew⟩
  step as ⟨m, em⟩
  step as ⟨z, ez⟩
  have e1 : s.val = y.val * 2 ^ 8 := by
    rw [es, ey', wide, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  have e2 : w.val = x.val + y.val * 2 ^ 8 := by rw [ew, or_high (k := 8) (by rw [ex', wide]; omega) e1, ex', wide]
  have d (k : ℕ) (hk : k < 2) : number ((bytes pk.val).drop 32) / 256 ^ a.val / 256 ^ k % 256 = (pk.val[32 + a.val + k]!).val := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nunatak.number_digit _ _ (by simp; omega), ← bang _ _ (by omega)]
    simp [bytes, Nat.add_assoc]
  have d0 := d 0 (by omega); have d1 := d 1 (by omega)
  rw [and_low (k := 10) rfl, ez, Nat.shiftRight_eq_div_pow, Nunatak.bitsAt,
    show 2 ^ (10 * i.val) = 256 ^ a.val * 2 ^ m.val by
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega,
    ← Nat.div_div_eq_div_mul, ← Nunatak.window_mod (number _ / 256 ^ a.val) 16 m.val 10 (by omega)]
  congr 2
  rw [e2, ex, ey, ep', ep, ← d1, show 32 + a.val = 32 + a.val + 0 from rfl, ← d0]
  omega
theorem t_outside_spec (pk : Slice U8) (t : Slice I32) (l : pk.val.length = 1952) (lt : t.val.length = 1536) :
    keys.t_outside pk t ⦃ o => (∀ i < 1536, -4096 < (t.val[i]!).val ∧ (t.val[i]!).val ≤ 4096) → (o.val = 0 ↔ ∀ i < 1536,
      0 ≤ 8192 * (Nunatak.bitsAt 10 (bytes pk.val) 32 i : ℤ) + (t.val[i]!).val ∧
      8192 * (Nunatak.bitsAt 10 (bytes pk.val) 32 i : ℤ) + (t.val[i]!).val < q) ⦄ := by
  have hc := commit_len; have := Q_val
  unfold keys.t_outside keys.t_outside_loop
  refine index_loop _ (fun n (o : U32) => (∀ i < 1536, -4096 < (t.val[i]!).val ∧ (t.val[i]!).val ≤ 4096) → (o.val = 0 ↔ ∀ i < n,
    0 ≤ 8192 * (Nunatak.bitsAt 10 (bytes pk.val) 32 i : ℤ) + (t.val[i]!).val ∧
    8192 * (Nunatak.bitsAt 10 (bytes pk.val) 32 i : ℤ) + (t.val[i]!).val < q)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e hI
    simp only [keys.t_outside_loop.body, e, bind_tc_ok]
    rw [hc] at hi
    step with t1_at_spec pk i l hi as ⟨u, eu⟩
    have bu := Nunatak.bitsAt_lt 10 (bytes pk.val) 32 i.val
    step as ⟨s, es⟩
    step with slice_read as ⟨x, ex⟩
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    step as ⟨w, ew⟩
    step with below_any as ⟨f, ef⟩
    step as ⟨b, eb⟩
    step with below_any as ⟨g, eg⟩
    step as ⟨g', eg'⟩
    step as ⟨h, eh⟩
    step as ⟨o', eo⟩
    refine ⟨_, rfl, fun r => ?_⟩
    have rx := ex ▸ r _ hi
    have e1 : s.val = u.val * 2 ^ 13 := by
      rw [es, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
    have e2 : y.val = x.val + 4096 := by
      rw [ey]; simp only [core.num.I32.wrapping_add_val_eq, I32.size, I32.numBits, IScalarTy.numBits, Int.bmod]
      simp; split <;> omega
    have e3 : (z.val : ℤ) = x.val + 4096 := by
      rw [ez, IScalar.hcast_val_eq, e2]; simp only [UScalarTy.numBits]; omega
    have e4 : w.val = s.val + z.val := by
      rw [ew]; simp [U32.size, U32.numBits]; omega
    rw [eo, UScalar.val_or, Nat.or_eq_zero_iff, hI r, Nat.forall_lt_succ_right, eh, UScalar.val_or, Nat.or_eq_zero_iff, eg',
      UScalar.val_xor, ef (by omega) (by simp), eg (by omega) (by omega), ← ex, ← eu]
    refine and_congr_right fun _ => ?_
    have z4 : (4096#u32).val = 4096 := rfl
    simp only [q]
    split_ifs <;> simp <;> omega
  · rintro it it' o e hI
    simp only [keys.t_outside_loop.body, e, bind_tc_ok]
    rw [hc] at hI
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

/-! ## The secrets -/

theorem range_spec (b : Slice U8) (i j : Usize) (h : i.val ≤ j.val ∧ j.val ≤ b.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨i, j⟩ b ⦃ s =>
      s.val = seg b.val i.val (j.val - i.val) ⦄ := by
  step as ⟨s, es⟩
  rw [es, seg, List.slice]
theorem seg_length {l : List U8} {a n : ℕ} (h : a + n ≤ l.length) : (seg l a n).length = n := by simp [seg]; omega
theorem copied {N : Usize} (x : Std.Array U8 N) (s : Slice U8) (h : s.val.length = N.val) : (x.from_slice s).val = s.val := by
  simp [Std.Array.from_slice, h]
theorem keys_loop (b : Slice U8) (a c : Std.Array (Std.Array U8 32#usize) 4#usize) (h : 353 ≤ b.val.length) :
    keys.Keys.read_secrets_loop0 ⟨0#usize, params.PARTIES⟩ a c b ⦃ a' c' => ∀ j < 4,
      (a'.val[j]!).val = seg b.val (65 + 32 * j) 32 ∧ (c'.val[j]!).val = seg b.val (193 + 32 * j) 32 ⦄ := by
  have hp := parties
  unfold keys.Keys.read_secrets_loop0
  refine index_loop _ (fun n (x : Std.Array (Std.Array U8 32#usize) 4#usize × Std.Array (Std.Array U8 32#usize) 4#usize) =>
    ∀ j < n, (x.1.val[j]!).val = seg b.val (65 + 32 * j) 32 ∧ (x.2.val[j]!).val = seg b.val (193 + 32 * j) 32) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro j it it' ⟨a, c⟩ hj e hI
    simp only [keys.Keys.read_secrets_loop0.body, e, bind_tc_ok]
    dsimp only at hI
    rw [hp] at hj
    step as ⟨x, back, ex, eb⟩
    step as ⟨s, sb, es, esb⟩
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with range_spec b i1 i3 (by omega) as ⟨s1, f1⟩
    rw [show i3.val - i1.val = 32 by omega, show i1.val = 65 + 32 * j.val by omega] at f1
    have l1 : s1.val.length = 32 := f1 ▸ seg_length (by omega)
    step as ⟨s2, f2⟩
    step as ⟨y, back', ey, eb'⟩
    step as ⟨s3, sb', es', esb'⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step with range_spec b i5 i7 (by omega) as ⟨s4, f4⟩
    rw [show i7.val - i5.val = 32 by omega, show i5.val = 193 + 32 * j.val by omega] at f4
    have l4 : s4.val.length = 32 := f4 ▸ seg_length (by omega)
    step as ⟨s5, f5⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    simp only [eb, eb', esb, esb', f2, f5, Std.Array.set_val_eq]
    rw [set_at _ _ _ _ (by simpa using hj), set_at _ _ _ _ (by simpa using hj)]
    split_ifs with w
    · rw [copied _ _ l1, copied _ _ l4, f1, f4, w]; exact ⟨rfl, rfl⟩
    · exact hI k (by omega)
  · rintro it it' ⟨a, c⟩ e hI
    simp only [keys.Keys.read_secrets_loop0.body, e, bind_tc_ok]
    rw [hp] at hI
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
theorem spec_ite {α : Type} {c : Prop} [Decidable c] {x y : Result α} {P : α → Prop} (h : c → x ⦃ r => P r ⦄)
    (h' : ¬ c → y ⦃ r => P r ⦄) : (if c then x else y) ⦃ r => P r ⦄ := by
  split_ifs with w
  exacts [h w, h' w]
theorem givers_spec (p w : Usize) (hp : p.val < 4) (hw : w.val < 4) (ne : w.val ≠ p.val) :
    keys.givers p w ⦃ g => (g.val[0]!).val = lower p.val w.val ∧ (g.val[1]!).val = higher p.val w.val ⦄ := by
  have h4 := parties
  unfold keys.givers keys.givers_loop
  refine index_loop _ (fun k (x : Std.Array Usize 2#usize × Usize) =>
    let l := (List.range k).filter fun g => g ≠ p.val ∧ g ≠ w.val
    k ≤ 4 ∧ x.2.val = l.length ∧ ∀ i < l.length, (x.1.val[i]!).val = l[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro g it it' ⟨a, n⟩ hg e ⟨-, h1, h2⟩
    simp only [keys.givers_loop.body, e, bind_tc_ok]
    dsimp only at h1 h2
    rw [h4] at hg
    have skip (c : ¬ (g.val ≠ p.val ∧ g.val ≠ w.val)) : ((List.range (g.val + 1)).filter fun g => g ≠ p.val ∧ g ≠ w.val) =
        (List.range g.val).filter fun g => g ≠ p.val ∧ g ≠ w.val := by
      rw [List.range_succ, List.filter_append, List.filter_singleton, decide_eq_false c]; simp
    refine spec_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, by omega, by rw [skip (by scalar_tac)]; exact ⟨h1, h2⟩⟩
    refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 ⟨_, rfl, by omega, by rw [skip (by scalar_tac)]; exact ⟨h1, h2⟩⟩
    have c' : g.val ≠ p.val ∧ g.val ≠ w.val := by scalar_tac
    have take : ((List.range (g.val + 1)).filter fun g => g ≠ p.val ∧ g ≠ w.val) =
        ((List.range g.val).filter fun g => g ≠ p.val ∧ g ≠ w.val) ++ [g.val] := by
      rw [List.range_succ, List.filter_append, List.filter_singleton, decide_eq_true c']; rfl
    have small : n.val < 2 := by
      rw [h1]; obtain ⟨c1, c2⟩ := c'
      generalize g.val = x at *; generalize p.val = y at *; generalize w.val = z at *
      interval_cases x <;> interval_cases y <;> interval_cases z <;> first | decide | omega
    rw [if_pos (by scalar_tac)]
    step as ⟨a', ea⟩
    step as ⟨n', en⟩
    refine ⟨_, rfl, by omega, by rw [take, List.length_append, ← h1]; exact en, fun i hi => ?_⟩
    rw [take] at hi ⊢
    rw [ea, Std.Array.set_val_eq, set_at _ _ _ _ (by simpa using small), push_at, ← h1]
    split_ifs with u
    exacts [rfl, h2 i (by rw [List.length_append, ← h1, List.length_singleton] at hi; omega)]
  · rintro it it' ⟨a, n⟩ e ⟨-, h1, h2⟩
    simp only [keys.givers_loop.body, e, bind_tc_ok]
    rw [h4] at h2
    have two : ((List.range 4).filter fun g => g ≠ p.val ∧ g ≠ w.val).length = 2 := by
      generalize p.val = y at *; generalize w.val = z at *
      interval_cases y <;> interval_cases z <;> first | decide | omega
    exact (spec_ok _).2 ⟨_, rfl, h2 0 (by omega), h2 1 (by omega)⟩
theorem slot_succ (me j : ℕ) : slot me (j + 1) = if j = me then slot me j else slot me j + 1 := by
  unfold slot; split_ifs <;> omega
theorem pieces_loop (b : Slice U8) (me : Usize) (a : Std.Array (alloc.vec.Vec U32) 4#usize) (bad w : U32) (p : Usize)
    (hb : bad = w) (hp : p.val = 5377) (hme : me.val < 4) (h : 30721 ≤ b.val.length) :
    keys.Keys.read_secrets_loop2 ⟨0#usize, params.PARTIES⟩ me a b bad p ⦃ a' o =>
      a'.val[me.val]! = a.val[me.val]! ∧ (∀ j < 4, j ≠ me.val → (a'.val[j]!).val.length = 2816 ∧
        ∀ i < 2816, ((a'.val[j]!).val[i]!).val = u3 b.val (5377 + 8448 * slot me.val j + 3 * i)) ∧
      (o.val = 0 ↔ w.val = 0 ∧ ∀ j < 4, j ≠ me.val → ∀ i < 2816, u3 b.val (5377 + 8448 * slot me.val j + 3 * i) < q) ⦄ := by
  have h4 := parties; have := three; have := b.property
  subst hb
  unfold keys.Keys.read_secrets_loop2
  refine index_loop _ (fun n (x : Std.Array (alloc.vec.Vec U32) 4#usize × U32 × Usize) =>
    x.2.2.val = 5377 + 8448 * slot me.val n ∧ x.1.val[me.val]! = a.val[me.val]! ∧
    (∀ j < n, j ≠ me.val → (x.1.val[j]!).val.length = 2816 ∧
      ∀ i < 2816, ((x.1.val[j]!).val[i]!).val = u3 b.val (5377 + 8448 * slot me.val j + 3 * i)) ∧
    (x.2.1.val = 0 ↔ bad.val = 0 ∧ ∀ j < n, j ≠ me.val → ∀ i < 2816, u3 b.val (5377 + 8448 * slot me.val j + 3 * i) < q))
    _ _ _ _ (by simp) (by simp [slot, hp]) ?_ ?_
  · rintro j it it' ⟨x, o, s⟩ hj e ⟨h1, h2, h3, h5⟩
    simp only [keys.Keys.read_secrets_loop2.body, e, bind_tc_ok]
    dsimp only at h1 h2 h3 h5
    rw [h4] at hj
    refine spec_ite (fun c => ?_) fun c => ?_
    · have ne : j.val ≠ me.val := by scalar_tac
      have sl : slot me.val j.val ≤ 2 := by unfold slot; split <;> omega
      step as ⟨n, en⟩
      step with read_values_spec b s n (by omega) as ⟨v, f, l, ev, ef⟩
      step
      step as ⟨_, back, _, eb⟩
      step as ⟨x', ex⟩
      step as ⟨o', eo⟩
      step as ⟨n', en'⟩
      step as ⟨m, em⟩
      step as ⟨s', es⟩
      have at' (k : ℕ) : x'.val[k]! = if k = j.val then v else x.val[k]! := by
        simp_all only [Std.Array.set_val_eq, List.set_set, Std.Array.set_getElem_eq]
        exact set_at _ _ _ _ (by simpa using hj)
      rw [en, h1] at ev ef
      refine ⟨_, rfl, by rw [slot_succ, if_neg ne]; dsimp only; rw [es, em, en', three, h1]; omega,
        by rw [at', if_neg ne.symm, h2], fun k hk hk' => ?_, ?_⟩
      · rw [at']; split_ifs with c
        exacts [c ▸ ⟨en ▸ l, ev⟩, h3 k (by omega) hk']
      · rw [eo, UScalar.val_or, Nat.or_eq_zero_iff, h5, ef, Nat.forall_lt_succ_right (n := j.val), and_assoc]; simp [ne]
    · have eq : j.val = me.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, by rw [slot_succ, if_pos eq]; exact h1, h2, fun k hk hk' => h3 k (by omega) hk', ?_⟩
      rw [h5, Nat.forall_lt_succ_right (n := j.val)]; simp [eq]
  · rintro it it' ⟨x, o, s⟩ e hI
    simp only [keys.Keys.read_secrets_loop2.body, e, bind_tc_ok]
    rw [h4] at hI
    exact (spec_ok _).2 ⟨_, rfl, hI.2⟩

end Refine.Stateless.Stored
