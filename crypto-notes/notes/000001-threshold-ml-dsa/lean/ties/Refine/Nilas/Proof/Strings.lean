import Refine.Nilas.Statement.Parts
import Rust.Std.Spec

/-! # Numbers, signer sets and terms on bytes -/

namespace Refine.Nilas
open Aeneas Aeneas.Std Result ControlFlow Common Rust nilas

/-! ## Lists of bytes and numbers -/

@[simp] theorem le_len (n x : ℕ) : (Nilas.le n x).length = n := by simp [Nilas.le]

theorem le_one (x : ℕ) : Nilas.le 1 x = [Fin.ofNat 256 x] := by simp [Nilas.le]

theorem le_take_succ (n x k : ℕ) (hk : k < n) :
    (Nilas.le n x).take (k + 1) = (Nilas.le n x).take k ++ [Fin.ofNat 256 (x / 256 ^ k)] := by
  simp only [Nilas.le]
  rw [List.take_add_one, List.getElem?_ofFn]
  simp [hk]

/-- The model's and the library's little-endian bytes are one function. -/
theorem le_eq (n k : ℕ) : Nilas.le n k = Rust.le n k :=
  List.ext_getElem (by simp) fun i _ _ => by simp [Nilas.le, Rust.le]

theorem le_number (y : Bytes) : Nilas.le y.length (number y) = y := by
  rw [le_eq]
  induction y with
  | nil => rfl
  | cons a y ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number y) / 256 = number y by omega, ih]
    exact congrArg (· :: y) (Fin.ext (show (a.val + 256 * number y) % 256 = a.val by omega))

/-- A cast to u8 keeps the low byte. -/
theorem byte_cast {ty : UScalarTy} (x : UScalar ty) : bytes [UScalar.cast .U8 x] = Nilas.le 1 x.val := by
  simp only [bytes, List.map_cons, List.map_nil, le_one, List.cons.injEq, and_true]
  exact Fin.ext (UScalar.cast_val_eq .U8 x)

theorem number_take_succ (x : Bytes) (k : ℕ) (hk : k < x.length) :
    number (x.take (k + 1)) = number (x.take k) + x[k].val * 256 ^ k := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, number, List.map_append, Nat.ofDigits_append,
    List.length_map, List.length_take, min_eq_left hk.le, number, mul_comm]
  simp

theorem bytes_slice (a b : ℕ) (x : List U8) : bytes (List.slice a b x) = ((bytes x).drop a).take (b - a) := by
  rw [List.slice, bytes_take, bytes_drop]

theorem nats_get {ty : UScalarTy} (l : List (UScalar ty)) (m : ℕ) (h : m < l.length) : (nats l)[m]! = l[m].val := by
  rw [getElem!_pos _ m (by simpa using h)]; simp [nats]

theorem nats_take_succ {ty : UScalarTy} (l : List (UScalar ty)) (k : ℕ) (h : k < l.length) :
    (nats l).take (k + 1) = (nats l).take k ++ [l[k].val] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h)]; simp [nats]

theorem mem_drop_iff (l : List ℕ) (i a : ℕ) : a ∈ l.drop i ↔ ∃ m, i ≤ m ∧ m < l.length ∧ l[m]! = a := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have : i + m < l.length := by rw [List.length_drop] at hm; omega
    exact ⟨i + m, by omega, this, by rw [getElem!_pos l _ this, List.getElem_drop]⟩
  · rintro ⟨m, h1, h2, rfl⟩
    refine ⟨m - i, by rw [List.length_drop]; omega, ?_⟩
    rw [getElem!_pos l _ h2, List.getElem_drop]; congr 1; omega

theorem rising_concat (n p : ℕ) (T : List ℕ) : Rising n (T ++ [p]) ↔ Rising n T ∧ T.getLastD 0 < p ∧ p ≤ n := by
  simp only [Rising, List.pairwise_append, List.pairwise_singleton, List.mem_singleton, forall_eq, true_and,
    List.mem_append]
  rcases T.eq_nil_or_concat with rfl | ⟨U, u, rfl⟩
  · simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  · rw [List.concat_eq_append, List.getLastD_concat]
    refine ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, fun x hx => c x (.inl hx)⟩, b u (by simp), (c p (.inr rfl)).2⟩,
      fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, fun x hx => ?_⟩, ?_⟩⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact ((List.pairwise_append.1 a).2.2 x hx u (by simp)).trans c
      · rw [List.mem_singleton.1 hx]; exact c
    · rintro x (hx | rfl)
      exacts [b x hx, ⟨by omega, d⟩]

theorem chunk_eq_iff (x : List U8) (a b n : ℕ) (ha : a + n ≤ x.length) (hb : b + n ≤ x.length) :
    ((bytes x).drop a).take n = ((bytes x).drop b).take n ↔ ∀ m < n, x[a + m]! = x[b + m]! := by
  rw [← bytes_drop, ← bytes_drop, ← bytes_take, ← bytes_take, bytes_inj]
  have la : ((x.drop a).take n).length = n := by simp; omega
  have lb : ((x.drop b).take n).length = n := by simp; omega
  refine ⟨fun h m hm => ?_, fun h => List.ext_getElem (la.trans lb.symm) fun m h1 h2 => ?_⟩
  · have := List.getElem_of_eq h (i := m) (by omega)
    rw [getElem!_pos x _ (by omega), getElem!_pos x _ (by omega)]
    simpa using this
  · have := h m (by omega)
    rw [getElem!_pos x _ (by omega), getElem!_pos x _ (by omega)] at this
    simpa using this

theorem nodup_range_iff {α : Type} (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).Nodup ↔ ∀ i < n, ∀ j < i, f i ≠ f j := by
  rw [List.Nodup, List.pairwise_map, List.pairwise_iff_getElem]
  simp only [List.getElem_range, List.length_range]
  exact ⟨fun h i hi j hj => (h j i (by omega) hi hj).symm, fun h i j _ hj c => (h j hj i c).symm⟩

theorem take_terms (y : Bytes) (L : ℕ) (h : 17 ≤ y.length) :
    y.take (17 + L) = y.take 8 ++ (y.drop 8).take 8 ++ [y[16]] ++ (y.drop 17).take L := by
  rw [show 17 + L = 8 + (8 + (1 + L)) by omega, List.take_add, List.take_add, List.take_add, List.drop_drop,
    List.drop_drop, List.drop_eq_getElem_cons (show 8 + 8 < y.length by omega), List.take_succ_cons,
    List.take_zero]
  simp only [List.append_assoc]

/-! ## list.rs -/

@[step] theorem put_number_spec (out : alloc.vec.Vec U8) (x : U64) (h : out.val.length + 8 ≤ Usize.max) :
    list.put_number out x ⦃ r => bytes r.val = bytes out.val ++ Nilas.le 8 x.val ∧
      r.val.length = out.val.length + 8 ⦄ := by
  unfold list.put_number list.put_number_loop
  refine Rust.span_loop Rust.steps32 _ (fun k (s : alloc.vec.Vec U8) =>
    bytes s.val = bytes out.val ++ (Nilas.le 8 x.val).take k ∧ s.val.length = out.val.length + k) _ 0#u32 8#u32 out
    ⟨by simp, by simp⟩ ?_ ?_
  · intro i it it' s h0 h1 hn hs
    have hi : i.val < 8 := h1
    unfold list.put_number_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step*
    refine .inl ⟨out1, rfl, ?_, by simp [out1_post, hs.2, Nat.add_assoc]⟩
    rw [out1_post, bytes_append, hs.1, le_take_succ 8 x.val i.val hi, List.append_assoc, i3_post, byte_cast, le_one,
      i2_post, i1_post, Nat.shiftRight_eq_div_pow, pow_mul]
    rfl
  · intro it it' s hn hs
    unfold list.put_number_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨s, rfl, ?_, hs.2⟩
    rw [hs.1, List.take_of_length_le (by simp)]

@[step] theorem number_at_spec (x : Slice U8) (a : Usize) (h : a.val + 8 ≤ x.val.length) :
    list.number_at x a ⦃ r => r.val = number (((bytes x.val).drop a.val).take 8) ⦄ := by
  unfold list.number_at list.number_at_loop
  refine Rust.index_loop _ (fun k (s : U64) => s.val = number (((bytes x.val).drop a.val).take k)) _ 0#usize 8#usize
    0#u64 (by simp) (by simp [number]) ?_ ?_
  · intro i it it' s h1 hn hs
    have hi : i.val < 8 := h1
    unfold list.number_at_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step*
    have hl : i.val < ((bytes x.val).drop a.val).length := by simp; omega
    have hb : i2.val < 2 ^ 8 := i2.hBounds
    have h3 : i3.val = i2.val := by rw [i3_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    have hp : 2 ^ (8 * i.val) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : i5.val = i2.val * 2 ^ (8 * i.val) := by
      rw [i5_post, h3, i4_post, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by rw [U64.size_eq]; nlinarith)
    have hlt : s.val < 2 ^ (8 * i.val) := by
      have := number_lt (((bytes x.val).drop a.val).take i.val)
      rwa [← hs, List.length_take, min_eq_left hl.le, show 256 = 2 ^ 8 by norm_num, ← pow_mul] at this
    refine ⟨x1, rfl, ?_⟩
    rw [x1_post, Rust.Scalar.or_high hlt h5, number_take_succ _ _ hl, ← hs, i2_post, pow_mul]
    simp [bytes, i1_post]
  · intro it it' s hn hs
    unfold list.number_at_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨s, rfl, hs⟩

@[step] theorem rising_spec (l : list.List) (S : Slice U8) :
    list.List.rising l S ⦃ r => r = true ↔ Rising l.n.val (nats S.val) ⦄ := by
  unfold list.List.rising list.List.rising_loop
  refine Rust.index_loop _ (fun k (s : Bool × Usize) => s.2.val = ((nats S.val).take k).getLastD 0 ∧
    (s.1 = true ↔ Rising l.n.val ((nats S.val).take k))) _ 0#usize S.len (true, 0#usize) (by simp)
    (by simp [Rising]) ?_ ?_
  · rintro i it it' ⟨good, last⟩ h1 hn ⟨hl, hg⟩
    have hi : i.val < S.val.length := by simpa using h1
    unfold list.List.rising_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨b, hb⟩
    step as ⟨p, hp⟩
    have e : p.val = S.val[i.val].val := by rw [hp, hb]; simp
    dsimp only at hl hg
    rw [nats_take_succ _ _ hi, List.getLastD_concat, rising_concat, ← hl, ← hg, ← e]
    split
    · exact (WP.spec_ok _).2 ⟨_, rfl, rfl, by simp; scalar_tac⟩
    · split
      · exact (WP.spec_ok _).2 ⟨_, rfl, rfl, by simp; scalar_tac⟩
      · exact (WP.spec_ok _).2 ⟨_, rfl, rfl, by simp; scalar_tac⟩
  · rintro it it' ⟨good, last⟩ hn ⟨-, hg⟩
    unfold list.List.rising_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨good, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at hg

@[step] theorem place_of_spec (S : Slice U8) (p : U8) : list.place_of S p ⦃ r => (r = none ↔ p.val ∉ nats S.val) ∧
    ∀ j : Usize, r = some j → j.val < S.val.length ∧ (nats S.val)[j.val]! = p.val ∧
      p.val ∉ (nats S.val).drop (j.val + 1) ⦄ := by
  unfold list.place_of list.place_of_loop
  refine Rust.index_loop _ (fun k (s : Option Usize) => (s = none ↔ ∀ m < k, (nats S.val)[m]! ≠ p.val) ∧
    ∀ j : Usize, s = some j → j.val < k ∧ (nats S.val)[j.val]! = p.val ∧ ∀ m, j.val < m → m < k → (nats S.val)[m]! ≠ p.val)
    _ 0#usize S.len none (by simp) (by simp) ?_ ?_
  · rintro i it it' s h1 hn ⟨h2, h3⟩
    have hi : i.val < S.val.length := by simpa using h1
    unfold list.place_of_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨b, hb⟩
    have e : (nats S.val)[i.val]! = b.val := by rw [nats_get _ _ hi, hb]
    split
    · rename_i c
      rw [c] at e
      refine (WP.spec_ok _).2 ⟨_, rfl, ⟨nofun, fun h => absurd e (h _ (by omega))⟩, ?_⟩
      rintro j ⟨⟩
      exact ⟨by omega, e, fun m a b => by omega⟩
    · rename_i c
      have ne : (nats S.val)[i.val]! ≠ p.val := fun h => c (by rw [e] at h; scalar_tac)
      refine (WP.spec_ok _).2 ⟨_, rfl, h2.trans ⟨fun h m hm => ?_, fun h m hm => h m (by omega)⟩, fun j hj => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with c | rfl
        exacts [h m c, ne]
      · obtain ⟨a, b, c⟩ := h3 j hj
        refine ⟨by omega, b, fun m u v => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 v with d | rfl
        exacts [c m u d, ne]
  · rintro it it' s hn ⟨h2, h3⟩
    unfold list.place_of_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    have hl : S.len.val = S.val.length := by simp
    rw [hl] at h2 h3
    refine (WP.spec_ok _).2 ⟨s, rfl, h2.trans ?_, fun j hj => ?_⟩
    · rw [← List.drop_zero (l := nats S.val), mem_drop_iff]
      simp
    · obtain ⟨a, b, c⟩ := h3 j hj
      refine ⟨a, b, ?_⟩
      rw [mem_drop_iff]
      rintro ⟨m, u, v, w⟩
      exact c m u (by simpa using v) w

/-- The length of a public key, from the table of parameters. -/
@[step] theorem pk_len_spec (s : mldsa.params.Set) : mldsa.params.Set.pk_len s ⦃ r => r.val = pkLen s ⦄ := by
  unfold mldsa.params.Set.pk_len mldsa.params.Set.params
  cases s <;> simp only [bind_tc_ok, pkLen] <;> step*

theorem HEAD_val : list.HEAD.val = 11 := by unfold list.HEAD; rfl

@[step] theorem key_spec (l : list.List) (p : U8) (h : l.bytes.val.length = 11 + l.n.val * pkLen l.set) :
    list.List.key l p ⦃ r => bytes r.val = if 1 ≤ p.val ∧ p.val ≤ l.n.val then
      ((bytes l.bytes.val).drop (11 + pkLen l.set * (p.val - 1))).take (pkLen l.set) else [] ⦄ := by
  have hH := HEAD_val
  have hm : l.bytes.val.length ≤ Usize.max := l.bytes.property
  unfold list.List.key
  split
  · step as ⟨r, hr, _⟩
    rw [if_neg (by scalar_tac), hr]; rfl
  · step as ⟨i, hi⟩
    have e : i.val = p.val := by rw [hi]; simp
    split
    · step as ⟨r, hr, _⟩
      rw [if_neg (by scalar_tac), hr]; rfl
    · have h1 : 1 ≤ p.val := by scalar_tac
      have h2 : p.val ≤ l.n.val := by scalar_tac
      have h3 : pkLen l.set * (p.val - 1) + pkLen l.set ≤ l.n.val * pkLen l.set := by
        rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      step as ⟨n, hn⟩
      step as ⟨i1, hi1⟩
      have e1 : i1.val = p.val := by rw [hi1]; simp
      step as ⟨i2, hi2⟩
      have e2 : i2.val = p.val - 1 := by omega
      step as ⟨i3, hi3⟩
      rw [hn, e2] at hi3
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨r, hr, _⟩
      rw [if_pos ⟨h1, h2⟩, hr, bytes_slice, hb, ha, hH, hi3, hn, Nat.add_sub_cancel_left]

@[step] theorem equal_at_spec (x : Slice U8) (a b n : Usize) (ha : a.val + n.val ≤ x.val.length)
    (hb : b.val + n.val ≤ x.val.length) : list.equal_at x a b n ⦃ r =>
      r = true ↔ ((bytes x.val).drop a.val).take n.val = ((bytes x.val).drop b.val).take n.val ⦄ := by
  have hm : x.val.length ≤ Usize.max := x.property
  rw [chunk_eq_iff _ _ _ _ ha hb]
  unfold list.equal_at list.equal_at_loop
  refine loop.spec_decr_nat (fun s : Bool × Usize => if s.1 then n.val - s.2.val + 1 else 0)
    (fun s => s.2.val ≤ n.val ∧ (s.1 = true ↔ ∀ m < s.2.val, x.val[a.val + m]! = x.val[b.val + m]!)) _ _ _ ?_ (by simp)
  rintro ⟨same, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold list.equal_at_loop.body
  split
  · rename_i c
    split
    · have hi : i.val < n.val := by scalar_tac
      step*
      have u : x.val[a.val + i.val]! = i2 := by rw [getElem!_pos x.val _ (by omega), i2_post]; simp [i1_post]
      have v : x.val[b.val + i.val]! = i4 := by rw [getElem!_pos x.val _ (by omega), i4_post]; simp [i3_post]
      refine ⟨by omega, ?_, by split <;> omega⟩
      rw [i5_post, decide_eq_true_iff, ← u, ← v]
      refine ⟨fun h m hm => ?_, fun h => h _ (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with d | rfl
      exacts [h2.1 c m d, h]
    · have : i.val = n.val := by scalar_tac
      exact (WP.spec_ok _).2 ⟨fun _ => this ▸ h2.1 c, fun _ => rfl⟩
  · rename_i c
    exact (WP.spec_ok _).2 ⟨nofun, fun h => absurd (h2.2 fun m hm => h m (by omega)) c⟩

@[step] theorem is_new_spec (x : Slice U8) (i n : Usize) (h : 11 + n.val * (i.val + 1) ≤ x.val.length) :
    list.is_new x i n ⦃ r => r = true ↔ ∀ j < i.val,
      ((bytes x.val).drop (11 + n.val * i.val)).take n.val ≠ ((bytes x.val).drop (11 + n.val * j)).take n.val ⦄ := by
  have hH := HEAD_val
  have hm : x.val.length ≤ Usize.max := x.property
  rw [Nat.mul_succ] at h
  unfold list.is_new list.is_new_loop
  refine WP.spec_mono (Rust.all_loop _ (fun j => ((bytes x.val).drop (11 + n.val * i.val)).take n.val ≠
    ((bytes x.val).drop (11 + n.val * j)).take n.val) 0#usize i true (by simp) ?_ ?_) (by simp)
  · intro j it it' s _ hj hn
    have : n.val * j.val ≤ n.val * i.val := Nat.mul_le_mul_left _ hj.le
    unfold list.is_new_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨b, hb⟩
    rw [h2, h4, hH, h1, h3] at hb
    split
    · exact (WP.spec_ok _).2 ⟨_, rfl, by simp [hb.1 ‹_›]⟩
    · exact (WP.spec_ok _).2 ⟨_, rfl, by simp [mt hb.2 ‹_›]⟩
  · intro it it' s hn
    unfold list.is_new_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl

@[step] theorem distinct_spec (l : list.List) (h : l.bytes.val.length = 11 + l.n.val * pkLen l.set) :
    list.List.distinct l ⦃ r => r = true ↔ ((List.range l.n.val).map fun j =>
      ((bytes l.bytes.val).drop (11 + pkLen l.set * j)).take (pkLen l.set)).Nodup ⦄ := by
  rw [nodup_range_iff]
  unfold list.List.distinct list.List.distinct_loop
  refine WP.spec_mono (Rust.all_loop _ (fun i => ∀ j < i,
    ((bytes l.bytes.val).drop (11 + pkLen l.set * i)).take (pkLen l.set) ≠
    ((bytes l.bytes.val).drop (11 + pkLen l.set * j)).take (pkLen l.set)) 0#usize l.n true (by simp) ?_ ?_) (by simp)
  · intro i it it' s _ hi hn
    unfold list.List.distinct_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨n, h1⟩
    step as ⟨b, hb⟩
    · rw [deref_val, h, h1, Nat.mul_comm]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
    rw [deref_val, h1] at hb
    split
    · exact (WP.spec_ok _).2 ⟨_, rfl, (and_iff_left (hb.1 ‹_›)).symm⟩
    · exact (WP.spec_ok _).2 ⟨_, rfl, ⟨nofun, fun h => absurd (hb.2 h.2) ‹_›⟩⟩
  · intro it it' s hn
    unfold list.List.distinct_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl

/-- The loop that appends the keys. The translation holds it three times, once for each parameter set. -/
theorem encode_loop_spec (keys : Slice (alloc.vec.Vec U8)) (out : alloc.vec.Vec U8)
    (h : out.val.length + (keys.val.map (·.val.length)).sum ≤ Usize.max) :
    list.List.encode_loop0 ⟨0#usize, keys.len⟩ keys out ⦃ r =>
      bytes r.val = bytes out.val ++ (keys.val.map fun k => bytes k.val).flatten ⦄ := by
  unfold list.List.encode_loop0
  refine Rust.index_loop _ (fun k (s : alloc.vec.Vec U8) =>
    s.val.length + ((keys.val.drop k).map (·.val.length)).sum ≤ Usize.max ∧
    bytes s.val ++ ((keys.val.drop k).map fun k => bytes k.val).flatten =
      bytes out.val ++ (keys.val.map fun k => bytes k.val).flatten) _ 0#usize keys.len out (by simp) ⟨h, rfl⟩ ?_ ?_
  · rintro i it it' s h1 hn ⟨h2, h3⟩
    have hi : i.val < keys.val.length := by simpa using h1
    rw [List.drop_eq_getElem_cons hi, List.map_cons] at h2 h3
    rw [List.sum_cons] at h2
    unfold list.List.encode_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨v, hv⟩
    rw [← hv] at h2 h3
    step as ⟨o, ho⟩
    · rw [deref_val]; omega
    rw [deref_val] at ho
    refine ⟨o, rfl, by rw [ho, List.length_append]; omega, ?_⟩
    rw [ho, bytes_append, List.append_assoc, ← List.flatten_cons, h3]
  · rintro it it' s hn ⟨-, h3⟩
    unfold list.List.encode_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨s, rfl, ?_⟩
    rw [List.drop_of_length_le (by simp)] at h3
    simpa using h3

theorem encodable_spec (set : mldsa.params.Set) (T : Usize) (keys : Slice (alloc.vec.Vec U8)) :
    list.encodable set T keys ⦃ r => r = true ↔ T.val < 256 ∧ keys.val.length < 256 ∧ ∀ k ∈ keys.val, k.val.length = pkLen set ⦄ := by
  unfold list.encodable list.encodable_loop
  refine WP.spec_bind (Pₘ := fun g : Bool => g = true ↔ T.val < 256 ∧ keys.val.length < 256) ?_ fun g hg => ?_
  · split
    · exact (WP.spec_ok _).2 (by simp only [decide_eq_true_eq]; scalar_tac)
    · exact (WP.spec_ok _).2 ⟨nofun, fun h => by scalar_tac⟩
  refine Rust.index_loop _ (fun k (s : Bool) => s = true ↔ g = true ∧ ∀ x ∈ keys.val.take k, x.val.length = pkLen set) _
    0#usize keys.len g (by simp) (by simp) ?_ ?_
  · intro i it it' s h1 hn h2
    have hi : i.val < keys.val.length := by simpa using h1
    unfold list.encodable_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨n, en⟩
    rw [List.take_succ_eq_append_getElem hi, ← hv]
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
    split
    · exact (WP.spec_ok _).2 ⟨_, rfl, nofun, fun h => by have := h.2.2; scalar_tac⟩
    · have e : v.val.length = pkLen set := by scalar_tac
      exact (WP.spec_ok _).2 ⟨_, rfl, by rw [h2, and_iff_left e]⟩
  · intro it it' s hn h
    unfold list.encodable_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨s, rfl, by rw [h, hg, List.take_of_length_le (by simp), and_assoc]⟩

@[step] theorem encode_spec (set : mldsa.params.Set) (T : Usize) (last : U64) (keys : Slice (alloc.vec.Vec U8)) :
    list.List.encode set T last keys ⦃ r => bytes r.val =
      if T.val < 256 ∧ keys.val.length < 256 ∧ ∀ k ∈ keys.val, k.val.length = pkLen set then
        Nilas.le 1 (setNum set) ++ Nilas.le 1 T.val ++ Nilas.le 1 keys.val.length ++ Nilas.le 8 last.val ++
          (keys.val.map fun k => bytes k.val).flatten else [] ⦄ := by
  have := Rust.usize_big
  unfold list.List.encode
  refine WP.spec_bind (encodable_spec set T keys) fun b hb => ?_
  split
  swap
  · exact (WP.spec_ok _).2 (by rw [if_neg fun c => ‹¬ _› (hb.2 c)]; rfl)
  have c := hb.1 ‹_›
  rw [if_pos c]
  have h : 11 + (keys.val.map (·.val.length)).sum ≤ Usize.max := by
    have p : pkLen set ≤ 2592 := by cases set <;> simp [pkLen]
    have s := List.sum_le_card_nsmul (keys.val.map (·.val.length)) 2592 fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      exact (c.2.2 k hk).trans_le p
    rw [List.length_map, smul_eq_mul] at s
    omega
  clear c hb
  cases set <;> dsimp only
  all_goals
    step as ⟨o, ho⟩
    step as ⟨i, hi⟩
    step as ⟨o1, ho1⟩
    step as ⟨i2, hi2⟩
    step as ⟨o2, ho2⟩
    have h2 : o2.val.length = 3 := by simp [ho2, ho1, ho]
    step as ⟨o3, ho3, hl⟩
    refine WP.spec_mono (encode_loop_spec keys o3 (by omega)) fun r hr => ?_
    rw [hr, ho3, ho2, ho1, ho, bytes_append, bytes_append, hi, hi2, byte_cast, byte_cast, le_one (setNum _)]
    simp [setNum, bytes, byte]

/-! ## certificate.rs -/

@[step] theorem fit_spec (l : list.List) (τ : certificate.Terms) : certificate.Terms.fit τ l ⦃ r => r = true ↔
    τ.not_before.val ≤ τ.not_after.val ∧ τ.not_after.val ≤ l.not_after.val ∧ τ.note.val.length ≤ 255 ⦄ := by
  unfold certificate.Terms.fit
  step*

@[step] theorem cover_spec (τ : certificate.Terms) (now : U64) : certificate.Terms.cover τ now ⦃ r => r = true ↔
    τ.not_before.val ≤ now.val ∧ now.val ≤ τ.not_after.val ⦄ := by
  unfold certificate.Terms.cover
  step*

@[step] theorem terms_encode_spec (τ : certificate.Terms) (h : τ.note.val.length + 17 ≤ Usize.max) :
    certificate.Terms.encode τ ⦃ r => bytes r.val = (terms τ).bytes ∧ r.val.length = 17 + τ.note.val.length ⦄ := by
  unfold certificate.Terms.encode
  step as ⟨o, ho, lo⟩
  step as ⟨o1, ho1, l1⟩
  step as ⟨i, hi⟩
  step as ⟨o2, ho2⟩
  have l2 : o2.val.length = 17 := by simp [ho2, l1, lo]
  step as ⟨r, hr⟩
  · rw [deref_val]; omega
  rw [deref_val] at hr
  refine ⟨?_, by rw [hr, List.length_append, l2]⟩
  rw [hr, ho2, bytes_append, bytes_append, ho1, ho, hi, byte_cast]
  simp [terms, Nilas.Terms.bytes]

@[step] theorem terms_decode_spec (x : Slice U8) (a : Usize) (h : x.val.length + 256 ≤ Usize.max) :
    certificate.Terms.decode x a ⦃ r => match r with
    | .Ok (τ, e) => a.val + 17 ≤ x.val.length ∧ e.val = a.val + 17 + τ.note.val.length ∧ e.val ≤ x.val.length ∧
        τ.note.val.length ≤ 255 ∧ (terms τ).bytes = ((bytes x.val).drop a.val).take (e.val - a.val)
    | .Err k => k = .Malformed ∧ (a.val + 17 ≤ x.val.length →
        x.val.length < a.val + 17 + (x.val[a.val + 16]!).val) ⦄ := by
  unfold certificate.Terms.decode
  dsimp only
  split
  · exact (WP.spec_ok _).2 ⟨rfl, fun _ => by scalar_tac⟩
  step as ⟨i2, h2⟩
  split
  · exact (WP.spec_ok _).2 ⟨rfl, fun _ => by scalar_tac⟩
  have ha : a.val + 17 ≤ x.val.length := by scalar_tac
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  have e6 : i6.val = i5.val := by rw [h6]; simp
  have e5 : x.val[a.val + 16]! = i5 := by rw [getElem!_pos x.val _ (by omega), h5]; simp [h4]
  have b5 : i5.val < 2 ^ 8 := i5.hBounds
  step as ⟨e, he⟩
  split
  · exact (WP.spec_ok _).2 ⟨rfl, fun _ => by rw [e5]; scalar_tac⟩
  have hx : e.val ≤ x.val.length := by scalar_tac
  step as ⟨i8, h8⟩
  step as ⟨s, hs, ls⟩
  step as ⟨note, hn⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  have ln : note.val.length = i5.val := by rw [hn]; scalar_tac
  refine ⟨ha, by omega, hx, by omega, ?_⟩
  have ly : 17 ≤ ((bytes x.val).drop a.val).length := by simp; omega
  have l8 : (((bytes x.val).drop a.val).take 8).length = 8 := by simp; omega
  have l16 : ((((bytes x.val).drop a.val).drop 8).take 8).length = 8 := by simp; omega
  have n8 := le_number (((bytes x.val).drop a.val).take 8)
  have n16 := le_number ((((bytes x.val).drop a.val).drop 8).take 8)
  rw [l8] at n8; rw [l16] at n16
  rw [show e.val - a.val = 17 + i5.val by omega, take_terms _ _ ly, ← n8, ← n16, ← h9, List.drop_drop, ← h10, ← h11,
    List.drop_drop, terms, Nilas.Terms.bytes]
  dsimp only
  rw [bytes_length, ln, hn, hs, bytes_slice, h8, show e.val - (a.val + 17) = i5.val by omega, le_one]
  congr 3
  exact Fin.ext (by simp [bytes, h5, h4])

@[step] theorem statement_spec (l : list.List) (S pk : Slice U8) (τ : certificate.Terms)
    (h : 65 + S.val.length + pk.val.length + 17 + τ.note.val.length ≤ Usize.max) :
    certificate.statement l S pk τ ⦃ r => bytes r.val =
      bytes l.hash.val ++ Nilas.le 1 S.val.length ++ bytes S.val ++ bytes pk.val ++ (terms τ).bytes ⦄ := by
  unfold certificate.statement
  step as ⟨s, hs⟩
  step as ⟨v, hv⟩
  have lv : v.val.length = 64 := by rw [hv, hs]; simp
  step as ⟨i, hi⟩
  step as ⟨v1, h1⟩
  have l1 : v1.val.length = 65 := by simp [h1, lv]
  step as ⟨v2, h2⟩
  have l2 : v2.val.length = 65 + S.val.length := by simp [h2, l1]
  step as ⟨v3, h3⟩
  have l3 : v3.val.length = 65 + S.val.length + pk.val.length := by simp [h3, l2]
  step as ⟨v4, h4, l4⟩
  step as ⟨r, hr⟩
  · rw [deref_val]; omega
  rw [hr, deref_val, h3, h2, h1, hv, hs, hi]
  simp only [bytes_append, byte_cast, h4]
  simp

@[step] theorem head_spec (S pk : Slice U8) (τ : certificate.Terms)
    (h : 1 + S.val.length + pk.val.length + 17 + τ.note.val.length ≤ Usize.max) :
    certificate.head S pk τ ⦃ r =>
      bytes r.val = Nilas.le 1 S.val.length ++ bytes S.val ++ bytes pk.val ++ (terms τ).bytes ⦄ := by
  unfold certificate.head
  step as ⟨i, hi⟩
  step as ⟨v1, h1⟩
  have l1 : v1.val.length = 1 := by simp [h1]
  step as ⟨v2, h2⟩
  have l2 : v2.val.length = 1 + S.val.length := by simp [h2, l1]
  step as ⟨v3, h3⟩
  have l3 : v3.val.length = 1 + S.val.length + pk.val.length := by simp [h3, l2]
  step as ⟨v4, h4, l4⟩
  step as ⟨r, hr⟩
  · rw [deref_val]; omega
  rw [hr, deref_val, h3, h2, h1, hi]
  simp only [bytes_append, byte_cast, h4]
  simp

theorem strings : Strings :=
  ⟨number_at_spec, fun o x h => WP.spec_mono (put_number_spec o x h) fun _ => And.left, rising_spec, place_of_spec,
    key_spec, distinct_spec, encode_spec, fun τ h => WP.spec_mono (terms_encode_spec τ h) fun _ => And.left, fit_spec,
    cover_spec, terms_decode_spec, fun l S pk τ _ _ => statement_spec l S pk τ, fun S pk τ _ _ => head_spec S pk τ⟩

end Refine.Nilas
