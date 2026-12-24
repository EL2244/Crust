import Refine.ChainBoard.Proof.Entries

/-! # Readers of small values -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Refine.Seed Finset Rust Classical

/-- The bytes from place a on. -/
def rest (b : Slice U8) (a : ℕ) : Bytes := (nats b.val).drop a

/-- A reader gives a value within ok whose bytes stand at place a, with the place after them, and it gives each such
value. -/
def Reads {α : Type} (enc : α → Bytes) (ok : α → Prop) (b : Slice U8) (a : ℕ) (r : Option (α × Usize)) : Prop :=
  (∀ p ∈ r, ok p.1 ∧ enc p.1 <+: rest b a ∧ p.2.val = a + (enc p.1).length ∧ p.2.val ≤ b.val.length) ∧
    ∀ y, ok y → enc y <+: rest b a → r.map (·.1) = some y

theorem reads_none {α : Type} {enc : α → Bytes} {ok : α → Prop} {b a} (h : ∀ y, ok y → ¬ enc y <+: rest b a) :
    Reads enc ok b a none := ⟨by simp, fun y o k => absurd k (h y o)⟩

@[simp] theorem rest_length (b : Slice U8) (a : ℕ) : (rest b a).length = b.val.length - a := by simp [rest]
theorem rest_zero (b : Slice U8) : rest b 0 = nats b.val := rfl

theorem rest_cons {b : Slice U8} {a : ℕ} (h : a < b.val.length) : rest b a = b.val[a].val :: rest b (a + 1) := by
  unfold rest
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp [nats]

theorem prefix_split {b : Slice U8} {a : ℕ} {x y : Bytes} :
    x ++ y <+: rest b a ↔ x <+: rest b a ∧ y <+: rest b (a + x.length) := by
  have e : rest b (a + x.length) = (rest b a).drop x.length := by simp [rest]
  rw [e]
  constructor
  · rintro ⟨t, h⟩
    rw [← h]
    exact ⟨⟨y ++ t, by simp⟩, ⟨t, by simp⟩⟩
  · rintro ⟨⟨t, h⟩, k⟩
    rw [← h] at k ⊢
    simpa using k

theorem prefix_cons {b : Slice U8} {a x : ℕ} {y : Bytes} :
    x :: y <+: rest b a ↔ [x] <+: rest b a ∧ y <+: rest b (a + 1) := prefix_split (x := [x])

theorem prefix_le {b : Slice U8} {a : ℕ} {x : Bytes} (h : x <+: rest b a) : x.length ≤ b.val.length - a := by
  simpa using h.length_le

theorem one_prefix {b : Slice U8} {a x : ℕ} : [x] <+: rest b a ↔ ∃ h : a < b.val.length, b.val[a].val = x := by
  constructor
  · intro h
    have l := prefix_le h
    have l : a < b.val.length := by simp at l; omega
    rw [rest_cons l, List.cons_prefix_cons] at h
    exact ⟨l, h.1.symm⟩
  · rintro ⟨l, rfl⟩
    rw [rest_cons l, List.cons_prefix_cons]
    exact ⟨rfl, List.nil_prefix⟩

theorem same {l x y : Bytes} (hx : x <+: l) (hy : y <+: l) (e : x.length = y.length) : x = y :=
  (List.prefix_of_prefix_length_le hx hy e.le).eq_of_length e

theorem take_prefix {b : Slice U8} {a n : ℕ} {v : List U8} (h : v = (b.val.drop a).take n) : nats v <+: rest b a := by
  rw [h, rest, nats, nats, List.map_take, List.map_drop]
  exact List.take_prefix _ _

/-! ## Numbers -/

theorem le_number (x : Common.Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1
    exact Fin.ext (by simp [Fin.ofNat])

theorem low_number (l : List U8) : low l.length (number (bytes l)) = nats l := by
  rw [← low_le, ← bytes_length, le_number, nats_bytes]

theorem be_from (l : List U8) : be l.length (BitVec.fromBEBytes (l.map U8.bv)).toNat = nats l := by
  have : (BitVec.fromBEBytes (l.map U8.bv)).toNat = number (bytes l.reverse) := by
    rw [← fromLE_toNat, List.map_reverse]; rfl
  rw [this, be_low, ← List.length_reverse, low_number]
  simp [nats]

theorem from_be16 (a : Array U8 2#usize) : be 2 (core.num.U16.from_be_bytes a).val = nats a.val := by
  have := be_from a.val
  rwa [show a.val.length = 2 by simp] at this
theorem from_be32 (a : Array U8 4#usize) : be 4 (core.num.U32.from_be_bytes a).val = nats a.val := by
  have := be_from a.val
  rwa [show a.val.length = 4 by simp] at this
theorem from_be64 (a : Array U8 8#usize) : be 8 (core.num.U64.from_be_bytes a).val = nats a.val := by
  have := be_from a.val
  rwa [show a.val.length = 8 by simp] at this
theorem from_be128 (a : Array U8 16#usize) :
    (bitmap (parties (core.num.U128.from_be_bytes a))).reverse = nats a.val := by
  have := be_from a.val
  rw [show a.val.length = 16 by simp] at this
  rw [bitmap_parties, ← be_low]
  exact this
theorem from_le128 (a : Array U8 16#usize) : bitmap (parties (core.num.U128.from_le_bytes a)) = nats a.val := by
  have := low_number a.val
  rw [show a.val.length = 16 by simp] at this
  rw [bitmap_parties, u128_from_le, this]

theorem be16_inj {x y : U16} (e : be 2 x.val = be 2 y.val) : x = y :=
  UScalar.eq_of_val_eq (be_inj (by scalar_tac) (by scalar_tac) e)
theorem be32_inj {x y : U32} (e : be 4 x.val = be 4 y.val) : x = y :=
  UScalar.eq_of_val_eq (be_inj (by scalar_tac) (by scalar_tac) e)
theorem be64_inj {x y : U64} (e : be 8 x.val = be 8 y.val) : x = y :=
  UScalar.eq_of_val_eq (be_inj (by scalar_tac) (by scalar_tac) e)

/-! ## Reads at a checked place -/

theorem left_spec (b : Slice U8) (a len : Usize) (h : a.val ≤ b.val.length) :
    form.left b a len ⦃ y => y = true ↔ a.val + len.val ≤ b.val.length ⦄ := by
  unfold form.left
  step as ⟨i, hi⟩
  simp only [decide_eq_true_eq]
  scalar_tac

theorem fixed_spec (N : Usize) (b : Slice U8) (a : Usize) (h : a.val + N.val ≤ b.val.length) :
    form.fixed N b a ⦃ r => nats r.val <+: rest b a.val ⦄ := by
  have := b.length_ineq
  unfold form.fixed
  step as ⟨s, back, hs, hb⟩
  step as ⟨i, hi⟩
  step as ⟨s1, h1, h2⟩
  have l : s.length = s1.length := by rw [h2, hi]; simp [hs]
  step as ⟨s2, h3⟩
  refine take_prefix (n := N.val) ?_
  rw [hb, h3, Array.from_slice_val _ _ (h2.trans (by omega)), h1, List.slice, hi]
  simp

theorem index_at (b : Slice U8) (a : Usize) (h : a.val < b.val.length) : Slice.index_usize b a = ok b.val[a.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec b a h); exact e

theorem digest_at_prefix (b : Slice U8) (a : Usize) (h : a.val + 48 ≤ b.val.length) :
    varve.wire.digest_at b a ⦃ r => Log.bytesOf (dig r) <+: rest b a.val ⦄ :=
  spec_mono (Log.Proof.digest_at_spec b a h) fun r e => by rw [Log.Proof.bytesOf_dig]; exact take_prefix e

theorem plus (b : Slice U8) (a k : Usize) (h : a.val + k.val ≤ b.val.length) : a + k ⦃ z => z.val = a.val + k.val ⦄ :=
  Usize.add_spec (by have := b.length_ineq; omega)

/-- The bytes of a post. -/
def postBytes (p : board.Post) : Bytes := p.step.val :: (be 4 p.size.val ++ Log.bytesOf (dig p.digest))

@[simp] theorem digest_length (d : Spec.Dig) : (Log.bytesOf d).length = 48 := Log.Proof.bytesOf_length d
@[simp] theorem postBytes_length (p : board.Post) : (postBytes p).length = 53 := by simp [postBytes]

theorem postBytes_inj {p q : board.Post} (e : postBytes p = postBytes q) : p = q := by
  obtain ⟨e1, e⟩ := List.cons.inj e
  obtain ⟨e2, e3⟩ := List.append_inj e (by simp)
  cases p; cases q
  simp only [board.Post.mk.injEq]
  exact ⟨UScalar.eq_of_val_eq e1, be32_inj e2, dig_inj (bytesOf_inj e3)⟩

theorem post_at (b : Slice U8) (a : Usize) (h : a.val + 53 ≤ b.val.length) :
    form.post b a ⦃ p => postBytes p <+: rest b a.val ⦄ := by
  unfold form.post
  rw [index_at b a (by omega)]
  simp only [bind_tc_ok, lift]
  refine spec_bind (plus b a 1#usize (by simp; omega)) fun i1 h1 => ?_
  refine spec_bind (fixed_spec _ b i1 (by simp at h1 ⊢; omega)) fun x hx => ?_
  refine spec_bind (plus b a 5#usize (by simp; omega)) fun i3 h3 => ?_
  refine spec_bind (digest_at_prefix b i3 (by simp at h3; omega)) fun d hd => ret ?_
  simp only [UScalar.ofNatCore_val_eq] at h1 h3
  refine prefix_cons.2 ⟨one_prefix.2 ⟨by omega, rfl⟩, prefix_split.2 ⟨by rw [from_be32, ← h1]; exact hx, ?_⟩⟩
  rwa [be_length, add_assoc, ← h3]

theorem set_at (b : Slice U8) (a : Usize) (h : a.val + 16 ≤ b.val.length) :
    form.set b a ⦃ x => bitmap (parties x) <+: rest b a.val ⦄ := by
  unfold form.set
  exact spec_bind (fixed_spec _ b a h) fun x hx => ret (by rwa [from_le128])

theorem wide_at (b : Slice U8) (a : Usize) (h : a.val + 16 ≤ b.val.length) :
    form.wide b a ⦃ x => (bitmap (parties x)).reverse <+: rest b a.val ⦄ := by
  unfold form.wide
  exact spec_bind (fixed_spec _ b a h) fun x hx => ret (by rwa [from_be128])

/-! ## Flags, digests and roots -/

/-- The flag is a byte 0, or a byte 1 before len bytes. -/
theorem flag_spec (b : Slice U8) (a len : Usize) (h : a.val ≤ b.val.length) : form.flag b a len ⦃ r =>
    (r = some false ↔ [0] <+: rest b a.val) ∧
    (r = some true ↔ [1] <+: rest b a.val ∧ a.val + 1 + len.val ≤ b.val.length) ⦄ := by
  unfold form.flag
  refine spec_bind (left_spec b a _ h) fun y hy => ?_
  simp only [UScalar.ofNatCore_val_eq] at hy
  split_ifs with k
  swap
  · have := mt hy.2 k
    have n : ∀ x, ¬ [x] <+: rest b a.val := fun x g => this (one_prefix.1 g).1
    exact ret (by simp [n])
  have l : a.val < b.val.length := hy.1 k
  rw [index_at b a l]
  simp only [bind_tc_ok, one_prefix, l, exists_true_left, nums]
  generalize b.val[a.val] = x
  split_ifs with k1 k2
  · exact ret (by simp; omega)
  · refine spec_bind (plus b a 1#usize (by simp; omega)) fun i hi => ?_
    simp only [UScalar.ofNatCore_val_eq] at hi
    refine spec_bind (left_spec b i len (by omega)) fun y' hy' => ?_
    rw [hi] at hy'
    split_ifs with k3
    · exact ret (by simp [k2, hy'.1 k3])
    · exact ret (by simp [k2, mt hy'.2 k3])
  · exact ret (by simp [k2]; omega)

theorem digest_spec (b : Slice U8) (a : Usize) (h : a.val ≤ b.val.length) :
    form.digest b a ⦃ Reads (fun o => flagged Log.bytesOf (o.map dig)) (fun _ => True) b a.val ⦄ := by
  have k1 := consts.1
  unfold form.digest
  refine spec_bind (flag_spec b a _ h) fun r ⟨h0, h1⟩ => ?_
  rw [k1] at h1
  have big : ∀ d : Spec.Dig, 1 :: Log.bytesOf d <+: rest b a.val → r = some true := fun d k =>
    h1.2 ⟨(prefix_cons.1 k).1, by have := prefix_le k; simp at this; omega⟩
  rcases r with _ | _ | _
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    refine ret (reads_none fun y _ k => ?_)
    cases y with
    | none => cases h0.2 k
    | some d => cases big _ k
  · have z := h0.1 rfl
    have l := prefix_le z
    simp only [branch_some, bind_tc_ok, Bool.false_eq_true, if_false]
    refine spec_bind (plus b a 1#usize (by simp at l ⊢; omega)) fun i hi => ret ⟨?_, fun y _ k => ?_⟩
    · rintro _ ⟨⟩
      exact ⟨trivial, z, by simpa [flagged] using hi, by simp at l hi ⊢; omega⟩
    · cases y with
      | none => rfl
      | some d => cases big _ k
  · obtain ⟨z, l⟩ := h1.1 rfl
    simp only [branch_some, bind_tc_ok, if_true]
    refine spec_bind (plus b a 1#usize (by simp; omega)) fun i hi => ?_
    simp only [UScalar.ofNatCore_val_eq] at hi
    refine spec_bind (digest_at_prefix b i (by omega)) fun d hd => ?_
    refine spec_bind (plus b a 1#usize (by simp; omega)) fun i1 hi1 => ?_
    simp only [UScalar.ofNatCore_val_eq] at hi1
    refine spec_bind (plus b i1 _ (by omega)) fun i2 hi2 => ret ⟨?_, fun y _ k => ?_⟩
    · rintro _ ⟨⟩
      exact ⟨trivial, prefix_cons.2 ⟨z, hi ▸ hd⟩, by simp [flagged]; omega, by dsimp only; omega⟩
    · cases y with
      | none => cases h0.2 k
      | some e =>
        have := same (hi ▸ hd) (prefix_cons.1 k).2 (by simp)
        rw [dig_inj (bytesOf_inj this)]; rfl

theorem roots_spec (b : Slice U8) (a : Usize) (h : a.val ≤ b.val.length) :
    form.roots b a ⦃ Reads (fun r => (roots r).bytes) (fun _ => True) b a.val ⦄ := by
  have parts : ∀ y : board.Roots, (roots y).bytes <+: rest b a.val ↔
      flagged Log.bytesOf (y.table.map dig) <+: rest b a.val ∧
      be 4 y.size.val <+: rest b (a.val + (flagged Log.bytesOf (y.table.map dig)).length) ∧
      flagged Log.bytesOf (y.keys.map dig) <+: rest b (a.val + (flagged Log.bytesOf (y.table.map dig)).length + 4) := by
    intro y
    simp only [Roots.bytes, roots, prefix_split, List.length_append, be_length, and_assoc, add_assoc]
  unfold form.roots
  refine spec_bind (digest_spec b a h) fun o ⟨s1, c1⟩ => ?_
  rcases o with _ | ⟨t, a1⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact ret (reads_none fun y _ k => by cases c1 _ trivial ((parts y).1 k).1)
  obtain ⟨-, p1, e1, l1⟩ := s1 _ rfl
  dsimp only at p1 e1 l1
  have first : ∀ y : board.Roots, (roots y).bytes <+: rest b a.val → y.table = t ∧ be 4 y.size.val <+: rest b a1.val ∧
      flagged Log.bytesOf (y.keys.map dig) <+: rest b (a1.val + 4) := fun y k => by
    obtain ⟨u, v, w⟩ := (parts y).1 k
    have : t = y.table := by simpa using c1 _ trivial u
    subst this
    exact ⟨rfl, e1 ▸ v, e1 ▸ w⟩
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (left_spec b a1 _ l1) fun y hy => ?_
  simp only [UScalar.ofNatCore_val_eq] at hy
  split_ifs with k
  swap
  · refine ret (reads_none fun y _ g => absurd (hy.2 ?_) k)
    have := prefix_le (first y g).2.1
    simp at this; omega
  have l := hy.1 k
  refine spec_bind (plus b a1 4#usize l) fun i hi => ?_
  simp only [UScalar.ofNatCore_val_eq] at hi
  refine spec_bind (digest_spec b i (by omega)) fun o ⟨s2, c2⟩ => ?_
  rw [hi] at s2 c2
  rcases o with _ | ⟨ks, a2⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact ret (reads_none fun y _ g => by cases c2 _ trivial (first y g).2.2)
  obtain ⟨-, p2, e2, l2⟩ := s2 _ rfl
  dsimp only at p2 e2 l2
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair, lift]
  refine spec_bind (fixed_spec _ b a1 l) fun x hx => ret ⟨?_, fun y _ g => ?_⟩
  · rintro _ ⟨⟩
    refine ⟨trivial, (parts _).2 ⟨p1, by rw [from_be32, ← e1]; exact hx, e1 ▸ p2⟩, ?_, l2⟩
    simp only [Roots.bytes, roots, List.length_append, be_length]
    omega
  · obtain ⟨u, v, w⟩ := first y g
    have e3 : ks = y.keys := by simpa using c2 _ trivial w
    have e4 := be32_inj (same (from_be32 x ▸ hx) v (by simp))
    cases y
    simp_all

/-! ## Lengths and strings -/

theorem length_one {n : ℕ} (h : n < 128) : Spec.length n = [n] := by rw [Spec.length, if_pos h]
theorem length_more {n : ℕ} (h : 128 ≤ n) : Spec.length n = (n % 128 + 128) :: Spec.length (n / 128) := by
  rw [Spec.length, if_neg (by omega)]

/-- The three forms of a length below 2^21. -/
theorem length_cases (n : ℕ) (h : n < 2 ^ 21) : n < 128 ∧ Spec.length n = [n] ∨
    128 ≤ n ∧ n < 16384 ∧ Spec.length n = [n % 128 + 128, n / 128] ∨
    16384 ≤ n ∧ Spec.length n = [n % 128 + 128, n / 128 % 128 + 128, n / 16384] := by
  by_cases c : n < 128
  · exact .inl ⟨c, length_one c⟩
  by_cases d : n < 16384
  · exact .inr (.inl ⟨by omega, d, by rw [length_more (by omega), length_one (by omega)]⟩)
  · refine .inr (.inr ⟨by omega, ?_⟩)
    rw [length_more (by omega), length_more (by omega), length_one (by omega), Nat.div_div_eq_div_mul]

theorem two_prefix {b : Slice U8} {a x y : ℕ} : [x, y] <+: rest b a ↔
    ∃ h : a + 1 < b.val.length, b.val[a].val = x ∧ b.val[a + 1].val = y := by
  rw [prefix_cons, one_prefix, one_prefix]
  exact ⟨fun ⟨⟨_, u⟩, h, v⟩ => ⟨h, u, v⟩, fun ⟨h, u, v⟩ => ⟨⟨by omega, u⟩, h, v⟩⟩

theorem three_prefix {b : Slice U8} {a x y z : ℕ} : [x, y, z] <+: rest b a ↔
    ∃ h : a + 2 < b.val.length, b.val[a].val = x ∧ b.val[a + 1].val = y ∧ b.val[a + 2].val = z := by
  rw [prefix_cons, one_prefix, two_prefix]
  exact ⟨fun ⟨⟨_, u⟩, h, v⟩ => ⟨h, u, v⟩, fun ⟨h, u, v⟩ => ⟨⟨by omega, u⟩, h, v⟩⟩

/-- What the bytes say of a length that stands at place a. -/
theorem length_bytes {b : Slice U8} {a n : ℕ} (h : n < 2 ^ 21) (k : Spec.length n <+: rest b a) :
    (∃ l : a < b.val.length, b.val[a].val = n ∧ n < 128) ∨
    (∃ l : a + 1 < b.val.length, b.val[a].val = n % 128 + 128 ∧ b.val[a + 1].val = n / 128 ∧ 128 ≤ n ∧ n < 16384) ∨
    ∃ l : a + 2 < b.val.length, b.val[a].val = n % 128 + 128 ∧ b.val[a + 1].val = n / 128 % 128 + 128 ∧
      b.val[a + 2].val = n / 16384 ∧ 16384 ≤ n := by
  rcases length_cases n h with ⟨c, e⟩ | ⟨c, d, e⟩ | ⟨c, e⟩ <;> rw [e] at k
  · obtain ⟨l, u⟩ := one_prefix.1 k; exact .inl ⟨l, u, c⟩
  · obtain ⟨l, u, v⟩ := two_prefix.1 k; exact .inr (.inl ⟨l, u, v, c, d⟩)
  · obtain ⟨l, u, v, w⟩ := three_prefix.1 k; exact .inr (.inr ⟨l, u, v, w, c⟩)

theorem byte_wide (x : U8) : (core.convert.num.FromUsizeU8.from x).val = x.val := by simp

theorem length_spec (b : Slice U8) (a : Usize) (h : a.val ≤ b.val.length) :
    form.length b a ⦃ Reads (fun n => Spec.length n.val) (fun n => n.val < 2 ^ 21) b a.val ⦄ := by
  have big := usize_big
  have found : ∀ (n e : Usize), n.val < 2 ^ 21 → Spec.length n.val <+: rest b a.val →
      e.val = a.val + (Spec.length n.val).length →
      Reads (fun n => Spec.length n.val) (fun n => n.val < 2 ^ 21) b a.val (some (n, e)) := by
    intro n e l k he
    refine ⟨by rintro _ ⟨⟩; exact ⟨l, k, he, by have := prefix_le k; dsimp only; omega⟩, fun y ly ky => ?_⟩
    have : n.val = y.val := by
      rcases length_bytes l k with ⟨_, u⟩ | ⟨_, u⟩ | ⟨_, u⟩ <;>
        rcases length_bytes ly ky with ⟨_, v⟩ | ⟨_, v⟩ | ⟨_, v⟩ <;> omega
    rw [UScalar.eq_of_val_eq this]; rfl
  have next : ∀ (k : Usize), a.val + k.val < b.val.length → ∀ {β : Type} (f : U8 → Result β) (P : β → Prop),
      (∀ l : a.val + k.val < b.val.length, f b.val[a.val + k.val] ⦃ P ⦄) →
      (do let i ← a + k; let x ← Slice.index_usize b i; f x) ⦃ P ⦄ := by
    intro k l β f P hf
    refine spec_bind (plus b a k l.le) fun i hi => ?_
    rw [index_at b i (by omega)]
    simp only [bind_tc_ok, hi]
    exact hf l
  unfold form.length
  refine spec_bind (left_spec b a _ h) fun y hy => ?_
  simp only [UScalar.ofNatCore_val_eq] at hy
  split_ifs with k
  swap
  · refine ret (reads_none fun n l g => k (hy.2 ?_))
    rcases length_bytes l g with ⟨_, -⟩ | ⟨_, -⟩ | ⟨_, -⟩ <;> omega
  have l0 : a.val < b.val.length := hy.1 k
  rw [index_at b a l0]
  simp only [bind_tc_ok, lift, nums, byte_wide]
  have x0 := b.val[a.val].hBounds
  simp only [UScalarTy.U8_numBits_eq] at x0
  split_ifs with k1
  · refine spec_bind (plus b a 1#usize l0) fun e he => ret (found _ e ?_ ?_ ?_) <;> rw [byte_wide]
    · omega
    · rw [length_one k1]; exact one_prefix.2 ⟨l0, rfl⟩
    · rw [length_one k1]; exact he
  refine spec_bind (left_spec b a _ h) fun y hy => ?_
  simp only [UScalar.ofNatCore_val_eq] at hy
  split_ifs with k
  swap
  · refine ret (reads_none fun n l g => k (hy.2 ?_))
    rcases length_bytes l g with ⟨_, _⟩ | ⟨_, -⟩ | ⟨_, -⟩ <;> omega
  have l1 : a.val + 1 < b.val.length := hy.1 k
  refine next 1#usize l1 _ _ fun _ => ?_
  simp only [UScalar.ofNatCore_val_eq]
  have x1 := b.val[a.val + 1].hBounds
  simp only [UScalarTy.U8_numBits_eq] at x1
  split_ifs with k2
  · refine ret (reads_none fun n l g => ?_)
    rcases length_bytes l g with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  refine next 1#usize l1 _ _ fun _ => ?_
  simp only [UScalar.ofNatCore_val_eq]
  split_ifs with k3
  · step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    simp only [byte_wide] at h5 h6
    refine spec_bind (plus b a 2#usize l1) fun e he => ret ?_
    have e7 : Spec.length i7.val = [b.val[a.val].val, b.val[a.val + 1].val] := by
      rw [length_more (by omega), length_one (by omega)]
      congr 1
      · omega
      · congr 1; omega
    exact found _ e (by omega) (e7 ▸ two_prefix.2 ⟨l1, rfl, rfl⟩) (e7 ▸ he)
  refine spec_bind (left_spec b a _ h) fun y hy => ?_
  simp only [UScalar.ofNatCore_val_eq] at hy
  split_ifs with k
  swap
  · refine ret (reads_none fun n l g => k (hy.2 ?_))
    rcases length_bytes l g with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, -⟩ <;> omega
  have l2 : a.val + 2 < b.val.length := hy.1 k
  refine next 2#usize l2 _ _ fun _ => ?_
  simp only [UScalar.ofNatCore_val_eq]
  split_ifs with k4
  · refine ret (reads_none fun n l g => ?_)
    rcases length_bytes l g with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  refine next 2#usize l2 _ _ fun _ => ?_
  simp only [UScalar.ofNatCore_val_eq]
  split_ifs with k5
  · refine ret (reads_none fun n l g => ?_)
    rcases length_bytes l g with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  step as ⟨i12, h12⟩
  refine next 2#usize l2 _ _ fun _ => ?_
  simp only [UScalar.ofNatCore_val_eq]
  step as ⟨i16, h16⟩
  step as ⟨i17, h17⟩
  simp only [byte_wide] at h9 h10 h16
  refine spec_bind (plus b a 3#usize l2) fun e he => ret ?_
  have e17 : Spec.length i17.val = [b.val[a.val].val, b.val[a.val + 1].val, b.val[a.val + 2].val] := by
    rw [length_more (by omega), length_more (by omega), length_one (by omega)]
    congr 1
    · omega
    · congr 1
      · omega
      · congr 1; omega
  exact found _ e (by omega) (e17 ▸ three_prefix.2 ⟨l2, rfl, rfl, rfl⟩) (e17 ▸ he)

theorem string_spec (b : Slice U8) (a least most : Usize) (h : a.val ≤ b.val.length) (hm : most.val < 2 ^ 21) :
    form.string b a least most ⦃ Reads (fun s : Slice U8 => Spec.string (nats s.val))
      (fun s => least.val ≤ s.val.length ∧ s.val.length ≤ most.val) b a.val ⦄ := by
  unfold form.string
  simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
  refine spec_bind (length_spec b a h) fun o ⟨s1, c1⟩ => ?_
  have head : ∀ y : Slice U8, y.val.length ≤ most.val → Spec.string (nats y.val) <+: rest b a.val →
      o.map (·.1) = some y.len ∧ nats y.val <+: rest b (a.val + (Spec.length y.val.length).length) := fun y l k => by
    rw [Spec.string, prefix_split, nats_length] at k
    exact ⟨c1 y.len (by simp; omega) (by simpa using k.1), k.2⟩
  rcases o with _ | ⟨n, f⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact ret (reads_none fun y l k => by cases (head y l.2 k).1)
  obtain ⟨-, p1, e1, l1⟩ := s1 _ rfl
  dsimp only at p1 e1 l1
  have head : ∀ y : Slice U8, y.val.length ≤ most.val → Spec.string (nats y.val) <+: rest b a.val →
      y.val.length = n.val ∧ nats y.val <+: rest b f.val := fun y l k => by
    obtain ⟨u, v⟩ := head y l k
    have : n = y.len := by simpa using u
    have : y.val.length = n.val := by simp [this]
    exact ⟨this, by rwa [e1, ← this]⟩
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair, nums]
  split_ifs with k1 k2
  · exact ret (reads_none fun y l k => by have := (head y l.2 k).1; omega)
  · exact ret (reads_none fun y l k => by have := (head y l.2 k).1; omega)
  refine spec_bind (left_spec b f n l1) fun y hy => ?_
  split_ifs with k
  swap
  · refine ret (reads_none fun y l g => k (hy.2 ?_))
    obtain ⟨u, v⟩ := head y l.2 g
    have := prefix_le v
    simp at this; omega
  have l := hy.1 k
  refine spec_bind (plus b f n l) fun i hi => ?_
  simp only [bytes.bytes.Bytes.slice, core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound, bind_tc_ok, bytes.bytes.Bytes.first,
    bytes.bytes.Bytes.past, hi, l, le_add_iff_nonneg_right, zero_le, and_self, if_true, Nat.add_sub_cancel_left]
  have len : (Slice.part b f.val n.val).val.length = n.val := by simp; omega
  have pre : nats (Slice.part b f.val n.val).val <+: rest b f.val := take_prefix (part_val ..)
  refine spec_bind (plus b f n l) fun e he => ret ⟨?_, fun y ly g => ?_⟩
  · rintro _ ⟨⟩
    refine ⟨by dsimp only; omega, ?_, ?_, by dsimp only; omega⟩
    · simp only [Spec.string, prefix_split, nats_length, len]
      exact ⟨p1, e1 ▸ pre⟩
    · simp only [Spec.string, List.length_append, nats_length, len]
      omega
  · obtain ⟨u, v⟩ := head y ly.2 g
    rw [← slice_inj (same pre v (by simp only [nats_length]; omega))]; rfl

end Refine.ChainBoard.Proof
