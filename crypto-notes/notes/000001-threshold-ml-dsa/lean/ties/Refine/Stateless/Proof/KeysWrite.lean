import Refine.Stateless.Proof.KeysDecode
import Refine.Nunatak.Proof.Tags
/-! # Keys::encode, and the way back through Keys::decode -/
noncomputable section
namespace Refine.Stateless.Stored
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nunatak_stateless
open _root_.Stateless.Sessions (Tag)
open Refine.Nunatak (RustTag IsTag tagBytes slice_read vec_read at_array set_at)

/-! ## Places in a string of bytes -/

/-- x stands in B from place a on. -/
def At (B : Bytes) (a : ℕ) (x : Bytes) : Prop := ∃ p s, p.length = a ∧ B = p ++ (x ++ s)
theorem At.left {B a x y} (h : At B a (x ++ y)) : At B a x := by
  obtain ⟨p, s, e, rfl⟩ := h; exact ⟨p, y ++ s, e, by simp⟩
theorem At.right {B a x y} (h : At B a (x ++ y)) {b : ℕ} (hb : b = a + x.length) : At B b y := by
  obtain ⟨p, s, e, rfl⟩ := h; exact ⟨p ++ x, s, by simp [e, hb], by simp⟩
theorem At.range {B a} {f : ℕ → Bytes} {n j : ℕ} (h : At B a ((List.range n).flatMap f)) (hj : j < n) :
    At B (a + ((List.range j).flatMap f).length) (f j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    exacts [ih h.left c, h.right rfl]
theorem length_blocks {f : ℕ → Bytes} {L n : ℕ} (h : ∀ j < n, (f j).length = L) : ((List.range n).flatMap f).length = L * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih fun j hj => h j (by omega), h n (by omega), Nat.mul_succ]
theorem At.block {B a} {f : ℕ → Bytes} {L n j : ℕ} (h : At B a ((List.range n).flatMap f)) (hL : ∀ j < n, (f j).length = L)
    (hj : j < n) : At B (a + L * j) (f j) := by
  have := h.range hj
  rwa [length_blocks (n := j) fun i hi => hL i (by omega)] at this
theorem length_others {f : ℕ → Bytes} {L n me : ℕ} (h : ∀ j < n, j ≠ me → (f j).length = L) :
    ((List.range n).flatMap fun j => if j = me then [] else f j).length = L * slot me n := by
  induction n with
  | zero => simp [slot]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih fun j hj => h j (by omega),
      slot_succ]
    split_ifs with c
    · rfl
    · rw [h n (by omega) c, Nat.mul_succ]
theorem At.other {B a} {f : ℕ → Bytes} {L n me j : ℕ} (h : At B a ((List.range n).flatMap fun j => if j = me then [] else f j))
    (hL : ∀ j < n, j ≠ me → (f j).length = L) (hj : j < n) (ne : j ≠ me) : At B (a + L * slot me j) (f j) := by
  have := h.range hj
  rwa [length_others fun i hi => hL i (by omega), if_neg ne] at this
theorem At.get {l : List U8} {a x} (h : At (bytes l) a x) (i : ℕ) (hi : i < x.length) : (l[a + i]!).val = x[i].val := by
  obtain ⟨p, s, rfl, e⟩ := h
  have ll : p.length + i < l.length := by have := congrArg List.length e; simp at this; omega
  rw [getElem!_pos l _ ll, ← bytes_getD ll, e]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
theorem At.seg {l x : List U8} {a n} (h : At (bytes l) a (bytes x)) (hn : x.length = n) : x = seg l a n := by
  obtain ⟨p, s, rfl, e⟩ := h
  rw [← bytes_inj, Stored.seg, bytes_take, bytes_drop, e, ← hn]; simp
theorem At.u2 {l : List U8} {a n} (h : At (bytes l) a (le 2 n)) (hn : n < 2 ^ 16) : u2 l a = n := by
  have h0 := h.get 0 (by simp); have h1 := h.get 1 (by simp)
  simp only [le, List.getElem_map, List.getElem_range, Fin.val_ofNat, Nat.add_zero] at h0 h1
  rw [Stored.u2, h0, h1]; omega
theorem At.u3 {l : List U8} {a n} (h : At (bytes l) a (le 3 n)) (hn : n < 2 ^ 24) : u3 l a = n := by
  have h0 := h.get 0 (by simp); have h1 := h.get 1 (by simp); have h2 := h.get 2 (by simp)
  simp only [le, List.getElem_map, List.getElem_range, Fin.val_ofNat, Nat.add_zero] at h0 h1 h2
  rw [Stored.u3, h0, h1, h2]; omega
theorem At.tag {l : List U8} {a} {x : Tag} (h : At (bytes l) a (tagBytes x)) (r : Fin 9) :
    Stored.u3 l (a + 3 * r.val) = (x r).val := by
  obtain ⟨p, s, e, eb⟩ := h
  have ll : a + 27 ≤ l.length := by have := congrArg List.length eb; simp at this; omega
  have := r.isLt
  rw [Stored.u3, ← Nunatak.bitsAt_three l a r (by omega), eb, tagBytes]
  exact Nunatak.bitsAt_pack p s _ a e (fun i => lt_trans (ZMod.val_lt (x i)) (by norm_num [q])) (by norm_num) r

/-! ## The encoding -/

def values (v : List U32) : Bytes := (List.range v.length).flatMap fun i => le 3 (v[i]!).val
def tagOf (t : RustTag) : Tag := fun r => ((t.val[r.val]!).val : Fq)
def tagged (v : List RustTag) : Bytes := (List.range v.length).flatMap fun i => tagBytes (tagOf v[i]!)
/-- The set of key tags for the verifier w from the giver g. -/
def setOf (k : keys.Keys) (w g : ℕ) : List RustTag := ((k.key_tags.val[w]!).val[g]!).val
open Classical in
/-- The form under which two sets are stored. -/
def formOf (x y : List RustTag) : ℕ := if x = [] then (if y = [] then 0 else 2) else if y = [] then 1 else if x = y then 4 else 3
def form (k : keys.Keys) (w : ℕ) : ℕ := formOf (setOf k w (lower k.me.val w)) (setOf k w (higher k.me.val w))
def stored (k : keys.Keys) (w : ℕ) : Bytes :=
  tagged (setOf k w (lower k.me.val w)) ++ if form k w = 4 then [] else tagged (setOf k w (higher k.me.val w))
def flags (k : keys.Keys) (n : ℕ) : ℕ := ∑ w ∈ Finset.range n, if k.lacks.val[w]! then 2 ^ w else 0
/-- The party at place i among those other than me. -/
def other (me i : ℕ) : ℕ := if i < me then i else i + 1
def mark (k : keys.Keys) (i : ℕ) : ℕ := if i = 0 then flags k 4 else form k (other k.me.val (i - 1))
/-- The keys have the short form. -/
def Short (k : keys.Keys) : Prop := (∀ i < 4, mark k i = if i = 0 then 0 else 4) ∧
  ∀ l < 4, bytes (k.names.val[l]!).val = List.replicate 64 0
open Classical in
def tail (k : keys.Keys) : Bytes := if Short k then [] else
  ((List.range 4).flatMap fun l => bytes (k.names.val[l]!).val) ++ (List.range 4).flatMap fun i => le 1 (mark k i)
def enc (k : keys.Keys) : Bytes :=
  le 1 k.me.val ++ bytes k.kd.val ++ ((List.range 4).flatMap fun j => bytes (k.seeds.val[j]!).val) ++
  ((List.range 4).flatMap fun j => bytes (k.pair.val[j]!).val) ++ bytes k.cookie.val ++ bytes k.pk.val ++
  ((List.range 1536).flatMap fun i => le 2 (4096 - (k.t0.val[i]!).val).toNat) ++
  ((List.range 4).flatMap fun j => if j = k.me.val then [] else values (k.pieces.val[j]!).val) ++
  (((List.range 4).flatMap fun j => if j = k.me.val then [] else stored k j) ++ tail k) ++ le 4 k.rules.val
/-- The count of sets in the first n forms. -/
def sets (k : keys.Keys) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if mark k (1 + i) = 0 then 0 else if mark k (1 + i) = 3 then 2 else 1
theorem values_length (v : List U32) : (values v).length = 3 * v.length := length_blocks fun _ _ => by simp
theorem tagged_length (v : List RustTag) : (tagged v).length = 27 * v.length := length_blocks fun _ _ => by simp

/-- A loop over 0..n that appends f i in turn i. -/
theorem append_loop (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (f : ℕ → Bytes) (n : Usize) (out : alloc.vec.Vec U8) (L : ℕ) (hL : ∀ i < n.val, (f i).length ≤ L)
    (hs : ∀ (i : Usize) it it' (o : alloc.vec.Vec U8), i.val < n.val → nextOf it = ok (some i, it') →
      o.val.length ≤ out.val.length + L * i.val → body (it, o) ⦃ r => ∃ o', r = cont (it', o') ∧ bytes o'.val = bytes o.val ++ f i.val ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) ⦃ r => r = done o ⦄) :
    loop body (⟨0#usize, n⟩, out) ⦃ r => bytes r.val = bytes out.val ++ (List.range n.val).flatMap f ⦄ := by
  refine index_loop _ (fun k o => bytes o.val = bytes out.val ++ (List.range k).flatMap f ∧
    o.val.length ≤ out.val.length + L * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h, l⟩
    refine spec_mono (hs i it it' o hi e l) ?_
    rintro _ ⟨o', rfl, e'⟩
    refine ⟨_, rfl, by rw [e', h, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc], ?_⟩
    have := congrArg List.length e'
    have := hL _ hi
    simp only [bytes_length, List.length_append] at *
    rw [Nat.mul_succ]; omega
  · rintro it it' o e ⟨h, -⟩
    exact spec_mono (hd it it' o e) fun _ h' => ⟨o, h', h⟩
theorem le_take (x : ℕ) : (le 4 x).take 3 = le 3 x := by simp [le, List.range_succ]
theorem put_values_spec (v : Slice U32) (out : alloc.vec.Vec U8) (h : out.val.length + 3 * v.val.length ≤ Usize.max) :
    keys.put_values v out ⦃ r => bytes r.val = bytes out.val ++ values v.val ⦄ := by
  have := three
  unfold keys.put_values keys.put_values_loop
  refine append_loop _ _ v.len out 3 (by simp) ?_ ?_
  · intro i it it' o hi e l
    have hi : i.val < v.val.length := by simpa using hi
    simp only [keys.put_values_loop.body, e, bind_tc_ok]
    step with slice_read as ⟨x, ex⟩
    step as ⟨a, ea⟩
    step as ⟨s, es⟩
    have e3 : s.val = a.val.take 3 := by rw [es, three]; simp [List.slice]
    step with extend_spec o s (by rw [e3]; simp; omega) as ⟨r, er⟩
    refine ⟨_, rfl, ?_⟩
    rw [er, bytes_append, e3, bytes_take, ← le_take, ← ex, ← u32_to_le, ea]; simp [core.num.U32.to_le_bytes]
  · intro it it' o e; simp [keys.put_values_loop.body, e]
theorem put_tags_spec (v : Slice RustTag) (out : alloc.vec.Vec U8) (h : out.val.length + 27 * v.val.length ≤ Usize.max)
    (hv : ∀ i < v.val.length, ∀ r < 9, ((v.val[i]!).val[r]!).val < q) :
    keys.put_tags v out ⦃ r => bytes r.val = bytes out.val ++ tagged v.val ⦄ := by
  unfold keys.put_tags keys.put_tags_loop
  refine append_loop _ _ v.len out 27 (by simp) ?_ ?_
  · intro i it it' o hi e l
    have hi : i.val < v.val.length := by simpa using hi
    simp only [keys.put_tags_loop.body, e, bind_tc_ok]
    step with slice_read as ⟨x, ex⟩
    step with Nunatak.encode_spec x o (x := tagOf x) (residues (by simp) (ex ▸ hv _ hi)) (by omega) as ⟨r, er⟩
    exact ⟨_, rfl, ex ▸ er⟩
  · intro it it' o e; simp [keys.put_tags_loop.body, e]
theorem low_bytes (x y : I32) (h : -4096 < x.val ∧ x.val ≤ 4096) (e : y.val = 4096 - x.val) :
    (IScalar.hcast .U16 y).val = (4096 - x.val).toNat := by
  rw [IScalar.hcast_val_eq, e]
  simp only [UScalarTy.numBits]; omega
theorem other_slot {me j : ℕ} (ne : j ≠ me) : other me (slot me j) = j := by unfold other slot; split_ifs <;> omega
theorem mark_slot {k : keys.Keys} {j : ℕ} (ne : j ≠ k.me.val) : mark k (1 + slot k.me.val j) = form k j := by
  rw [mark, if_neg (by omega), Nat.add_sub_cancel_left, other_slot ne]
theorem form_le (k : keys.Keys) (w : ℕ) : form k w ≤ 4 := by unfold form formOf; split_ifs <;> omega
theorem flags_lt (k : keys.Keys) (n : ℕ) : flags k n < 2 ^ n := by
  induction n with
  | zero => simp [flags]
  | succ n ih => rw [flags, Finset.sum_range_succ, ← flags, pow_succ]; split_ifs <;> omega
theorem flags_bit (k : keys.Keys) {j : ℕ} (hj : j < 4) : (flags k 4).testBit j = k.lacks.val[j]! := by
  simp only [flags, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  interval_cases j <;> cases k.lacks.val[0]! <;> cases k.lacks.val[1]! <;> cases k.lacks.val[2]! <;>
    cases k.lacks.val[3]! <;> decide
theorem mark_lt (k : keys.Keys) (i : ℕ) : mark k i < 16 := by
  have := flags_lt k 4; have := form_le k (other k.me.val (i - 1))
  unfold mark; split_ifs <;> omega
theorem set_length {k : keys.Keys} (h : Shaped k) {w g : ℕ} (hw : w < 4) (hg : g < 4) :
    (tagged (setOf k w g)).length = if setOf k w g = [] then 0 else 76032 := by
  rw [tagged_length]
  split_ifs with c
  · rw [c]; rfl
  · rw [setOf, ((h.tags w hw g hg).resolve_left c).1]
theorem stored_length {k : keys.Keys} (h : Shaped k) {w : ℕ} (hw : w < 4) (ne : w ≠ k.me.val) :
    (stored k w).length = 76032 * if form k w = 0 then 0 else if form k w = 3 then 2 else 1 := by
  obtain ⟨g1, g2, -⟩ := givers_are h.me hw ne
  rw [stored, List.length_append, set_length h hw (g1.trans g2), apply_ite List.length, set_length h hw g2, form, formOf]
  split_ifs <;> simp_all
theorem stored_prefix {k : keys.Keys} (h : Shaped k) {n : ℕ} (hn : n ≤ 4) :
    ((List.range n).flatMap fun j => if j = k.me.val then [] else stored k j).length = 76032 * sets k (slot k.me.val n) := by
  induction n with
  | zero => simp [slot, sets]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih (by omega), slot_succ]
    split_ifs with c
    · rfl
    · rw [stored_length h (by omega) c, sets, sets, Finset.sum_range_succ, mark_slot c, Nat.mul_add]
theorem sets_le (k : keys.Keys) (n : ℕ) : sets k n ≤ 2 * n := by
  induction n with
  | zero => simp [sets]
  | succ n ih => rw [sets, Finset.sum_range_succ, ← sets]; split_ifs <;> omega
theorem slot_four {me : ℕ} (h : me < 4) : slot me 4 = 3 := by unfold slot; split <;> omega
theorem Short.sets {k : keys.Keys} (s : Short k) : sets k 3 = 3 := by
  simp [Stored.sets, Finset.sum_range_succ, s.1 1 (by omega), s.1 2 (by omega), s.1 3 (by omega)]
theorem names_length (k : keys.Keys) : ((List.range 4).flatMap fun l => bytes (k.names.val[l]!).val).length = 256 :=
  length_blocks (L := 64) (by simp)
theorem marks_length (k : keys.Keys) : ((List.range 4).flatMap fun i => le 1 (mark k i)).length = 4 :=
  length_blocks (L := 1) (by simp)
open Classical in
theorem tail_length (k : keys.Keys) : (tail k).length = if Short k then 0 else 260 := by
  unfold tail; split_ifs
  exacts [rfl, by rw [List.length_append, names_length, marks_length]]
theorem enc_length {k : keys.Keys} (h : Shaped k) : (enc k).length = 30721 + 76032 * sets k 3 + (tail k).length + 4 := by
  have me := h.me
  simp only [enc, List.length_append, le_length, bytes_length, h.pk_length]
  rw [length_blocks (L := 32) (by simp), length_blocks (L := 32) (by simp), length_blocks (L := 2) (by simp),
    length_others (L := 8448) fun j hj ne => by rw [values_length, (h.pieces j hj ne).1], stored_prefix h le_rfl, slot_four me]
  simp; omega

theorem top_zero (d : U32) : (d ||| core.num.U32.wrapping_sub 0#u32 d).val >>> 31 = 0 ↔ d.val = 0 := by
  have e : (core.num.U32.wrapping_sub 0#u32 d).val = (2 ^ 32 - d.val) % 2 ^ 32 := by simp [U32.size, U32.numBits]
  have := d.hBounds
  rw [UScalar.val_or, Nat.shiftRight_or_distrib, Nat.or_eq_zero_iff, e, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  simp only [UScalarTy.numBits] at this
  omega
theorem ext_at {T : Type} [Inhabited T] {a b : List T} {n : ℕ} (ha : a.length = n) (hb : b.length = n)
    (h : ∀ i < n, a[i]! = b[i]!) : a = b := List.ext_getElem (ha.trans hb.symm) fun i h1 h2 => by
  rw [← getElem!_pos a i h1, ← getElem!_pos b i h2]; exact h i (ha ▸ h1)
theorem alike_spec (a b : Slice RustTag) : keys.alike a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  have rows : nunatak.params.TAG_ROWS.val = 9 := by unfold nunatak.params.TAG_ROWS; rfl
  unfold keys.alike
  refine spec_ite (fun c => (spec_ok _).2 ⟨nofun, fun e => by have := congrArg List.length e; scalar_tac⟩) fun c => ?_
  have len : a.val.length = b.val.length := by scalar_tac
  have row (d : U32) (k : Usize) (hk : k.val < a.val.length) :
      keys.alike_loop0_loop0 ⟨0#usize, nunatak.params.TAG_ROWS⟩ a b d k ⦃ o =>
        o.val = 0 ↔ d.val = 0 ∧ a.val[k.val]! = b.val[k.val]! ⦄ := by
    unfold keys.alike_loop0_loop0
    refine index_loop _ (fun n (o : U32) => o.val = 0 ↔ d.val = 0 ∧
      ∀ r < n, (a.val[k.val]!).val[r]! = (b.val[k.val]!).val[r]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro r it it' o hr e hI
      simp only [keys.alike_loop0_loop0.body, e, bind_tc_ok]
      rw [rows] at hr
      step with slice_read as ⟨x, ex⟩
      step with at_array as ⟨u, eu⟩
      step with slice_read as ⟨y, ey⟩
      step with at_array as ⟨v, ev⟩
      step as ⟨z, ez⟩
      step as ⟨o', eo⟩
      refine ⟨_, rfl, ?_⟩
      rw [eo, UScalar.val_or, Nat.or_eq_zero_iff, hI, Nat.forall_lt_succ_right, ez, UScalar.val_xor, Nat.xor_eq_zero_iff,
        ← ex, ← ey, ← eu, ← ev, and_assoc]
      exact and_congr_right fun _ => and_congr_right fun _ => ⟨UScalar.eq_of_val_eq, congrArg _⟩
    · rintro it it' o e hI
      simp only [keys.alike_loop0_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, hI.trans (and_congr_right fun _ => ⟨fun h => ?_, fun h r _ => by rw [h]⟩)⟩
      exact (Std.Array.eq_iff _ _).2 (ext_at (n := 9) (by simp) (by simp) (by rwa [rows] at h))
  have all : keys.alike_loop0 ⟨0#usize, a.len⟩ a b 0#u32 ⦃ o => o.val = 0 ↔ a.val = b.val ⦄ := by
    unfold keys.alike_loop0
    refine index_loop _ (fun n (o : U32) => o.val = 0 ↔ ∀ k < n, a.val[k]! = b.val[k]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro k it it' o hk e hI
      simp only [keys.alike_loop0.body, e, bind_tc_ok]
      step with row o k (by simpa using hk) as ⟨o', eo⟩
      exact ⟨_, rfl, by rw [eo, hI, Nat.forall_lt_succ_right]⟩
    · rintro it it' o e hI
      simp only [keys.alike_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hI.trans ⟨fun h => ext_at rfl len.symm (by simpa using h), fun h _ _ => by rw [h]⟩⟩
  step with all as ⟨d, ed⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  rw [← ed, ← top_zero d, ← e3, ← e4, ← e5, e6]
  simp only [decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
theorem form_of_spec (a b : Slice RustTag) : keys.form_of a b ⦃ r => r.val = formOf a.val b.val ⦄ := by
  obtain ⟨f0, f1, f2, f3, f4⟩ := forms
  have empty (s : Slice RustTag) : core.slice.Slice.is_empty s ⦃ r => r = true ↔ s.val = [] ⦄ := by
    simp [core.slice.Slice.is_empty]
  unfold keys.form_of formOf
  step with empty as ⟨x, ex⟩
  refine spec_ite (fun c => ?_) fun c => ?_
  · step with empty as ⟨y, ey⟩
    rw [if_pos (ex.1 c)]
    exact spec_ite (fun d => (spec_ok _).2 (by rw [if_pos (ey.1 d), f0])) fun d => (spec_ok _).2 (by rw [if_neg (mt ey.2 d), f2])
  · step with empty as ⟨y, ey⟩
    rw [if_neg (mt ex.2 c)]
    refine spec_ite (fun d => (spec_ok _).2 (by rw [if_pos (ey.1 d), f1])) fun d => ?_
    step with alike_spec as ⟨z, ez⟩
    rw [if_neg (mt ey.2 d)]
    exact spec_ite (fun u => (spec_ok _).2 (by rw [if_pos (ez.1 u), f4])) fun u => (spec_ok _).2 (by rw [if_neg (mt ez.2 u), f3])
theorem set_small {k : keys.Keys} (h : Shaped k) {w g : ℕ} (hw : w < 4) (hg : g < 4) : (setOf k w g).length ≤ 2816 ∧
    ∀ i < (setOf k w g).length, ∀ r < 9, (((setOf k w g)[i]!).val[r]!).val < q := by
  rcases h.tags w hw g hg with c | c
  · rw [show setOf k w g = [] from c]; simp
  · exact ⟨c.1.le, fun i hi => c.2 i (c.1 ▸ hi)⟩
theorem sets_loop (k : keys.Keys) (h : Shaped k) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 2 ^ 20) :
    keys.Keys.put_key_tags_loop0 k ⟨0#usize, params.PARTIES⟩ k.lacks k.key_tags out (.repeat 4#usize 0#u8) 1#usize ⦃ o m =>
      bytes o.val = bytes out.val ++ ((List.range 4).flatMap fun j => if j = k.me.val then [] else stored k j) ∧
      ∀ i < 4, (m.val[i]!).val = mark k i ⦄ := by
  have h4 := parties; have big := usize_big; have me := h.me
  obtain ⟨-, -, -, -, f4⟩ := forms
  unfold keys.Keys.put_key_tags_loop0
  refine index_loop _ (fun n (x : alloc.vec.Vec U8 × Std.Array U8 4#usize × Usize) =>
    bytes x.1.val = bytes out.val ++ ((List.range n).flatMap fun j => if j = k.me.val then [] else stored k j) ∧
    x.2.2.val = 1 + slot k.me.val n ∧ (x.2.1.val[0]!).val = flags k n ∧
    ∀ i < slot k.me.val n, (x.2.1.val[1 + i]!).val = mark k (1 + i)) _ _ _ _ (by simp) ⟨by simp, by simp [slot], rfl, by simp [slot]⟩ ?_ ?_
  · rintro w it it' ⟨o, m, n⟩ hw e ⟨h1, h2, h3, h5⟩
    simp only [keys.Keys.put_key_tags_loop0.body, e, bind_tc_ok]
    dsimp only at h1 h2 h3 h5
    rw [h4] at hw
    step with at_array as ⟨b, eb⟩
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step with at_array as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨_, back, _, eback⟩
    have fl : i3.val = flags k (w.val + 1) := by
      have p : 2 ^ w.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have s : i1.val = i.val * 2 ^ w.val := by
        rw [e1, Nat.shiftLeft_eq]
        refine Nat.mod_eq_of_lt ?_
        have : i.val ≤ 1 := by rw [ei]; cases b <;> simp
        simp only [U8.size, U8.numBits, UScalarTy.numBits]
        nlinarith
      rw [e3, or_high (k := w.val) (by rw [e2]; exact h3 ▸ flags_lt k _) s, e2, flags, Finset.sum_range_succ, ← flags, ← eb, ei]
      congr 1
      cases b <;> simp
    refine spec_ite (fun c => ?_) fun c => ?_
    · have ne : w.val ≠ k.me.val := by scalar_tac
      obtain ⟨g1, g2, -⟩ := givers_are me hw ne
      have sl : slot k.me.val w.val ≤ 2 := by unfold slot; split <;> omega
      have lo : o.val.length ≤ 2 ^ 20 + 76032 * 4 := by
        have := congrArg List.length h1
        have := sets_le k (slot k.me.val w.val)
        rw [List.length_append, stored_prefix h hw.le, bytes_length, bytes_length] at *
        omega
      step with givers_spec k.me w me hw ne as ⟨g, gl, gh⟩
      step with at_array as ⟨i4, e4⟩
      step with at_array as ⟨a2, ea2⟩
      step with at_array a2 i4 (show i4.val < 4 by rw [(congrArg UScalar.val e4).trans gl]; omega) as ⟨v, ev⟩
      step with at_array as ⟨i5, e5⟩
      step with at_array as ⟨a3, ea3⟩
      step with at_array a3 i5 (show i5.val < 4 by rw [(congrArg UScalar.val e5).trans gh]; omega) as ⟨v1, ev1⟩
      have sv : v.val = setOf k w.val (lower k.me.val w.val) := by rw [ev, ea2, e4, ← gl]; rfl
      have sv1 : v1.val = setOf k w.val (higher k.me.val w.val) := by rw [ev1, ea3, e5, ← gh]; rfl
      step with form_of_spec as ⟨i6, e6⟩
      rw [deref_val, deref_val, sv, sv1, ← form] at e6
      step as ⟨m2, em⟩
      step with at_array as ⟨i7, e7⟩
      step with at_array as ⟨a4, ea4⟩
      step with at_array a4 i7 (show i7.val < 4 by rw [(congrArg UScalar.val e7).trans gl]; omega) as ⟨v2, ev2⟩
      have sv2 : v2.val = setOf k w.val (lower k.me.val w.val) := by rw [ev2, ea4, e7, ← gl]; rfl
      have t1 := set_small h hw (g1.trans g2)
      have t2 := set_small h hw g2
      step with put_tags_spec v2.deref o (by rw [deref_val, sv2]; omega) (by rw [deref_val, sv2]; exact t1.2) as ⟨o1, eo1⟩
      rw [deref_val, sv2] at eo1
      have at' (j : ℕ) : m2.val[j]! = if j = n.val then i6 else if j = 0 then i3 else m.val[j]! := by
        rw [em, eback, Std.Array.set_val_eq, set_at _ _ _ _ (by simp; omega), Std.Array.set_val_eq,
          set_at _ _ _ _ (by simp)]
        rfl
      step with at_array m2 n (by simp; omega) as ⟨i8, e8⟩
      rw [at', if_pos rfl] at e8
      have two : (if (i8 != keys.SHARED) = true then do
            let i9 ← Array.index_usize g 1#usize
            let a5 ← Array.index_usize k.key_tags w
            let v3 ← Array.index_usize a5 i9
            keys.put_tags v3.deref o1
          else ok o1) ⦃ o2 => bytes o2.val = bytes o.val ++ stored k w.val ⦄ := by
        refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 ?_
        · have l1 : o1.val.length ≤ 2 ^ 20 + 76032 * 5 := by
            have := congrArg List.length eo1
            rw [List.length_append, tagged_length, bytes_length, bytes_length] at this
            omega
          step with at_array as ⟨i9, e9⟩
          step with at_array as ⟨a5, ea5⟩
          step with at_array a5 i9 (show i9.val < 4 by rw [(congrArg UScalar.val e9).trans gh]; omega) as ⟨v3, ev3⟩
          have sv3 : v3.val = setOf k w.val (higher k.me.val w.val) := by rw [ev3, ea5, e9, ← gh]; rfl
          step with put_tags_spec v3.deref o1 (by rw [deref_val, sv3]; omega) (by rw [deref_val, sv3]; exact t2.2) as ⟨o2, eo2⟩
          rw [eo2, eo1, deref_val, sv3, stored, if_neg (by rw [← e6, ← e8]; scalar_tac), List.append_assoc]
        · rw [eo1, stored, if_pos (by rw [← e6, ← e8]; scalar_tac), List.append_nil]
      step with two as ⟨o2, eo2⟩
      step as ⟨n1, en1⟩
      refine ⟨_, rfl, ?_, ?_, ?_, fun j hj => ?_⟩ <;> dsimp only
      · rw [eo2, h1, List.range_succ, List.flatMap_append, List.flatMap_singleton, if_neg ne, List.append_assoc]
      · rw [slot_succ, if_neg ne]; omega
      · rw [at', if_neg (by omega), if_pos rfl, fl]
      · rw [slot_succ, if_neg ne] at hj
        rw [at']
        split_ifs with u u'
        · rw [e6, show j = slot k.me.val w.val by omega, mark_slot ne]
        · omega
        · exact h5 j (by omega)
    · have eq : w.val = k.me.val := by scalar_tac
      have at' (j : ℕ) : (back i3).val[j]! = if j = 0 then i3 else m.val[j]! := by
        rw [eback, Std.Array.set_val_eq, set_at _ _ _ _ (by simp)]
        rfl
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, fun j hj => ?_⟩ <;> dsimp only
      · rw [h1, List.range_succ, List.flatMap_append, List.flatMap_singleton, if_pos eq, List.append_nil]
      · rw [slot_succ, if_pos eq, h2]
      · rw [at', if_pos rfl, fl]
      · rw [slot_succ, if_pos eq] at hj
        rw [at', if_neg (by omega), h5 j hj]
  · rintro it it' ⟨o, m, n⟩ e ⟨h1, -, h3, h5⟩
    simp only [keys.Keys.put_key_tags_loop0.body, e, bind_tc_ok]
    rw [h4] at h1 h3 h5
    rw [slot_four me] at h5
    refine (spec_ok _).2 ⟨_, rfl, h1, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | p
    · exact h3
    · have := h5 (i - 1) (by omega)
      rwa [show 1 + (i - 1) = i by omega] at this
theorem names_ne (a b : Std.Array (Std.Array U8 64#usize) 4#usize) : core.array.equality.PartialEqArray.ne
    (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) a b = ok (decide (a ≠ b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec
    (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) a.to_slice b.to_slice fun x y => by simp [array_ne])
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  have same (I : core.cmp.PartialEq (Std.Array U8 64#usize) (Std.Array U8 64#usize)) :
      core.array.equality.PartialEqArray.eq I a b = core.slice.cmp.PartialEqSlice.eq I a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [core.array.equality.PartialEqArray.ne, same, e, e']
  simp
theorem put_key_tags_spec (k : keys.Keys) (h : Shaped k) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 2 ^ 20) :
    keys.Keys.put_key_tags k out ⦃ o => bytes o.val = bytes out.val ++
      (((List.range 4).flatMap fun j => if j = k.me.val then [] else stored k j) ++ tail k) ⦄ := by
  have h4 := parties; have big := usize_big
  obtain ⟨-, -, -, -, f4⟩ := forms
  unfold keys.Keys.put_key_tags
  step with sets_loop k h out ho as ⟨o, m, eo, em⟩
  have lo : o.val.length ≤ 2 ^ 21 := by
    have := congrArg List.length eo
    have := sets_le k (slot k.me.val 4)
    rw [List.length_append, stored_prefix h le_rfl, bytes_length, bytes_length, slot_four h.me] at *
    omega
  have whole : m = keys.WHOLE ↔ ∀ i < 4, mark k i = if i = 0 then 0 else 4 := by
    have w (i : ℕ) (hi : i < 4) : (keys.WHOLE.val[i]!).val = if i = 0 then 0 else 4 := by
      unfold keys.WHOLE
      interval_cases i
      exacts [rfl, f4, f4, f4]
    exact ⟨fun e i hi => by rw [← em i hi, e, w i hi], fun e => (Std.Array.eq_iff _ _).2 (ext_at (n := 4) (by simp) (by simp)
      fun i hi => UScalar.eq_of_val_eq (by rw [em i hi, e i hi, w i hi]))⟩
  have unnamed : k.names = .repeat 4#usize link.UNNAMED ↔ ∀ l < 4, bytes (k.names.val[l]!).val = List.replicate 64 0 := by
    have z : bytes link.UNNAMED.val = List.replicate 64 0 := by unfold link.UNNAMED; rfl
    have w (l : ℕ) (hl : l < 4) : (Std.Array.repeat 4#usize link.UNNAMED).val[l]! = link.UNNAMED := by
      interval_cases l <;> rfl
    exact ⟨fun e l hl => by rw [e, w l hl, z], fun e => (Std.Array.eq_iff _ _).2 (ext_at (n := 4) (by simp) (by simp)
      fun l hl => (Std.Array.eq_iff _ _).2 (bytes_inj.1 (by rw [e l hl, w l hl, z])))⟩
  have long (s : ¬ Short k) : (do
      let out2 ← keys.Keys.put_key_tags_loop1 ⟨0#usize, params.PARTIES⟩ k.names o
      let s ← lift (Array.to_slice m)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s) ⦃ r => bytes r.val = bytes out.val ++
        (((List.range 4).flatMap fun j => if j = k.me.val then [] else stored k j) ++ tail k) ⦄ := by
    step with show keys.Keys.put_key_tags_loop1 ⟨0#usize, params.PARTIES⟩ k.names o ⦃ r => bytes r.val = bytes o.val ++
        (List.range params.PARTIES.val).flatMap fun j => bytes (k.names.val[j]!).val ⦄ from append_loop _ _ _ _ 64 (by simp)
      (fun i it it' o hi e l => by
        simp only [keys.Keys.put_key_tags_loop1.body, e, bind_tc_ok]
        step with at_array as ⟨a, ea⟩
        step as ⟨s, es⟩
        step with extend_spec o s (by rw [es]; simp; omega) as ⟨r, er⟩
        exact ⟨_, rfl, by rw [er, bytes_append, es, ea, Std.Array.val_to_slice]⟩)
      (fun it it' o e => by simp [keys.Keys.put_key_tags_loop1.body, e]) as ⟨o2, b2⟩
    rw [h4] at b2
    have l2 : o2.val.length = o.val.length + 256 := by
      rw [← bytes_length, b2, List.length_append, names_length, bytes_length]
    step as ⟨s1, es⟩
    step with extend_spec o2 s1 (by rw [es]; simp; omega) as ⟨r, er⟩
    have bm : bytes m.val = (List.range 4).flatMap fun i => le 1 (mark k i) := by
      obtain ⟨a, b, c, d, e⟩ : ∃ a b c d, m.val = [a, b, c, d] := List.length_eq_four.1 (by simp)
      have e0 := em 0 (by omega); have e1 := em 1 (by omega); have e2 := em 2 (by omega); have e3 := em 3 (by omega)
      rw [e] at e0 e1 e2 e3 ⊢
      simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_singleton, ← e0, ← e1,
        ← e2, ← e3, le_one]
      rfl
    rw [er, bytes_append, b2, eo, es, Std.Array.val_to_slice, bm, tail, if_neg s]
    simp only [List.append_assoc]
  rw [array_ne, bind_tc_ok]
  refine spec_ite (fun c => long fun s => by simpa [whole.2 s.1] using c) fun c => ?_
  rw [names_ne, bind_tc_ok]
  refine spec_ite (fun d => long fun s => by simpa [unnamed.2 s.2] using d) fun d => (spec_ok _).2 ?_
  rw [eo, tail, if_pos ⟨whole.1 (by simpa using c), unnamed.1 (by simpa using d)⟩, List.append_nil]

theorem encode_spec [nunatak_stateless.Ext] (hv : ∀ v p x, Brief p → Brief x → oracle.view_at v p x ⦃ _ => True ⦄)
    (k : keys.Keys) (h : Shaped k) : keys.Keys.encode k ⦃ v => ∃ s d, bytes s.val = enc k ∧
      keys.stored_digest k.rules s = ok d ∧ v.val.val = s.val ++ d.val ⦄ := by
  have h4 := parties; have hc := commit_len; have big := usize_big; have me := h.me; have pk := h.pk_length
  have len {a : List U8} {B : Bytes} (e : bytes a = B) : a.length = B.length := by rw [← e, bytes_length]
  have keyed (a : Std.Array (Std.Array U8 32#usize) 4#usize) :
    ((List.range 4).flatMap fun j => bytes (a.val[j]!).val).length = 128 := length_blocks (L := 32) (by simp)
  unfold keys.Keys.encode
  step as ⟨n, en⟩
  step as ⟨m, em⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity U8 n) m (by rw [with_capacity_val]; simp; omega) as ⟨o1, e1⟩
  have b1 : bytes o1.val = le 1 k.me.val := by
    rw [e1, show k.me.val = m.val by rw [em, UScalar.cast_val_eq]; exact (Nat.mod_eq_of_lt (by simp; omega)).symm, le_one]; rfl
  step as ⟨s, es⟩
  step with extend_spec o1 s (by rw [len b1, es]; simp; omega) as ⟨o2, e2⟩
  have b2 : bytes o2.val = le 1 k.me.val ++ bytes k.kd.val := by rw [e2, bytes_append, b1, es, Std.Array.val_to_slice]
  have l2 : o2.val.length = 65 := by rw [len b2]; simp
  step with show keys.Keys.encode_loop0 ⟨0#usize, params.PARTIES⟩ k.seeds o2 ⦃ r => bytes r.val = bytes o2.val ++
      (List.range params.PARTIES.val).flatMap fun j => bytes (k.seeds.val[j]!).val ⦄ from append_loop _ _ _ _ 32 (by simp)
    (fun i it it' o hi e l => by
      simp only [keys.Keys.encode_loop0.body, e, bind_tc_ok]
      step with at_array as ⟨a, ea⟩
      step as ⟨s, es⟩
      step with extend_spec o s (by rw [es]; simp; omega) as ⟨r, er⟩
      exact ⟨_, rfl, by rw [er, bytes_append, es, ea, Std.Array.val_to_slice]⟩)
    (fun it it' o e => by simp [keys.Keys.encode_loop0.body, e]) as ⟨o3, b3⟩
  rw [h4, b2] at b3
  have l3 : o3.val.length = 193 := by rw [len b3, List.length_append, keyed]; simp
  step with show keys.Keys.encode_loop1 ⟨0#usize, params.PARTIES⟩ k.pair o3 ⦃ r => bytes r.val = bytes o3.val ++
      (List.range params.PARTIES.val).flatMap fun j => bytes (k.pair.val[j]!).val ⦄ from append_loop _ _ _ _ 32 (by simp)
    (fun i it it' o hi e l => by
      simp only [keys.Keys.encode_loop1.body, e, bind_tc_ok]
      step with at_array as ⟨a, ea⟩
      step as ⟨s, es⟩
      step with extend_spec o s (by rw [es]; simp; omega) as ⟨r, er⟩
      exact ⟨_, rfl, by rw [er, bytes_append, es, ea, Std.Array.val_to_slice]⟩)
    (fun it it' o e => by simp [keys.Keys.encode_loop1.body, e]) as ⟨o4, b4⟩
  have l4 : o4.val.length = 321 := by rw [len b4, h4, List.length_append, keyed, bytes_length, l3]
  rw [h4, b3] at b4
  step as ⟨s1, es1⟩
  step with extend_spec o4 s1 (by rw [es1]; simp; omega) as ⟨o5, e5⟩
  have l5 : o5.val.length = 353 := by rw [e5, es1]; simp [l4]
  step with extend_spec o5 k.pk.deref (by simp; omega) as ⟨o6, e6⟩
  have l6 : o6.val.length = 2305 := by rw [e6]; simp [l5, pk]
  step with show keys.Keys.encode_loop2 ⟨0#usize, params.COMMIT_LEN⟩ k.t0 o6 ⦃ r => bytes r.val = bytes o6.val ++
      (List.range params.COMMIT_LEN.val).flatMap fun i => le 2 (4096 - (k.t0.val[i]!).val).toNat ⦄ from
    append_loop _ _ _ _ 2 (by simp) (fun i it it' o hi e l => by
      have := h.t0.1
      have r := h.t0.2 i.val (by omega)
      simp only [keys.Keys.encode_loop2.body, e, bind_tc_ok]
      step with vec_read as ⟨x, ex⟩
      rw [← ex] at r
      step as ⟨y, ey⟩
      step as ⟨z, ez⟩
      step as ⟨a, ea⟩
      step as ⟨s, es⟩
      step with extend_spec o s (by rw [es]; simp; omega) as ⟨r', er⟩
      refine ⟨_, rfl, ?_⟩
      rw [er, bytes_append, es, Std.Array.val_to_slice, ← ex, ← low_bytes x y r ey, ← ez, ← u16_to_le, ea]
      simp [core.num.U16.to_le_bytes])
    (fun it it' o e => by simp [keys.Keys.encode_loop2.body, e]) as ⟨o7, b7⟩
  have l7 : o7.val.length = 5377 := by rw [len b7, hc, List.length_append, length_blocks (L := 2) (by simp), bytes_length, l6]
  step with show keys.Keys.encode_loop3 ⟨0#usize, params.PARTIES⟩ k.me k.pieces o7 ⦃ r => bytes r.val = bytes o7.val ++
      (List.range params.PARTIES.val).flatMap fun j => if j = k.me.val then [] else values (k.pieces.val[j]!).val ⦄ from
    append_loop _ _ _ _ 8448 (fun j hj => by
      split_ifs with c
      exacts [by simp, by rw [values_length, (h.pieces j (by omega) c).1]]) (fun i it it' o hi e l => by
      simp only [keys.Keys.encode_loop3.body, e, bind_tc_ok]
      refine spec_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, by rw [if_pos (by scalar_tac)]; simp⟩
      have ne : i.val ≠ k.me.val := by scalar_tac
      step with at_array as ⟨v, ev⟩
      step with put_values_spec v.deref o (by rw [deref_val, ev, (h.pieces _ (by omega) ne).1]; omega) as ⟨r, er⟩
      exact ⟨_, rfl, by rw [er, if_neg ne, deref_val, ev]⟩)
    (fun it it' o e => by simp [keys.Keys.encode_loop3.body, e]) as ⟨o8, b8⟩
  have s3 : slot k.me.val 4 = 3 := by unfold slot; split <;> omega
  have l8 : o8.val.length = 30721 := by
    rw [len b8, h4, List.length_append, length_others (L := 8448) fun j hj ne => by
      rw [values_length, (h.pieces j hj ne).1], bytes_length, l7, s3]
  step with put_key_tags_spec k h o8 (by omega) as ⟨o9, b9⟩
  have l9 : o9.val.length ≤ 2 ^ 20 := by
    have := sets_le k 3
    rw [len b9, List.length_append, List.length_append, stored_prefix h le_rfl, s3, tail_length, bytes_length, l8]
    split_ifs <;> omega
  step as ⟨a, ea⟩
  step as ⟨s3', es3⟩
  step with extend_spec o9 s3' (by rw [es3]; simp; omega) as ⟨o10, e10⟩
  have ea' : bytes a.val = le 4 k.rules.val := by rw [← u32_to_le, ea]; simp [core.num.U32.to_le_bytes]
  have b10 : bytes o10.val = enc k := by
    rw [e10, bytes_append, b9, b8, b7, e6, bytes_append, e5, bytes_append, b4, es1, es3, h4, hc, enc, deref_val,
      Std.Array.val_to_slice, Std.Array.val_to_slice, ea']
  have l10 : o10.val.length ≤ 2 ^ 21 := by rw [e10, es3]; simp; omega
  obtain ⟨d, ed, -⟩ := spec_imp_exists (show keys.stored_digest k.rules o10.deref ⦃ _ => True ⦄ by
    unfold keys.stored_digest
    step as ⟨p, ep⟩
    exact hv _ _ _ (by simp [Brief, ep]) (by simp only [Brief, deref_val]; omega))
  simp only [ed, bind_tc_ok]
  step as ⟨s5, es5⟩
  step with extend_spec o10 s5 (by rw [es5]; simp; omega) as ⟨r, er⟩
  exact (spec_ok _).2 ⟨o10.deref, d, by rw [deref_val, b10], ed, er.trans (by rw [es5]; simp)⟩

/-! ## The way back -/

/-- The own seed is zero, the own piece is empty, no set stands where no giver is, the names fit the flags unless the keys
have the short form, the public key is the expansion of pk, and t0 fits it. -/
structure Tidy (k : keys.Keys) : Prop where
  zero : ∀ i < 32, ((k.seeds.val[k.me.val]!).val[i]!).val = 0
  own : (k.pieces.val[k.me.val]!).val = [] ∧ k.lacks.val[k.me.val]! = false
  sets : ∀ j < 4, ∀ g < 4, j = k.me.val ∨ g = k.me.val ∨ g = j → setOf k j g = []
  names : Short k ∨ ∀ j < 4, (bytes (k.names.val[j]!).val = List.replicate 64 0 ↔ j = k.me.val ∨ k.lacks.val[j]!)
  key : mldsa.verify.PublicKey.expand .MlDsa65 k.pk.deref = ok (some k.public)
  fits : Consistent k
/-- A pair key is zero exactly where none is held. -/
def Zeroed (k : keys.Keys) : Prop :=
  ∀ j < 4, ((∀ i < 32, ((k.pair.val[j]!).val[i]!).val = 0) ↔ j = k.me.val ∨ k.lacks.val[j]!)
theorem At.bytes_seg {l : List U8} {a n} {x : Bytes} (h : At (bytes l) a x) (hn : x.length = n) : bytes (Stored.seg l a n) = x := by
  rw [← (show At (bytes l) a (bytes (unbytes x)) by simpa using h).seg (by simpa using hn), bytes_unbytes]
theorem At.cast {B a b x} (h : At B a x) (e : b = a) : At B b x := e ▸ h
theorem reads_enc {k : keys.Keys} (h : Shaped k) (t : Tidy k) {l : List U8} {x : Bytes} (e : bytes l = enc k ++ x)
    (hx : x.length = 64) : (Short k → l.length = 258885) ∧ Formed k.me.val l ∧ Reads k l ∧ (Zeroed k → Fine k.me.val l) := by
  have me := h.me; have pk := h.pk_length
  have a0 : At (bytes l) 0 (enc k) := ⟨[], x, rfl, by simpa using e⟩
  have s3 : slot k.me.val 4 = 3 := by unfold slot; split <;> omega
  have keyed (a : Std.Array (Std.Array U8 32#usize) 4#usize) :
    ((List.range 4).flatMap fun j => bytes (a.val[j]!).val).length = 128 := length_blocks (L := 32) (by simp)
  have lv (j) (hj : j < 4) (ne : j ≠ k.me.val) : (values (k.pieces.val[j]!).val).length = 8448 := by
    rw [values_length, (h.pieces j hj ne).1]
  have len : l.length = 30721 + 76032 * sets k 3 + (tail k).length + 68 := by
    rw [← bytes_length, e, List.length_append, enc_length h, hx]
  have short : l.length = 258885 ↔ Short k := by
    rw [len, tail_length]
    exact ⟨fun c => by by_contra u; rw [if_neg u] at c; omega, fun c => by rw [if_pos c, c.sets]⟩
  have l2 : ((List.range 1536).flatMap fun i => le 2 (4096 - (k.t0.val[i]!).val).toNat).length = 3072 :=
    length_blocks (L := 2) (by simp)
  have l3 := length_others lv
  have l4 := stored_prefix h le_rfl
  have kd : k.kd.val.length = 64 := by simp
  have ck : k.cookie.val.length = 32 := by simp
  rw [s3] at l3 l4
  unfold enc at a0
  have aR := a0.right (b := l.length - 68) (by
    rw [len]; simp only [List.length_append, le_length, bytes_length, keyed, kd, ck, pk, l2, l3, l4]; omega)
  have aT := a0.left.right (b := 30721) (by simp only [List.length_append, le_length, bytes_length, keyed, *])
  have aP := a0.left.left.right (b := 5377) (by simp only [List.length_append, le_length, bytes_length, keyed, *])
  have aL := a0.left.left.left.right (b := 2305) (by simp only [List.length_append, le_length, bytes_length, keyed, *])
  have a1 := a0.left.left.left.left
  have aK := a1.right (b := 353) (by simp only [List.length_append, le_length, bytes_length, keyed, *])
  have aC := a1.left.right (b := 321) (by simp only [List.length_append, le_length, bytes_length, keyed, *])
  have aQ := a1.left.left.right (b := 193) (by simp only [List.length_append, le_length, bytes_length, keyed, *])
  have aS := a1.left.left.left.right (b := 65) (by simp only [List.length_append, le_length, bytes_length, *])
  have aD := a1.left.left.left.left.right (b := 1) (by simp)
  have aM := a1.left.left.left.left.left
  have keys (j) (hj : j < 4) : (k.seeds.val[j]!).val = seg l (65 + 32 * j) 32 ∧ (k.pair.val[j]!).val = seg l (193 + 32 * j) 32 :=
    ⟨(aS.block (L := 32) (by simp) hj).seg (by simp), (aQ.block (L := 32) (by simp) hj).seg (by simp)⟩
  have low (i) (hi : i < 1536) : u2 l (2305 + 2 * i) = (4096 - (k.t0.val[i]!).val).toNat :=
    (aL.block (L := 2) (by simp) hi).u2 (by have := h.t0.2 i hi; omega)
  have pcs (j) (hj : j < 4) (ne : j ≠ k.me.val) (i) (hi : i < 2816) :
      ((k.pieces.val[j]!).val[i]!).val = u3 l (5377 + 8448 * slot k.me.val j + 3 * i) :=
    (((aP.other lv hj ne).block (L := 3) (by simp) ((h.pieces j hj ne).1 ▸ hi)).u3
      (lt_trans ((h.pieces j hj ne).2 i hi) (by norm_num [q]))).symm
  have long (c : ¬ Short k) : l.length = 30721 + 76032 * sets k 3 + 328 ∧ At (bytes l) (l.length - 328)
      (((List.range 4).flatMap fun l => bytes (k.names.val[l]!).val) ++ (List.range 4).flatMap fun i => le 1 (mark k i)) := by
    have a := aT.right (b := 30721 + 76032 * sets k 3) (by rw [l4])
    rw [tail_length, if_neg c] at len
    rw [tail, if_neg c] at a
    exact ⟨len, a.cast (by omega)⟩
  have mk (i) (hi : i < 4) : markAt l i = mark k i := by
    by_cases c : Short k
    · rw [markAt, if_pos (short.2 c), c.1 i hi]
    · obtain ⟨u, a⟩ := long c
      have := (((a.right (b := l.length - 72) (by rw [names_length]; omega)).block (L := 1) (by simp) hi).cast
        (b := l.length - 72 + i) (by omega)).bytes_seg (n := 1) (by simp)
      have m := mark_lt k i
      rw [markAt, if_neg (mt short.1 c), numberAt, ← seg, this, number_le, Nat.mod_eq_of_lt (by omega)]
  have nm (j) (hj : j < 4) : bytes (k.names.val[j]!).val = nameAt l j := by
    by_cases c : Short k
    · rw [nameAt, if_pos (short.2 c), c.2 j hj]
    · rw [nameAt, if_neg (mt short.1 c), ← seg, ((long c).2.left.block (L := 64) (by simp) hj).bytes_seg (by simp)]
  have bit (j) (hj : j < 4) : (markAt l 0).testBit j = k.lacks.val[j]! := by rw [mk 0 (by omega), mark, if_pos rfl, flags_bit k hj]
  have ends (n) (hn : n ≤ 3) : setsEnd l n = 30721 + 76032 * sets k n := by
    rw [setsEnd, sets, Finset.sum_congr rfl fun i hi => by rw [mk (1 + i) (by have := Finset.mem_range.1 hi; omega)]]
  have place (j) (hj : j < 4) (g) (hg : g < 4) : (setAt l k.me.val j g = none → setOf k j g = []) ∧
      ∀ a, setAt l k.me.val j g = some a → setOf k j g ≠ [] ∧ At (bytes l) a (tagged (setOf k j g)) := by
    by_cases c : j = k.me.val ∨ g = k.me.val ∨ g = j
    · refine ⟨fun _ => t.sets j hj g hg c, fun a s => ?_⟩
      rw [setAt, if_pos (c.imp_right fun u => u.imp_right .inl)] at s
      cases s
    obtain ⟨n1, n2, n3⟩ : j ≠ k.me.val ∧ g ≠ k.me.val ∧ g ≠ j := by simpa only [not_or] using c
    obtain ⟨g1, g2, -, -, -, -, lo, hi, both⟩ := givers_are me hj n1
    have sl : slot k.me.val j ≤ 2 := by unfold slot; split <;> omega
    have S := aT.left.range hj
    rw [stored_prefix h hj.le, if_neg n1, ← ends _ (by omega), stored] at S
    have L := set_length h hj (g1.trans g2)
    rw [setAt, rank_eq, mk _ (by omega), mark_slot n1]
    unfold form at S ⊢
    rcases both g hg n2 n3 with rfl | rfl
    · generalize setOf k j (lower k.me.val j) = x at S ⊢
      generalize setOf k j (higher k.me.val j) = y at S ⊢
      have A := S.left
      unfold formOf
      by_cases cx : x = [] <;> by_cases cy : y = []
      · simp [cx, cy]
      · simp [cx, cy, lo]
      · simpa [cx, cy, n1, n2, n3, lo] using A
      · by_cases cz : x = y
        · subst cz
          simpa [cx, n1, n2, n3] using A
        · simpa [cx, cy, cz, n1, n2, n3, lo] using A
    · generalize setOf k j (lower k.me.val j) = x at S L ⊢
      generalize setOf k j (higher k.me.val j) = y at S ⊢
      unfold formOf at S ⊢
      by_cases cx : x = [] <;> by_cases cy : y = []
      · simp [cx, cy]
      · simp only [cx, cy, if_true, if_false] at S L
        have A := S.right (b := setsEnd l (slot k.me.val j)) (by rw [L]; rfl)
        simpa [cx, cy, n1, n2, n3, hi] using A
      · simp [cx, cy, hi]
      · by_cases cz : x = y
        · have A := S.left
          subst cz
          simpa [cx, n1, n2, n3] using A
        · simp only [cx, cy, cz, if_false] at S L
          have A := S.right (b := setsEnd l (slot k.me.val j) + 76032) (by rw [L])
          simpa [cx, cy, cz, n1, n2, n3, hi] using A
  have tgs (j) (hj : j < 4) (g) (hg : g < 4) (a) (s : setAt l k.me.val j g = some a) : (setOf k j g).length = 2816 ∧
      ∀ n < 2816, ∀ r < 9, (((setOf k j g)[n]!).val[r]!).val = u3 l (a + 27 * n + 3 * r) ∧ u3 l (a + 27 * n + 3 * r) < q := by
    obtain ⟨ne, A⟩ := (place j hj g hg).2 a s
    obtain ⟨c, v⟩ := (h.tags j hj g hg).resolve_left ne
    refine ⟨c, fun n hn r hr => ?_⟩
    have : (((setOf k j g)[n]!).val[r]!).val = u3 l (a + 27 * n + 3 * r) := by
      rw [(A.block (L := 27) (by simp) (c ▸ hn)).tag ⟨r, hr⟩]
      exact (ZMod.val_cast_of_lt (v n hn r hr)).symm
    exact ⟨this, this ▸ v n hn r hr⟩
  have rl : bytes (seg l (l.length - 68) 4) = le 4 k.rules.val := aR.bytes_seg (by simp)
  refine ⟨short.2, ⟨?_, ⟨mk 0 (by omega) ▸ mark_lt k 0, (bit _ me).trans t.own.2⟩, fun i hi => ?_, fun c j hj => ?_⟩,
    ⟨?_, ⟨aD.seg kd, aC.seg ck, aK.seg pk, ?_⟩, keys, ⟨h.t0.1, fun i hi => ?_⟩, t.own.1,
    fun j hj ne => ⟨(h.pieces j hj ne).1, pcs j hj ne⟩, fun j hj => ⟨(bit j hj).symm, nm j hj⟩,
    fun j hj g hg => (place j hj g hg).1, fun j hj g hg a s => ⟨(tgs j hj g hg a s).1, fun n hn r hr =>
      ((tgs j hj g hg a s).2 n hn r hr).1⟩⟩, fun p => ⟨fun i hi => ?_, ?_, fun j hj => ?_,
    fun j hj ne i hi => pcs j hj ne i hi ▸ (h.pieces j hj ne).2 i hi,
    fun j hj g hg a s n hn r hr => ((tgs j hj g hg a s).2 n hn r hr).2, fun i hi => ?_⟩⟩
  · by_cases c : Short k
    exacts [.inl (short.2 c), .inr (by rw [ends 3 le_rfl]; exact (long c).1)]
  · rw [mk _ (by omega), mark, if_neg (by omega)]; exact form_le ..
  · rw [← nm j hj, bit j hj]; exact t.names.resolve_left (mt short.2 c) j hj
  · have := aM.get 0 (by simp)
    simp only [le, List.getElem_map, List.getElem_range, Fin.val_ofNat, Nat.add_zero] at this
    omega
  · rw [rl, number_le]; exact (Nat.mod_eq_of_lt (by have := k.rules.hBounds; simpa using this)).symm
  · have := h.t0.2 i hi; rw [low i hi]; omega
  · have := h.t0.2 i hi; rw [low i hi]; omega
  · rw [← (keys _ me).1]; exact t.zero
  · rw [← (keys j hj).2, bit j hj]; exact p j hj
  · have := h.t0.2 i hi; have := t.fits i hi; rw [← aK.seg pk, low i hi]; omega
theorem Reads.unique {k k' : keys.Keys} {l : List U8} (h : Reads k l) (h' : Reads k' l) (p : k.public = k'.public) :
    k = k' := by
  have me : k.me = k'.me := UScalar.eq_of_val_eq (h.me.trans h'.me.symm)
  have vec {T : Type} {a b : alloc.vec.Vec T} (e : a.val = b.val) : a = b := alloc.vec.Vec.ext _ _ e
  have arr {T : Type} {n : Usize} {a b : Std.Array T n} (e : a.val = b.val) : a = b := (Std.Array.eq_iff _ _).2 e
  have e1 : k.seeds = k'.seeds := arr (ext_at (n := 4) (by simp) (by simp) fun j hj => arr ((h.keys j hj).1.trans (h'.keys j hj).1.symm))
  have e2 : k.pair = k'.pair := arr (ext_at (n := 4) (by simp) (by simp) fun j hj => arr ((h.keys j hj).2.trans (h'.keys j hj).2.symm))
  have e3 : k.pieces = k'.pieces := arr (ext_at (n := 4) (by simp) (by simp) fun j hj => vec <| by
    by_cases c : j = k.me.val
    · rw [c, h.own, me, h'.own]
    · have x := h.pieces j hj c; have y := h'.pieces j hj (me ▸ c)
      exact ext_at x.1 y.1 fun i hi => UScalar.eq_of_val_eq (by rw [x.2 i hi, y.2 i hi, me]))
  have e4 : k.key_tags = k'.key_tags := arr (ext_at (n := 4) (by simp) (by simp) fun j hj =>
    arr (ext_at (n := 4) (by simp) (by simp) fun g hg => vec <| by
      rcases s : setAt l k.me.val j g with _ | a
      · rw [h.none j hj g hg s, h'.none j hj g hg (me ▸ s)]
      · have x := h.tags j hj g hg a s; have y := h'.tags j hj g hg a (me ▸ s)
        exact ext_at x.1 y.1 fun i hi => arr (ext_at (n := 9) (by simp) (by simp) fun r hr =>
          UScalar.eq_of_val_eq (by rw [x.2 i hi r hr, y.2 i hi r hr]))))
  have e10 : k.lacks = k'.lacks := arr (ext_at (n := 4) (by simp) (by simp) fun j hj => (h.marks j hj).1.trans (h'.marks j hj).1.symm)
  have e11 : k.names = k'.names := arr (ext_at (n := 4) (by simp) (by simp) fun j hj =>
    arr (bytes_inj.1 ((h.marks j hj).2.trans (h'.marks j hj).2.symm)))
  have e5 : k.t0 = k'.t0 := vec (ext_at h.t0.1 h'.t0.1 fun i hi => IScalar.eq_of_val_eq (by rw [h.t0.2 i hi, h'.t0.2 i hi]))
  have e6 : k.kd = k'.kd := arr (h.fixed.1.trans h'.fixed.1.symm)
  have e7 : k.cookie = k'.cookie := arr (h.fixed.2.1.trans h'.fixed.2.1.symm)
  have e8 : k.pk = k'.pk := vec (h.fixed.2.2.1.trans h'.fixed.2.2.1.symm)
  have e9 : k.rules = k'.rules := UScalar.eq_of_val_eq (h.fixed.2.2.2.trans h'.fixed.2.2.2.symm)
  cases k; cases k'; simp_all
theorem Reads.zeroed {k : keys.Keys} {l : List U8} (h : Reads k l) (f : Fine k.me.val l) : Zeroed k := fun j hj => by
  rw [(h.keys j hj).2, (h.marks j hj).1]; exact f.pair j hj
/-- Keys of this shape come back from their encoding, unless a pair key is zero where it is held or the other way round. -/
theorem encode_decode [nunatak_stateless.Ext] (hv : ∀ v p x, Brief p → Brief x → oracle.view_at v p x ⦃ _ => True ⦄)
    (hn : oracle.RULES ⦃ _ => True ⦄) (k : keys.Keys) (early : NoLater k.rules) (h : Shaped k) (t : Tidy k) :
    keys.Keys.encode k ⦃ v => (Short k → v.val.val.length = 258885) ∧ (Zeroed k → keys.Keys.decode v.val.deref = ok (.Ok k)) ∧
      (¬ Zeroed k → keys.Keys.decode v.val.deref = ok (.Err .Key)) ⦄ := by
  refine spec_mono (encode_spec hv k h) ?_
  rintro ⟨v⟩ ⟨s, d, es, ed, ev⟩
  dsimp only at ev ⊢
  have ls : v.deref.val.length - 64 = s.val.length := by rw [deref_val, ev]; simp
  obtain ⟨L, G, R, F⟩ := reads_enc h t (l := v.deref.val) (x := bytes d.val) (by rw [deref_val, ev, bytes_append, es]) (by simp)
  have sl {a b : Slice U8} (e : a.val = b.val) : a = b := Slice.ext _ _ e
  obtain ⟨r, er, hr⟩ := spec_imp_exists (decode_spec hv hn v.deref)
  refine ⟨by rwa [deref_val] at L, ?_⟩
  rcases r with k' | a
  · obtain ⟨-, -, R', F', e, -⟩ := hr
    have pk : k'.pk.deref = k.pk.deref := sl (by rw [deref_val, deref_val, R'.fixed.2.2.1, R.fixed.2.2.1])
    obtain rfl := R'.unique R (by simpa [pk, t.key] using e.symm)
    exact ⟨fun _ => er, fun n => absurd (R.zeroed F') n⟩
  · refine ⟨fun p => absurd ⟨R.me ▸ G, R.me ▸ h.me, fun u eu => ?_, fun s' r es' er' => ?_,
      R.me ▸ F p⟩ hr.2, fun _ => hr.1 ▸ er⟩
    · obtain rfl : u = k.rules := UScalar.eq_of_val_eq (eu.trans R.fixed.2.2.2.symm)
      refine ⟨early, fun s' d' es' ed' => ?_⟩
      obtain rfl : s' = s := sl (by rw [es', ls, deref_val, ev, List.take_left' rfl])
      obtain rfl : d' = d := by simpa [ed] using ed'.symm
      rw [ls, deref_val, ev, List.drop_left' rfl]
    · obtain rfl : s' = k.pk.deref := sl (by rw [es', deref_val k.pk, R.fixed.2.2.1])
      obtain rfl : r = some k.public := by simpa [t.key] using er'.symm
      rfl
/-- Keys that decode are tidy. -/
theorem Reads.tidy {k : keys.Keys} {l : List U8} (h : Reads k l) (me : k.me.val < 4) (g : Formed k.me.val l) (f : Fine k.me.val l)
    (e : mldsa.verify.PublicKey.expand .MlDsa65 k.pk.deref = ok (some k.public)) : Tidy k := by
  refine ⟨(h.keys _ me).1 ▸ f.zero, ⟨h.own, (h.marks _ me).1.trans g.flags.2⟩,
    fun j hj u hu c => h.none j hj u hu (by rw [setAt, if_pos (by tauto)]), ?_, e, h.consistent f⟩
  by_cases c : l.length = 258885
  swap
  · exact .inr fun j hj => by rw [(h.marks j hj).1, (h.marks j hj).2]; exact g.named c j hj
  refine .inl ⟨fun i hi => ?_, fun j hj => by rw [(h.marks j hj).2, nameAt, if_pos c]⟩
  have mk (i : ℕ) : markAt l i = if i = 0 then 0 else 4 := by rw [markAt, if_pos c]
  unfold mark
  split_ifs with z
  · exact Finset.sum_eq_zero fun w hw => by rw [(h.marks w (Finset.mem_range.1 hw)).1, mk]; simp
  obtain ⟨w, hw, ne, ew⟩ : ∃ w < 4, w ≠ k.me.val ∧ other k.me.val (i - 1) = w :=
    ⟨_, by unfold other; split <;> omega, by unfold other; split <;> omega, rfl⟩
  obtain ⟨g1, g2, n1, n2, n3, n4, -⟩ := givers_are me hw ne
  have at' (u : ℕ) (a : u ≠ k.me.val) (b : u ≠ w) : setAt l k.me.val w u = some (setsEnd l (rank k.me.val w)) := by
    rw [setAt, mk]; simp [ne, a, b]
  have x := h.tags w hw _ (g1.trans g2) _ (at' _ n1 n2)
  have y := h.tags w hw _ g2 _ (at' _ n3 n4)
  have same : setOf k w (lower k.me.val w) = setOf k w (higher k.me.val w) := ext_at x.1 y.1 fun n hn =>
    (Std.Array.eq_iff _ _).2 (ext_at (n := 9) (by simp) (by simp) fun r hr =>
      UScalar.eq_of_val_eq ((x.2 n hn r hr).trans (y.2 n hn r hr).symm))
  have full : setOf k w (higher k.me.val w) ≠ [] := fun u => absurd ((congrArg List.length u).symm.trans y.1) (by decide)
  rw [ew, form, same, formOf, if_neg full, if_neg full, if_pos rfl]

end Refine.Stateless.Stored
