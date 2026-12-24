-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Own.Labels
/-! # The keyed calls: the key of a proof, names, trees and the chain of rounds -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate Refine.Flat203
  aggregate_flat_verify_registered
open Refine.Aggregate.Oracle (le_add le_byte or_shift bytesOf_append bytesOf_length bytes_append wds_append ofFn_fn from8 from16
  from32 cast64 shift_spec)
open Aggregate.Flat3 (Frame Srt Val Dig Link cv dig)
open Aggregate.Iop.CompileOuter (leaf)
open Aggregate.Iop.Entries (Bytes)
open Aggregate.Reader (Nw cut)
open oracle.plain.keyed (Chain Start)

theorem cut_val {l : List Word} (h : l.length ≤ Nw) : (cut l).1 = l := List.take_of_length_le h

theorem counted_spec (words : Usize) (number : U16) (b : U8) (h : words.val < 2 ^ 32) :
    oracle.plain.keyed.counted words number b ⦃ r => le 8 r.val = le 4 words.val ++ le 2 number.val ++ [byte b, 0] ⦄ := by
  unfold oracle.plain.keyed.counted
  have h1 : number.val < 2 ^ 16 := by scalar_tac
  have h2 : b.val < 2 ^ 8 := by scalar_tac
  step
  simp only [lift, bind_tc_ok]
  step with shift_spec (core.convert.num.FromU64U16.from number) 32#i32 32 rfl (by norm_num) (by rw [from16]; omega) as ⟨i2, e2⟩
  step with shift_spec (core.convert.num.FromU64U8.from b) 48#i32 48 rfl (by norm_num) (by rw [from8]; omega) as ⟨i5, e5⟩
  rw [UScalar.val_or, UScalar.val_or, e2, e5, cast64, from16, from8, or_shift _ h, or_shift (k := 48) _ (by omega),
    show words.val + 2 ^ 32 * number.val + 2 ^ 48 * b.val = words.val + 256 ^ 4 * (number.val + 256 ^ 2 * (b.val + 256 ^ 1 * 0))
      by ring, show 8 = 4 + (2 + (1 + 1)) from rfl, le_add 4 _ words.val _ (by omega), le_add 2 _ number.val _ (by omega),
    le_add 1 _ b.val _ (by omega), le_byte, List.append_assoc]
  rfl

theorem zero_words_spec (m : Usize) : oracle.plain.keyed.zero_words m ⦃ r => r.val = zeros m.val ⦄ := by
  unfold oracle.plain.keyed.zero_words
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e : (9 + m.val) % 16 = i2.val := by omega
  rw [zeros, e]
  split <;> simp_all

theorem first_spec (d : Array U64 8#usize) : oracle.plain.keyed.first d ⦃ r => ∀ i < hw, r.val[i]! = d.val[i]! ⦄ := by
  have := hw_range
  unfold oracle.plain.keyed.first oracle.plain.keyed.first_loop
  rw [DIGEST_eq]
  refine spec_mono (Rust.fill_loop _ (fun i x => x = d.val[i]!) 0#usize HW _ (by simp) le_rfl ?_ ?_)
    fun r hr i hi => hr.1 i (by simp) hi
  · intro i it it' x _ hi e _ _
    have hi' : i.val < hw := hi
    simp only [oracle.plain.keyed.first_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨a, ha⟩
    rw [ha, hy, getElem!_pos]
  · intro it it' x e
    simp only [oracle.plain.keyed.first_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

variable [X : Ext]

theorem Hashes.eight {b : Bytes} {d : Array U64 8#usize} (h : Hashes b d) : fn d = eight X.sha512 b :=
  funext fun i => h i i.isLt

theorem output_spec (last : Slice U8) (j : U32) (h : last.val.length ≤ 2 ^ 30) :
    oracle.plain.keyed.output last j ⦃ d => Hashes (bytes last.val ++ le 4 j.val) d ⦄ := by
  have := Rust.usize_big
  unfold oracle.plain.keyed.output
  step with Rust.to_vec_spec as ⟨v, hv⟩
  simp only [lift, bind_tc_ok]
  step with Rust.extend_spec as ⟨v1, h1⟩
  refine hashed_spec _ ?_ (by simp; omega)
  rw [Rust.deref_val, h1, hv, bytes_append, Rust.to_slice_val]
  exact congrArg _ (Rust.u32_to_le j)

theorem statement_key_spec (b : U8) (ws : Slice U64) (hl : ws.val.length ≤ Nw) :
    oracle.plain.keyed.statement_key b ws ⦃ d => fn d = eight X.sha512 (keyBytes keyLabel (byte b) (wds ws.val)) ⦄ := by
  unfold oracle.plain.keyed.statement_key
  have hn : Nw < 2 ^ 20 := by norm_num
  step with counted_spec ws.len 0#u16 b (by simp; omega) as ⟨i, hi⟩
  refine spec_mono (call_spec _ keyLabel spells_key _ _ ws (by omega)) fun d hd => Hashes.eight ?_
  rw [fn_noKey, hi] at hd
  simpa [keyBytes, le] using hd
theorem list_name_spec (ws : Slice U64) (hl : ws.val.length ≤ 2 ^ 20) :
    oracle.plain.list_name ws ⦃ d => fn d = eight X.sha512 (listBytes "aggregate/flat-name" (wds ws.val)) ⦄ := by
  unfold oracle.plain.list_name
  simp only [lift, bind_tc_ok]
  refine spec_mono (call_spec _ _ spells_name _ _ ws hl) fun d hd => Hashes.eight ?_
  rw [fn_noKey, cast64] at hd
  simpa [listBytes] using hd
theorem flat_id_spec (ws : Slice U64) (hl : ws.val.length ≤ 2 ^ 20) :
    oracle.plain.keyed.flat_id ws ⦃ d => fn d = eight X.sha512 (listBytes "aggregate/flat-id" (wds ws.val)) ⦄ := by
  unfold oracle.plain.keyed.flat_id
  simp only [lift, bind_tc_ok]
  refine spec_mono (call_spec _ _ spells_id _ _ ws hl) fun d hd => Hashes.eight ?_
  rw [fn_noKey, cast64] at hd
  simpa [listBytes] using hd

/-! ## Trees -/

/-- The label of the calls under a start. -/
def labelOf (start : Start) : String := if start.list then listLabel else treeLabel
omit X in
theorem list_start_eq (nm : Array U64 8#usize) : oracle.plain.keyed.list_start nm = ok ⟨true, nm⟩ := rfl

theorem tree_call_spec (start : Start) (x : U32) (tree height : U8) (width : Usize) (hw' : width.val < 2 ^ 16)
    (head : U64) (e : head.val = x.val + 2 ^ 32 * height.val + 2 ^ 40 * tree.val + 2 ^ 48 * width.val)
    (body : Slice U64) (hb : body.val.length = width.val) : oracle.plain.keyed.tree_call start head body ⦃ d =>
      Hashes (treeBytes (labelOf start) (fn start.key) (byte tree) (byte height) x.val (wds body.val)) d ⦄ := by
  have h1 : height.val < 256 ^ 1 := by scalar_tac
  have h2 : tree.val < 256 ^ 1 := by scalar_tac
  have h3 : x.val < 256 ^ 4 := by scalar_tac
  have hh : le 8 head.val = le 4 x.val ++ ([byte height] ++ ([byte tree] ++ le 2 width.val)) := by
    rw [e, show x.val + 2 ^ 32 * height.val + 2 ^ 40 * tree.val + 2 ^ 48 * width.val =
      x.val + 256 ^ 4 * (height.val + 256 ^ 1 * (tree.val + 256 ^ 1 * width.val)) by ring,
      show 8 = 4 + (1 + (1 + 2)) from rfl, le_add _ _ _ _ h3, le_add _ _ _ _ h1, le_add _ _ _ _ h2, le_byte, le_byte]
  unfold oracle.plain.keyed.tree_call labelOf
  split
  · refine spec_mono (call_spec _ _ spells_list _ head body (by omega)) fun d hd => ?_
    rw [hh] at hd
    simpa only [treeBytes, wds_length, hb, List.append_assoc, List.cons_append, List.nil_append] using hd
  · refine spec_mono (call_spec _ _ spells_tree _ head body (by omega)) fun d hd => ?_
    rw [hh] at hd
    simpa only [treeBytes, wds_length, hb, List.append_assoc, List.cons_append, List.nil_append] using hd

/-- Digest j of a batch: the first words of the call on row j. -/
def Called (start : Start) (tree height : U8) (x : U32) (body : List Word) (a : Digest) : Prop := ∀ i < hw,
  wd a.val[i]! = wordAt (X.sha512 (slice (treeBytes (labelOf start) (fn start.key) (byte tree) (byte height) x.val body))) i

theorem tree_calls_spec (start : Start) (tree height : U8) (ix : Slice U32) (rows : Slice U64) (width : Usize)
    (hr : ix.val.length * width.val ≤ rows.val.length) (hw' : width.val < 2 ^ 16) :
    oracle.plain.keyed.tree_calls start tree height ix rows width ⦃ out => out.val.length = ix.val.length ∧
      ∀ j < ix.val.length, Called start tree height ix.val[j]! (((wds rows.val).drop (width.val * j)).take width.val)
        out.val[j]! ⦄ := by
  have h1 : height.val < 2 ^ 8 := by scalar_tac
  have h2 : tree.val < 2 ^ 8 := by scalar_tac
  have := hw_range
  unfold oracle.plain.keyed.tree_calls oracle.plain.keyed.tree_calls_loop
  step as ⟨i, hi⟩
  · cases System.Platform.numBits_eq <;> simp [*]
  have hi' : i.val = 2 ^ 16 := by
    rw [hi]; exact Nat.mod_eq_of_lt (by have := Rust.usize_big; scalar_tac)
  step
  refine Rust.range_loop _ ix.val.length (fun k (s : alloc.vec.Vec Digest) => s.val.length = k ∧ ∀ j < k,
    Called start tree height ix.val[j]! (((wds rows.val).drop (width.val * j)).take width.val) s.val[j]!)
    _ _ _ (by simp) (by simp) (by simp) ?_ ?_
  · intro j it it' s hj e ⟨hl, hI⟩
    have hm : (j.val + 1) * width.val ≤ rows.val.length := (Nat.mul_le_mul_right _ hj).trans hr
    rw [Nat.add_mul, Nat.one_mul] at hm
    simp only [oracle.plain.keyed.tree_calls_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step with shift_spec (core.convert.num.FromU64U8.from height) 32#i32 32 rfl (by norm_num) (by rw [from8]; omega)
      as ⟨i4, e4⟩
    step with shift_spec (core.convert.num.FromU64U8.from tree) 40#i32 40 rfl (by norm_num) (by rw [from8]; omega)
      as ⟨i7, e7⟩
    step with shift_spec (UScalar.cast .U64 width) 48#i32 48 rfl (by norm_num) (by rw [cast64]; omega) as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    step as ⟨i13, e13⟩
    step as ⟨body, hb, lb⟩
    have hx32 : x.val < 2 ^ 32 := by scalar_tac
    step with tree_call_spec start x tree height width hw' (core.convert.num.FromU64U32.from x ||| i4 ||| i7 ||| i10) (by
      rw [UScalar.val_or, UScalar.val_or, UScalar.val_or, e4, e7, e10, from32, from8, from8, cast64,
        or_shift _ hx32, or_shift (k := 40) _ (by omega), or_shift (k := 48) _ (by omega)]) body (by scalar_tac) as ⟨d, hd⟩
    step with first_spec d as ⟨a, ha⟩
    step as ⟨s', hs⟩
    refine ⟨_, rfl, by simp [hs, hl], fun k hk => ?_⟩
    by_cases c : k = j.val
    · subst c
      have e1 : s'.val[j.val]! = a := by rw [hs, getElem!_pos _ _ (by simp; omega)]; simp [← hl]
      have e2 : wds body.val = ((wds rows.val).drop (width.val * j.val)).take width.val := by
        rw [hb, List.slice, e11, e13, e12, Nat.add_sub_cancel_left, wds, wds, List.map_take, List.map_drop, Nat.mul_comm]
      intro q hq
      rw [e1, ha q hq, ← e2, getElem!_pos ix.val _ hj, ← hx]
      exact hd q (by omega)
    · have e1 : s'.val[k]! = s.val[k]! := by
        rw [hs, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), getElem!_pos]
      rw [e1]
      exact hI k (by omega)
  · intro it s e hI
    simp only [oracle.plain.keyed.tree_calls_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

/-! ## The chain -/

variable [F : Frame] {g : Cell Srt → Val} {κ : Fin 8 → Word} {c : Chain} {l : Link} {n : ℕ}

/-- What holds after the round ch, of whose value n words are used up. -/
def Ended (c : Chain) (l : Link) (n : ℕ) (ch : Compile.Chain Srt) : Prop :=
  ch.cls = l.cls ∧ c.round.val = (ch.num + 1).val ∧ fn c.cv = cv l.val ∧ c.last.val.length ≤ 2 ^ 30 ∧
    (∀ w : Fin 216, l.val w = wordAt (X.sha512 (slice (bytes c.last.val ++ le 4 (w.val / 8)))) (w.val % 8)) ∧
    8 * c.block.val + c.read.val = n ∧ c.read.val ≤ 8 ∧
    (c.read.val < 8 → Hashes (bytes c.last.val ++ le 4 c.block.val) c.out)
/-- The chain stands for the link. -/
def Chained (κ : Fin 8 → Word) (c : Chain) (l : Link) (n : ℕ) : Prop :=
  fn c.key = κ ∧ byte c.class = l.cls ∧ wds c.open.val = l.msg ∧ (c.fresh = true ↔ l.msg ≠ [] ∨ l.past = none) ∧
    match l.past with
    | none => c.round.val = 0 ∧ (fn c.cv : Fin 8 → Word) = 0
    | some ch => Ended c l n ch

theorem Chained.next (h : Chained κ c l n) :
    l.next.last = .round (byte c.class) l.next.num (fn c.cv) (cut l.msg) ∧ l.next.num.val = c.round.val ∧
      l.next.cls = l.cls := by
  obtain ⟨-, h2, -, -, h5⟩ := h
  obtain ⟨cls, past, val, msg⟩ := l
  cases past with
  | none => exact ⟨by rw [h2, h5.2]; rfl, h5.1.symm, rfl⟩
  | some ch =>
    obtain ⟨e1, e2, e3, -⟩ := h5
    exact ⟨by rw [h2, e3, ← e1]; rfl, e2.symm, e1⟩

theorem keyed_spec' (k : Array U64 8#usize) (b : U8) :
    Chain.keyed k b ⦃ c => Chained (fn k) c ⟨byte b, none, 0, []⟩ 0 ⦄ := by
  unfold Chain.keyed
  refine (spec_ok _).2 ⟨rfl, rfl, rfl, by simp, rfl, funext fun j => ?_⟩
  fin_cases j <;> rfl

theorem absorb_words_spec (h : Chained κ c l n) (ws : Slice U64) (hl : l.msg.length + ws.length ≤ Nw) :
    c.absorb_words ws ⦃ c' => Chained κ c' { l with msg := l.msg ++ wds ws.val } n ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hm := Rust.usize_big
  have hN : Nw < 2 ^ 20 := by norm_num
  have lo : c.open.val.length = l.msg.length := by rw [← h3, wds_length]
  unfold Chain.absorb_words
  step as ⟨b, hb⟩
  step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) c.open ws (by simp at hl; omega) as ⟨v, hv⟩
  refine ⟨h1, h2, by rw [hv, wds_append, h3], ?_, h5⟩
  have e : wds ws.val = [] ↔ b = true := by simp [wds, hb]
  simp only [Bool.or_eq_true, h4, decide_eq_true_eq, ne_eq, List.append_eq_nil_iff, e]
  tauto

theorem end_round_spec (hg : RoundsBy X.sha512 roundLabel κ g) (hc : Chained κ c l n) (hl : l.msg.length ≤ Nw) :
    c.end_round ⦃ c' => Chained κ c' (l.closed (g l.next.last)) 8 ∧ c'.fresh = false ⦄ := by
  obtain ⟨n1, n2, n3⟩ := hc.next
  obtain ⟨h1, h2, h3, -, -⟩ := hc
  have hN : Nw < 2 ^ 20 := by norm_num
  have lo : c.open.val.length = l.msg.length := by rw [← h3, wds_length]
  unfold Chain.end_round
  step with counted_spec c.open.len c.round c.class (by simp; omega) as ⟨i, hi⟩
  step with begun_spec oracle.plain.keyed.labels.ROUND roundLabel spells_round as ⟨v, hv, lv⟩
  simp only [lift, bind_tc_ok]
  step with put_spec v c.cv.to_slice (by simp; omega) as ⟨v1, e1⟩
  have l1 := congrArg List.length e1
  simp only [bytes_length, List.length_append, bytesOf_length, wds_length, Array.val_to_slice] at l1
  step with zero_words_spec as ⟨z, hz⟩
  have z3 : z.val ≤ 3 := by rw [hz, zeros]; split <;> omega
  have lc : c.cv.val.length = 8 := by simp
  step as ⟨s1, hs, ls⟩
  have ls' : s1.val.length = z.val := ls
  step with put_spec v1 s1 (by omega) as ⟨v2, e2⟩
  have l2 := congrArg List.length e2
  simp only [bytes_length, List.length_append, bytesOf_length, wds_length] at l2
  step with put_spec v2 c.open.deref (by rw [Rust.deref_val]; omega) as ⟨v3, e3⟩
  have l3 := congrArg List.length e3
  simp only [bytes_length, List.length_append, bytesOf_length, wds_length, Rust.deref_val] at l3
  have hf : bytes v3.val = roundBytes roundLabel κ (byte c.class) l.next.num (fn c.cv) (cut l.msg).1 := by
    have hs' : wds s1.val = List.replicate (zeros l.msg.length) 0 := by
      rw [hs, ← lo, ← show z.val = zeros c.open.val.length from hz]
      interval_cases z.val <;> rfl
    rw [roundBytes, cut_val hl, e3, e2, e1, hv, hi, h1, hs', Rust.deref_val, h3, n2, ofFn_fn (k := 8) c.cv rfl,
      bytesOf_append, bytesOf_append, ← lo]
    simp only [List.append_assoc, Array.val_to_slice, alloc.vec.Vec.len_val]
  have hv' : ∀ w : Fin 216, g l.next.last w = wordAt (X.sha512 (slice (bytes v3.val ++ le 4 (w.val / 8)))) (w.val % 8) :=
    fun w => by rw [n1, hf]; exact hg _ _ _ _ w
  step with output_spec v3.deref 0#u32 (by rw [Rust.deref_val]; omega) as ⟨d, hd⟩
  rw [Rust.deref_val] at hd
  refine ⟨h1, h2, rfl, by simp [Link.closed], n3, by
    show (core.num.U16.wrapping_add c.round 1#u16).val = (l.next.num.val + 1) % 2 ^ 16
    rw [n2]; simp [U16.size, U16.numBits, UScalar.size], funext fun j => ?_,
    by show v3.val.length ≤ _; omega, hv', rfl, le_rfl, fun x => absurd x (lt_irrefl 8)⟩
  have := j.isLt
  refine (hd j j.isLt).trans (.trans ?_ (hv' (Fin.castLE (by norm_num) j)).symm)
  rw [Fin.val_castLE, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]

theorem squeeze_open (hc : Chained κ c l n) (hf : c.fresh = false) (hr : n < 216) :
    c.squeeze ⦃ w c' => wd w = valAt l.val n ∧ Chained κ c' l (n + 1) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  obtain ⟨cls, past, val, msg⟩ := l
  cases past with
  | none => exact absurd (h4.2 (.inr rfl)) (by simp [hf])
  | some ch =>
  obtain ⟨e1, e2, e3, e6, e5, e7, e8, e9⟩ := h5
  dsimp only at e5 ⊢
  unfold Chain.squeeze
  simp only [hf, Bool.false_eq_true, if_false, bind_tc_ok]
  have fin : ∀ (a : Array U64 8#usize) (b : U32) (p : Usize), Hashes (bytes c.last.val ++ le 4 b.val) a → p.val < 8 →
      8 * b.val + p.val = n → (do
        let i2 ← p + 1#usize
        let i3 ← i2 - 1#usize
        let i4 ← Array.index_usize a i3
        ok (i4, { c with out := a, block := b, read := i2, fresh := false })) ⦃ w c' => wd w = valAt val n ∧
          Chained κ c' ⟨cls, some ch, val, msg⟩ (n + 1) ⦄ := by
    intro a b p ha hp e
    step as ⟨i2, f2⟩
    step as ⟨i3, f3⟩
    step as ⟨w, hw⟩
    have e3' : i3.val = p.val := by omega
    refine ⟨?_, h1, h2, h3, hf ▸ h4, e1, e2, e3, e6, e5, by show 8 * b.val + i2.val = n + 1; omega,
      by show i2.val ≤ 8; omega, fun _ => ha⟩
    rw [valAt, dif_pos hr, e5, show n / 8 = b.val by omega, show n % 8 = p.val by omega, ← ha p.val hp, hw,
      getElem!_pos a.val p.val (by simpa using hp)]
    simp only [e3']
  split
  · rename_i c8
    have c8 : c.read.val = 8 := by rw [c8]; rfl
    step as ⟨b, hb⟩
    step with output_spec c.last.deref b (by rw [Rust.deref_val]; exact e6) as ⟨a, ha⟩
    rw [Rust.deref_val] at ha
    exact fin a b 0#usize ha (by simp) (by simp; omega)
  · rename_i c8
    have c8 : c.read.val ≠ 8 := fun e => c8 (UScalar.eq_of_val_eq e)
    simp only [bind_tc_ok]
    exact fin _ _ _ (e9 (by omega)) (by omega) e7

theorem squeeze_fresh (hg : RoundsBy X.sha512 roundLabel κ g) (hc : Chained κ c l n) (hf : c.fresh = true)
    (hl : l.msg.length ≤ Nw) :
    c.squeeze ⦃ w c' => wd w = valAt (g l.next.last) 8 ∧ Chained κ c' (l.closed (g l.next.last)) 9 ⦄ := by
  obtain ⟨c1, e, h1, h2⟩ := spec_imp_exists (end_round_spec hg hc hl)
  have := squeeze_open h1 h2 (by norm_num)
  unfold Chain.squeeze at this ⊢
  simpa only [hf, h2, e, if_true, Bool.false_eq_true, if_false, bind_tc_ok, Link.closed] using this

end Refine.FlatRegistered.Code
