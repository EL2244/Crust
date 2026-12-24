import Refine.Stateless.Proof.LinkSession
import Refine.Stateless.Proof.LinkFact
import Refine.Stateless.Statement.Calls
import Refine.Mldsa.Proof.Keccak
/-! # Views, slots and links -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions
open Refine.Nunatak (bitsAt)
open nunatak_stateless

/-- A loop that appends the bytes f j at turn j. -/
theorem append_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (put : alloc.vec.Vec U8 → σ)
    (fin : alloc.vec.Vec U8 → β) (f : ℕ → Bytes) (n : Usize) (o : alloc.vec.Vec U8)
    (hm : o.val.length + ((List.range n.val).flatMap f).length ≤ Usize.max)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec U8), i.val < n.val → nextOf it = ok (some i, it') →
      x.val.length + (f i.val).length ≤ Usize.max →
      body (it, put x) ⦃ r => ∃ y : alloc.vec.Vec U8, r = cont (it', put y) ∧ bytes y.val = bytes x.val ++ f i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, put x) ⦃ r => r = done (fin x) ⦄) :
    loop body (⟨0#usize, n⟩, put o) ⦃ r => ∃ y, r = fin y ∧ bytes y.val = bytes o.val ++ (List.range n.val).flatMap f ⦄ := by
  refine index_loop body (fun k z => ∃ x, z = put x ∧ bytes x.val = bytes o.val ++ (List.range k).flatMap f) _ _ _ _
    (by simp) ⟨o, rfl, by simp⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨x, rfl, hx⟩
    have l := congrArg List.length hx
    have sub := (List.Sublist.flatMap (List.range_sublist.2 (Nat.succ_le_of_lt hi)) f).length_le
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append] at sub
    rw [List.length_append, bytes_length, bytes_length] at l
    refine spec_mono (hs i it it' x hi e (by omega)) ?_
    rintro _ ⟨y, rfl, hy⟩
    exact ⟨_, rfl, y, rfl, by rw [hy, hx, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]⟩
  · rintro it it' _ e ⟨x, rfl, hx⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨_, h, x, rfl, hx⟩
theorem range_flatMap {α : Type} [Inhabited α] (l : List α) (g : α → Bytes) :
    (List.range l.length).flatMap (fun j => g l[j]!) = l.flatMap g := by
  have : (List.range l.length).map (l[·]!) = l := List.ext_getElem (by simp) fun i h _ => by simp [show i < l.length by simpa using h]
  conv_rhs => rw [← this, List.flatMap_map]
@[step] theorem put_string_spec (out : alloc.vec.Vec U8) (d : Slice U8) (h : out.val.length + 4 + d.val.length ≤ Usize.max) :
    link.put_string out d ⦃ r => bytes r.val = bytes out.val ++ (le 4 d.val.length ++ bytes d.val) ⦄ := by
  unfold link.put_string
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step with extend_spec a d (by simp [ha]; omega) as ⟨r, hr⟩
  rw [hr, ha, bytes_append, bytes_append, u32_bytes, le_cast, List.append_assoc]; rfl
/-- The bytes of a session. -/
def Listing.code (s : Listing) : Bytes :=
  [if s.attempts then 1 else 0, .ofNat 256 s.plan, .ofNat 256 s.D, .ofNat 256 s.E₁, .ofNat 256 s.E₂] ++
    (le 4 s.msg.length ++ s.msg) ++ le 4 s.items.length ++ s.items.flatMap fun x => le 4 x.1 ++ le 4 x.2
theorem Listing.code_length (s : Listing) : s.code.length = 13 + s.msg.length + 8 * s.items.length := by
  simp [Listing.code, List.length_flatMap]; omega
theorem cast_byte (x : Usize) : Rust.byte (UScalar.cast .U8 x) = .ofNat 256 x.val := Fin.ext (by simp [UScalar.cast_val_eq])
theorem roles_loop (a : Std.Array Usize 3#usize) (o : alloc.vec.Vec U8) (h : o.val.length + 3 ≤ Usize.max) :
    link.Session.encode_loop0 ⟨0#usize, 3#usize⟩ a o ⦃ r => bytes r.val = bytes o.val ++
      [.ofNat 256 (a.val[0]!).val, .ofNat 256 (a.val[1]!).val, .ofNat 256 (a.val[2]!).val] ⦄ := by
  unfold link.Session.encode_loop0
  refine spec_mono (append_loop _ id id (fun j => [.ofNat 256 (a.val[j]!).val]) 3#usize o (by simpa [List.range_succ] using h)
    ?_ ?_) fun r ⟨y, e, h⟩ => by subst e; simpa [List.range_succ] using h
  · intro i it it' x hi e hm
    simp only [link.Session.encode_loop0.body, e, bind_tc_ok, lift, id]
    step as ⟨v, hv⟩
    step as ⟨y, hy⟩
    exact ⟨y, rfl, by rw [hy, bytes_append, getElem!_pos a.val i.val (by simpa using hi), ← hv, ← cast_byte]; rfl⟩
  · intro it it' x e
    simp [link.Session.encode_loop0.body, e]
theorem items_loop (v : alloc.vec.Vec (U32 × U32)) (o : alloc.vec.Vec U8) (h : o.val.length + 8 * v.val.length ≤ Usize.max) :
    link.Session.encode_loop1 ⟨0#usize, v.len⟩ v o ⦃ r => bytes r.val = bytes o.val ++
      v.val.flatMap fun x => le 4 x.1.val ++ le 4 x.2.val ⦄ := by
  unfold link.Session.encode_loop1
  have rf := range_flatMap v.val fun x => le 4 x.1.val ++ le 4 x.2.val
  refine spec_mono (append_loop _ id id (fun j => le 4 (v.val[j]!).1.val ++ le 4 (v.val[j]!).2.val) v.len o
    (by simp [List.length_flatMap]; omega) ?_ ?_) fun r ⟨y, e, h⟩ => by subst e; rw [← rf]; exact h
  · intro i it it' x hi e hm
    have hi : i.val < v.val.length := by simpa using hi
    simp only [List.length_append, le_length] at hm
    simp only [link.Session.encode_loop1.body, e, bind_tc_ok, lift, id, alloc.vec.Vec.index_slice_index]
    step with item_read v i hi as ⟨a, b, hab⟩
    step as ⟨y, hy⟩
    step with item_read v i hi as ⟨a', b', hab'⟩
    have ly : y.val.length = x.val.length + 4 := by simp [hy]
    step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [getElem!_pos v.val i.val hi, hz, hy, bytes_append, bytes_append, u32_bytes, u32_bytes, List.append_assoc]
    rw [show a = v.val[i.val].1 by rw [← hab], show b' = v.val[i.val].2 by rw [← hab']]
  · intro it it' x e
    simp [link.Session.encode_loop1.body, e]
theorem session_encode_spec (s : link.Session) (h : (listing s).code.length ≤ Usize.max) :
    link.Session.encode s ⦃ r => bytes r.val = (listing s).code ⦄ := by
  rw [Listing.code_length] at h
  simp only [listing, bytes_length, List.length_map] at h
  have tail (k : U8) : (do
      let out ← (alloc.vec.Vec.new U8).push k
      let out1 ← out.push s.plan
      let out2 ← link.Session.encode_loop0 ⟨0#usize, 3#usize⟩ s.roles out1
      let out3 ← link.put_string out2 s.message.deref
      let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3
        (core.num.U32.to_le_bytes (UScalar.cast .U32 s.items.len)).to_slice
      link.Session.encode_loop1 ⟨0#usize, s.items.len⟩ s.items out4) ⦃ r => bytes r.val = Rust.byte k :: (listing s).code.tail ⦄ := by
    step as ⟨a, ha⟩
    have la : a.val.length = 1 := by simp [ha]
    step as ⟨b, hb⟩
    have lb : b.val.length = 2 := by simp [hb, la]
    step with roles_loop s.roles b (by omega) as ⟨c, hc⟩
    have lc : c.val.length = 5 := by simpa [lb] using congrArg List.length hc
    step with put_string_spec c s.message.deref (by simp; omega) as ⟨d, hd⟩
    have ld : d.val.length = 9 + s.message.val.length := by have := congrArg List.length hd; simp [lc] at this; omega
    step as ⟨e, he⟩
    refine spec_mono (items_loop s.items e (by simp [he, ld]; omega)) fun r hr => ?_
    rw [hr, he, bytes_append, u32_bytes, le_cast, hd, hc, hb, ha]
    simp [Listing.code, listing, List.flatMap_map, Rust.byte, Fin.ext_iff]
  unfold link.Session.encode
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  rw [← attempts_iff] at hb
  split
  · refine spec_mono (tail 0#u8) fun r hr => ?_
    rw [hr]; simp [Listing.code, hb.1 ‹_›]; rfl
  · refine spec_mono (tail 1#u8) fun r hr => ?_
    have : (listing s).attempts = true := by rename_i n; by_contra c; exact n (hb.2 (by simpa using c))
    rw [hr]; simp [Listing.code, this]; rfl

theorem brief {x : Slice U8} (h : x.val.length < 2 ^ 60) : Brief x := h
theorem big (w : Words64) : 2 ^ 60 ≤ Usize.max := by
  have := Usize.max_def; have := Usize.numBits_def; unfold Words64 at w; simp_all
section Views
variable [nunatak_stateless.Ext] {Q : Bytes → Bytes → Std.Array U8 64#usize → Prop}
  (hv : ∀ p x, Brief p → Brief x → oracle.view p x ⦃ r => Q (bytes p.val) (bytes x.val) r ⦄)
include hv
theorem keyed_view (kd : Std.Array U8 64#usize) (x p : Slice U8) (hp : Brief p) (h : x.val.length < 2 ^ 59)
    (h' : x.val.length + 72 ≤ Usize.max) : (do
      let input ← code.fixed (alloc.vec.Vec.new U8) kd.to_slice
      let input1 ← code.string input x
      oracle.view p input1.deref) ⦃ r => Q (bytes p.val) (bytes kd.val ++ str8 (bytes x.val)) r ⦄ := by
  step with code_fixed_spec (alloc.vec.Vec.new U8) kd.to_slice (by simp; omega) as ⟨a, ha⟩
  have la : a.val.length = 64 := by simpa using congrArg List.length ha
  step with code_string_spec a x (by omega) as ⟨b, hb⟩
  have lb := congrArg List.length hb
  simp only [bytes_length, List.length_append, le_length] at lb
  refine spec_mono (hv p b.deref hp (brief (by simp; omega))) fun r hr => ?_
  rw [deref_val, hb, ha] at hr
  simpa [str8] using hr
theorem slot_hash_of (kd : Std.Array U8 64#usize) (x : Slice U8) (h : x.val.length < 2 ^ 59) (h' : x.val.length + 72 ≤ Usize.max) :
    link.slot_hash kd x ⦃ r => Q (ascii "slot") (bytes kd.val ++ str8 (bytes x.val)) r ⦄ := by
  unfold link.slot_hash
  simp only [lift, bind_tc_ok]
  exact keyed_view hv kd x _ (brief (by simp)) h h'
theorem answers_of (kd : Std.Array U8 64#usize) (x : Slice U8) (h : x.val.length < 2 ^ 59) (h' : x.val.length + 72 ≤ Usize.max) :
    link.answers kd x ⦃ r => Q (ascii "answers") (bytes kd.val ++ str8 (bytes x.val)) r ⦄ := by
  unfold link.answers
  simp only [lift, bind_tc_ok]
  exact keyed_view hv kd x _ (brief (by simp)) h h'
theorem first_view_of (s : link.Session) (kd mu : Std.Array U8 64#usize) (h : s.items.val.length < 2 ^ 26) :
    link.Session.first_view s kd mu ⦃ r =>
      Q (ascii "V0") (bytes kd.val ++ bytes mu.val ++ str8 { listing s with msg := [] }.code) r ⦄ := by
  have := usize_big
  unfold link.Session.first_view
  step as ⟨f, hf⟩
  subst hf
  simp only [lift, bind_tc_ok]
  step with code_fixed_spec (alloc.vec.Vec.new U8) kd.to_slice (by simp; omega) as ⟨a, ha⟩
  have la : a.val.length = 64 := by simpa using congrArg List.length ha
  step with code_fixed_spec a mu.to_slice (by simp; omega) as ⟨b, hb⟩
  have lb : b.val.length = 128 := by simpa [la] using congrArg List.length hb
  have lc := Listing.code_length (listing { f with message := alloc.vec.Vec.new U8 })
  simp only [listing, alloc.vec.Vec.new, bytes_length, List.length_map] at lc
  have l0 : (alloc.vec.Vec.new U8).val.length = 0 := rfl
  step with session_encode_spec { f with message := alloc.vec.Vec.new U8 } (by rw [Listing.code_length]; simp [listing]; omega)
    as ⟨v, hc⟩
  have lv : v.val.length = 13 + 8 * f.items.val.length := by
    have := congrArg List.length hc
    rw [Listing.code_length] at this; simpa [listing] using this
  step with code_string_spec b v.deref (by simp; omega) as ⟨d, hd⟩
  have ld := congrArg List.length hd
  simp only [bytes_length, List.length_append, le_length, deref_val] at ld
  refine spec_mono (hv _ d.deref (brief (by simp)) (brief (by simp; omega))) fun r hr => ?_
  rw [deref_val, hd, hb, ha, deref_val, ← bytes_length v.val, hc] at hr
  have e : Q (ascii "V0") _ r := hr
  simpa [str8, listing] using e
theorem next_view_of (v : Std.Array U8 64#usize) (slots : Std.Array (Option (Std.Array U8 64#usize)) 6#usize) :
    link.next_view v slots ⦃ r => Q (ascii "V")
      (bytes v.val ++ (slots.val.map (·.map (bytes ·.val))).flatMap fun s => s.elim [0] (1 :: ·)) r ⦄ := by
  have := usize_big
  let g (o : Option (Std.Array U8 64#usize)) : Bytes := (o.map (bytes ·.val)).elim [0] (1 :: ·)
  have gl (o) : (g o).length ≤ 65 := by cases o <;> simp [g]
  have rf := range_flatMap slots.val g
  rw [show slots.val.length = 6 by simp] at rf
  have tl : (slots.val.flatMap g).length ≤ 390 := by
    rw [← rf]
    have := fun j : ℕ => gl slots.val[j]!
    have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3; have h4 := this 4; have h5 := this 5
    simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_singleton, List.nil_append,
      List.length_append]
    omega
  unfold link.next_view
  simp only [lift, bind_tc_ok]
  step with code_fixed_spec (alloc.vec.Vec.new U8) v.to_slice (by simp; omega) as ⟨a, ha⟩
  have la : a.val.length = 64 := by simpa using congrArg List.length ha
  have key : link.next_view_loop ⟨0#usize, 6#usize⟩ slots a ⦃ r => bytes r.val = bytes a.val ++ slots.val.flatMap g ⦄ := by
    unfold link.next_view_loop
    refine spec_mono (append_loop _ id id (fun j => g slots.val[j]!) 6#usize a (by rw [show (6#usize).val = 6 from rfl, rf]; omega)
      ?_ ?_) fun r ⟨y, e, h⟩ => by subst e; rw [← rf]; exact h
    · intro i it it' x hi e hm
      simp only [link.next_view_loop.body, e, bind_tc_ok, id]
      step as ⟨o, ho⟩
      rw [getElem!_pos slots.val i.val (by simpa using hi), ← ho] at hm ⊢
      cases o <;> simp only [link.put_slot, lift, bind_tc_ok, g, Option.map, Option.elim, List.length_cons, bytes_length] at hm ⊢
      · step as ⟨y, hy⟩
        exact ⟨y, rfl, hy⟩
      · step as ⟨y, hy⟩
        have ly : y.val.length = x.val.length + 1 := by simpa using congrArg List.length hy
        step as ⟨z, hz⟩
        exact ⟨z, rfl, by rw [hz, hy, List.append_assoc, to_slice_val, to_slice_val]; rfl⟩
    · intro it it' x e
      simp [link.next_view_loop.body, e]
  step with key as ⟨b, hb⟩
  have lb := congrArg List.length hb
  simp only [bytes_length, List.length_append] at lb
  simp only [g] at tl
  refine spec_mono (hv _ b.deref (brief (by simp)) (brief (by rw [deref_val]; omega))) fun r hr => ?_
  rw [deref_val, hb, ha] at hr
  have e : Q (ascii "V") _ r := hr
  simpa [List.flatMap_map] using e
end Views

theorem xor_loop (x : Slice U8) (n : Usize) (o : alloc.vec.Vec U8) (f : ℕ → Fin 256) (hn : n.val ≤ x.val.length)
    (ho : bytes o.val = Mldsa.read f 0 n.val) : link.encrypt_loop ⟨0#usize, n⟩ x o ⦃ r => bytes r.val = xor ((bytes x.val).take n.val) f ⦄ := by
  have lo : o.val.length = n.val := by simpa [Mldsa.read] using congrArg List.length ho
  unfold link.encrypt_loop
  refine spec_mono (Nunatak.vec_fill _ id id (fun j v => v.val = (o.val[j]!).val ^^^ (x.val[j]!).val) 0#usize n o (by simp)
    (by omega) ?_ ?_) ?_
  · intro i it it' y _ hi e ly ey
    simp only [link.encrypt_loop.body, e, bind_tc_ok, id, lift, alloc.vec.Vec.index_mut_slice_index]
    step with Nunatak.slice_read x i (by omega) as ⟨a, ha⟩
    step with Nunatak.vec_write y i (by omega) as ⟨b, back, hb, hback⟩
    exact ⟨_, _, by rw [UScalar.val_xor, hb, ey, ha], hback _, rfl⟩
  · intro it it' y e
    simp [link.encrypt_loop.body, e]
  · rintro r ⟨y, er, ly, hy, -⟩
    obtain rfl : y = r := er.symm
    refine List.ext_getElem (by simp [xor, ly, lo, hn]) fun j h1 h2 => Fin.ext ?_
    have hj : j < n.val := by simpa [ly, lo] using h1
    have := hy j (by simp) hj
    have e : (o.val[j]!).val = (f j).val := by
      have := congrArg (·[j]?) ho
      simp only [bytes, Mldsa.read, List.getElem?_map, List.getElem?_eq_getElem (lo ▸ hj : j < o.val.length)] at this
      rw [getElem!_pos o.val j (by omega)]
      simpa [hj, Fin.ext_iff] using this
    rw [getElem!_pos y.val j (by omega), e, getElem!_pos x.val j (by omega)] at this
    simp only [id, bytes, List.getElem_map, byte_val, this, xor, List.getElem_zipIdx, List.getElem_take, Fin.val_ofNat,
      Nat.zero_add, Nat.xor_comm]
    exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (f j).isLt x.val[j].hBounds)).symm
theorem link_label_spec (v : Std.Array U8 64#usize) (i l : Usize) :
    link.link_label v i l ⦃ r => bytes r.val = bytes v.val ++ le 4 i.val ++ le 4 l.val ∧ r.val.length = 72 ⦄ := by
  have := usize_big
  unfold link.link_label
  simp only [lift, bind_tc_ok]
  step with code_fixed_spec (alloc.vec.Vec.new U8) v.to_slice (by simp; omega) as ⟨a, ha⟩
  have la : a.val.length = 64 := by simpa using congrArg List.length ha
  step as ⟨b, hb⟩
  have lb : b.val.length = 68 := by simpa [la] using congrArg List.length hb
  step as ⟨c, hc⟩
  exact ⟨by rw [hc, hb, ha, le_cast, le_cast]; simp, by simpa [lb] using congrArg List.length hc⟩
section Links
variable [nunatak_stateless.Ext] {O : Oracles} (R : Runs O) {P : Bytes → Bytes → Bytes → (ℕ → Fin 256) → Prop}
  (hp : ∀ k p x, Brief p → Brief x → oracle.prf k p x ⦃ s =>
    ∃ f, P (bytes k.val) (bytes p.val) (bytes x.val) f ∧ Mldsa.Gives s f 0 ⦄)
include R
theorem link_mac_spec (k : Std.Array U8 32#usize) (label x : Slice U8) (hl : label.val.length = 72) (h : x.val.length < 2 ^ 59)
    (h' : x.val.length + 80 ≤ Usize.max) : link.link_mac k label x ⦃ r =>
      bytes r.val = .ofFn (O.mac (bytes k.val) (ascii "link") (bytes label.val ++ str8 (bytes x.val))) ⦄ := by
  unfold link.link_mac
  simp only [lift, bind_tc_ok]
  step with code_fixed_spec (alloc.vec.Vec.new U8) label (by simp [hl]; omega) as ⟨a, ha⟩
  have la : a.val.length = 72 := by simpa [hl] using congrArg List.length ha
  step with code_string_spec a x (by omega) as ⟨b, hb⟩
  have lb := congrArg List.length hb
  simp only [bytes_length, List.length_append, le_length] at lb
  refine spec_mono (R.mac k _ b.deref (brief (by simp)) (brief (by rw [deref_val]; omega))) fun r hr => ?_
  rw [hr, deref_val, hb, ha, str8, bytes_length, List.append_assoc]; rfl
include hp
theorem encrypt_of (k : Std.Array U8 32#usize) (v : Std.Array U8 64#usize) (i l : Usize) (m : Slice U8)
    (h : m.val.length < 2 ^ 59) (h' : m.val.length + 80 ≤ Usize.max) : link.encrypt k v i l m ⦃ r =>
      let label := bytes v.val ++ le 4 i.val ++ le 4 l.val
      ∃ f, P (bytes k.val) (ascii "pad") label f ∧ bytes r.val = xor (bytes m.val) f ++
        .ofFn (O.mac (bytes k.val) (ascii "link") (label ++ str8 (xor (bytes m.val) f))) ⦄ := by
  unfold link.encrypt
  step with link_label_spec v i l as ⟨a, ha, la⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (hp k _ a.deref (brief (by simp)) (brief (by simp [la]))) ?_
  rintro s ⟨f, hf, hs⟩
  step with Nunatak.zeros core.clone.CloneU8 (fun _ => rfl) 0#u8 m.len as ⟨o, ho⟩
  simp only [alloc.vec.Vec.deref_mut]
  step with Mldsa.squeeze_spec s _ hs as ⟨t, y, ly, hy, _⟩
  have lo : o.val.length = m.val.length := by simp [ho]
  step with xor_loop m m.len ⟨y⟩ f (by simp) (hy.trans (congrArg _ lo)) as ⟨c, hc⟩
  rw [List.take_of_length_le (by simp)] at hc
  have lc : c.val.length = m.val.length := by simpa [xor] using congrArg List.length hc
  step with link_mac_spec R k a.deref c.deref (by simp [la]) (by simp; omega) (by simp; omega) as ⟨τ, hτ⟩
  step as ⟨r, hr⟩
  step
  exact ⟨f, by rw [deref_val, ha] at hf; exact hf, by rw [hr, bytes_append, to_slice_val, hτ, deref_val, deref_val, hc, ha]⟩
theorem decrypt_of (k : Std.Array U8 32#usize) (v : Std.Array U8 64#usize) (i l : Usize) (x : Slice U8)
    (h : x.val.length < 2 ^ 59) (h' : x.val.length + 80 ≤ Usize.max) : link.decrypt k v i l x ⦃ r =>
      let label := bytes v.val ++ le 4 i.val ++ le 4 l.val
      let c := (bytes x.val).take (x.val.length - 32)
      if x.val.length < 32 then r = .Err .Malformed else
      if (bytes x.val).drop (x.val.length - 32) ≠ .ofFn (O.mac (bytes k.val) (ascii "link") (label ++ str8 c)) then
        r = .Err .Link
      else ∃ f y, P (bytes k.val) (ascii "pad") label f ∧ r = .Ok y ∧ bytes y.val = xor c f ⦄ := by
  have mb : link.MAC_BYTES.val = 32 := by simp [global_simps]
  unfold link.decrypt
  dsimp only
  split
  · rw [spec_ok, if_pos (by scalar_tac)]
  have lx : 32 ≤ x.val.length := by scalar_tac
  step as ⟨n, hn⟩
  have hn : n.val = x.val.length - 32 := by scalar_tac
  step with link_label_spec v i l as ⟨a, ha, la⟩
  step as ⟨c, hc⟩
  have hc : c.val = x.val.take n.val := by simpa [List.slice] using hc
  have lc : c.val.length = n.val := by rw [hc]; simp; omega
  step with link_mac_spec R k a.deref c (by simp [la]) (by omega) (by omega) as ⟨τ, hτ⟩
  rw [deref_val, ha, hc, bytes_take, hn] at hτ
  have key : link.decrypt_loop0 ⟨0#usize, link.MAC_BYTES⟩ x n τ 0#u8 ⦃ d =>
      d.val = 0 ↔ ∀ j < 32, τ.val[j]! = x.val[n.val + j]! ⦄ := by
    unfold link.decrypt_loop0
    refine index_loop _ (fun i d => d.val = 0 ↔ ∀ j < i, τ.val[j]! = x.val[n.val + j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' d hj e hd
      simp only [link.decrypt_loop0.body, e, bind_tc_ok, lift]
      step as ⟨p, hp⟩
      step as ⟨w, hw⟩
      step as ⟨u, hu⟩
      refine ⟨_, rfl, ?_⟩
      rw [UScalar.val_or, Nat.or_eq_zero_iff, hd, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right,
        ← UScalar.eq_equiv, hp, hu, getElem!_pos τ.val j.val (by simp; omega), getElem!_pos x.val _ (by omega)]
      simp only [hw]
    · intro it it' d e hd
      simp only [link.decrypt_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, by rw [mb] at hd; exact hd⟩
  step with key as ⟨d, hd⟩
  step as ⟨d', hd'⟩
  have same : d.val = 0 ↔ (bytes x.val).drop (x.val.length - 32) = bytes τ.val := by
    rw [hd, ← bytes_drop, bytes_inj, ← hn]
    refine ⟨fun g => List.ext_getElem (by simp; omega) fun j h1 h2 => ?_, fun g j hj => ?_⟩
    · have hj : j < 32 := by simpa using h2
      have := g j hj
      rw [getElem!_pos τ.val j h2, getElem!_pos x.val _ (by omega)] at this
      rw [List.getElem_drop, this]
    · rw [← g, getElem!_pos _ j (by simp; omega), getElem!_pos x.val _ (by omega), List.getElem_drop]
  rw [hτ] at same
  split
  · rw [spec_ok, if_neg (show ¬ x.val.length < 32 by omega), if_pos fun e => by have := same.2 e; subst hd'; scalar_tac]
  have holds := same.1 (by rename_i c; subst hd'; simpa [UScalar.eq_equiv] using c)
  simp only [lift, bind_tc_ok]
  refine spec_bind (hp k _ a.deref (brief (by simp)) (brief (by simp [la]))) ?_
  rintro s ⟨f, hf, hs⟩
  step with Nunatak.zeros core.clone.CloneU8 (fun _ => rfl) 0#u8 n as ⟨o, ho⟩
  simp only [alloc.vec.Vec.deref_mut]
  step with Mldsa.squeeze_spec s _ hs as ⟨t, y, ly, hy, _⟩
  have lo : o.val.length = n.val := by simp [ho]
  have same : link.decrypt_loop1 = link.encrypt_loop := rfl
  rw [same]
  step with xor_loop x n ⟨y⟩ f (by omega) (hy.trans (congrArg _ lo)) as ⟨r, hr⟩
  rw [if_neg (show ¬ x.val.length < 32 by omega), if_neg (not_not.2 holds)]
  exact ⟨f, r, by rw [deref_val, ha] at hf; exact hf, rfl, hn ▸ hr⟩
end Links

variable [nunatak_stateless.Ext] {O : Oracles} {T : Streams}
theorem Runs.stream (R : Runs O) (k p x) (hp : Brief p) (hx : Brief x) :
    oracle.prf k p x ⦃ s => ∃ f, True ∧ Mldsa.Gives s f 0 ⦄ := spec_mono (R.prf k p x hp hx) fun _ ⟨f, h⟩ => ⟨f, trivial, h⟩
theorem Draws.stream (D : Draws T) (k p x) (hp : Brief p) (hx : Brief x) : oracle.prf k p x ⦃ s =>
    ∃ f, f = T.prf (bytes k.val) (bytes p.val) (bytes x.val) ∧ Mldsa.Gives s f 0 ⦄ :=
  spec_mono (D.prf k p x hp hx) fun _ h => ⟨_, rfl, h⟩
theorem encrypt_total (R : Runs O) (k : Std.Array U8 32#usize) (v : Std.Array U8 64#usize) (i l : Usize) (m : Slice U8)
    (h : m.val.length < 2 ^ 59) (h' : m.val.length + 80 ≤ Usize.max) :
    link.encrypt k v i l m ⦃ r => r.val.length = m.val.length + 32 ⦄ :=
  spec_mono (encrypt_of R (P := fun _ _ _ _ => True) R.stream k v i l m h h') fun _ ⟨_, _, e⟩ => by
    simpa [xor] using congrArg List.length e
theorem encrypt_spec (R : Runs O) (D : Draws T) (k : Std.Array U8 32#usize) (v : Std.Array U8 64#usize) (i l : Usize)
    (m : Slice U8) (h : m.val.length < 2 ^ 59) (h' : m.val.length + 80 ≤ Usize.max) : link.encrypt k v i l m ⦃ r =>
      bytes r.val = sealed T O.mac (bytes k.val) (bytes v.val) i.val l.val (bytes m.val) ⦄ :=
  spec_mono (encrypt_of R (P := fun k p x f => f = T.prf k p x) D.stream k v i l m h h') fun _ ⟨_, e, h⟩ => by
    subst e; exact h
theorem decrypt_spec (R : Runs O) (D : Draws T) (k : Std.Array U8 32#usize) (v : Std.Array U8 64#usize) (i l : Usize)
    (x : Slice U8) (h : x.val.length < 2 ^ 59) (h' : x.val.length + 80 ≤ Usize.max) : link.decrypt k v i l x ⦃ r =>
      Gives r (opened T O.mac (bytes k.val) (bytes v.val) i.val l.val (bytes x.val)) fun y z => bytes y.val = z ⦄ :=
  spec_mono (decrypt_of R (P := fun k p x f => f = T.prf k p x) D.stream k v i l x h h') fun r h => by
    simp only [opened, bytes_length] at h ⊢
    split_ifs at h ⊢
    · subst h; rfl
    · subst h; rfl
    · obtain ⟨_, y, rfl, rfl, e⟩ := h; exact e
omit [nunatak_stateless.Ext] in
theorem unnamed_iff (n : Std.Array U8 64#usize) : n = link.UNNAMED ↔ bytes n.val = List.replicate 64 0 := by
  rw [show (List.replicate 64 0 : Bytes) = bytes link.UNNAMED.val by unfold link.UNNAMED; rfl, bytes_inj, Std.Array.eq_iff]
theorem encrypt_named_of (k : Std.Array U8 32#usize) (n v : Std.Array U8 64#usize) (i l : Usize) (m : Slice U8) {Q : Bytes → Prop}
    (h : link.encrypt k v i l m ⦃ r => Q (bytes r.val) ∧ r.val.length + 64 ≤ Usize.max ⦄) :
    link.encrypt_named k n v i l m ⦃ r => ∃ c, Q c ∧
      bytes r.val = (if bytes n.val = List.replicate 64 0 then [] else bytes n.val) ++ c ⦄ := by
  unfold link.encrypt_named
  refine spec_bind h fun c ⟨hc, lc⟩ => ?_
  rw [array_eq, bind_tc_ok]
  by_cases z : n = link.UNNAMED
  · rw [if_pos (decide_eq_true z)]
    exact (spec_ok _).2 ⟨_, hc, by rw [if_pos ((unnamed_iff n).1 z)]; rfl⟩
  rw [if_neg (by simpa using z)]
  simp only [lift, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun o eo => ?_
  refine spec_mono (extend_spec o c.deref (by rw [eo, deref_val]; simp; omega)) fun r er => ⟨_, hc, ?_⟩
  rw [er, bytes_append, eo, deref_val, if_neg (mt (unnamed_iff n).2 z), to_slice_val]
theorem encrypt_named_total (R : Runs O) (k : Std.Array U8 32#usize) (n v : Std.Array U8 64#usize) (i l : Usize) (m : Slice U8)
    (h : m.val.length < 2 ^ 59) (h' : m.val.length + 96 ≤ Usize.max) :
    link.encrypt_named k n v i l m ⦃ r => r.val.length ≤ m.val.length + 96 ⦄ :=
  spec_mono (encrypt_named_of k n v i l m (Q := fun c => c.length = m.val.length + 32)
    (spec_mono (encrypt_total R k v i l m h (by omega)) fun r e => ⟨by rw [bytes_length, e], by omega⟩)) fun r ⟨c, lc, e⟩ => by
    have := congrArg List.length e
    rw [bytes_length, List.length_append] at this
    split at this <;> simp at this <;> omega
theorem encrypt_named_spec (R : Runs O) (D : Draws T) (k : Std.Array U8 32#usize) (n v : Std.Array U8 64#usize) (i l : Usize)
    (m : Slice U8) (h : m.val.length < 2 ^ 59) (h' : m.val.length + 96 ≤ Usize.max) : link.encrypt_named k n v i l m ⦃ r =>
      bytes r.val = sealedAs T O.mac (bytes k.val) (bytes n.val) (bytes v.val) i.val l.val (bytes m.val) ⦄ := by
  obtain ⟨c, e, hc⟩ := spec_imp_exists (encrypt_spec R D k v i l m h (by omega))
  have lc := encrypt_total R k v i l m h (by omega)
  rw [e, spec_ok] at lc
  refine spec_mono (encrypt_named_of k n v i l m (Q := (· = bytes c.val)) (by rw [e, spec_ok]; exact ⟨rfl, by omega⟩)) ?_
  rintro r ⟨_, rfl, er⟩
  rw [er, hc, sealedAs]
theorem decrypt_named_spec (R : Runs O) (D : Draws T) (k : Std.Array U8 32#usize) (n v : Std.Array U8 64#usize) (i l : Usize)
    (x : Slice U8) (h : x.val.length < 2 ^ 59) (h' : x.val.length + 80 ≤ Usize.max) : link.decrypt_named k n v i l x ⦃ r =>
      Gives r (openedAs T O.mac (bytes k.val) (bytes n.val) (bytes v.val) i.val l.val (bytes x.val))
        fun y z => bytes y.val = z ⦄ := by
  have nb : link.NAME_BYTES.val = 64 := by unfold link.NAME_BYTES; rfl
  have ln : (bytes n.val).length = 64 := by simp
  unfold link.decrypt_named openedAs
  rw [array_eq, bind_tc_ok]
  by_cases z : n = link.UNNAMED
  · rw [if_pos (decide_eq_true z), if_pos ((unnamed_iff n).1 z)]
    exact decrypt_spec R D k v i l x h h'
  rw [if_neg (by simpa using z), if_neg (mt (unnamed_iff n).2 z)]
  dsimp only
  split
  · have : x.val.length < 64 := by scalar_tac
    rw [if_pos fun e => by have := congrArg List.length e; simp at this; omega]
    exact (spec_ok _).2 rfl
  have lx : 64 ≤ x.val.length := by scalar_tac
  step as ⟨s, es⟩
  have es : s.val = x.val.take 64 := by rw [es, nb]; simp [List.slice]
  refine spec_bind (Pₘ := fun d => d.val = n.val) (by
    simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice.index]) fun d ed => ?_
  have ne : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s d =
      ok (!decide (s.val = d.val)) := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, Slice.Insts.CoreCmpPartialEqSlice, slice_eq]
  rw [ne, bind_tc_ok, es, ed, ← bytes_take]
  by_cases c : x.val.take 64 = n.val
  · rw [if_neg (by simp [c]), if_neg (not_not.2 (congrArg bytes c))]
    step as ⟨u, eu⟩
    have eu : u.val = x.val.drop 64 := by rw [eu, nb]
    rw [← bytes_drop, ← eu]
    exact decrypt_spec R D k v i l u (by rw [eu]; simp; omega) (by rw [eu]; simp; omega)
  · rw [if_pos (by simp [c]), if_pos (mt bytes_inj.1 c)]
    exact (spec_ok _).2 rfl
theorem first_view_spec (R : Runs O) (s : link.Session) (kd mu : Std.Array U8 64#usize) (h : s.items.val.length < 2 ^ 26) :
    link.Session.first_view s kd mu ⦃ _ => True ⦄ := first_view_of (Q := fun _ _ _ => True) R.view s kd mu h
theorem first_view_exact (D : Draws T) (s : link.Session) (kd mu : Std.Array U8 64#usize) (h : s.items.val.length < 2 ^ 26) :
    link.Session.first_view s kd mu ⦃ r => bytes r.val = firstView T (bytes kd.val) (bytes mu.val) (listing s) ⦄ :=
  spec_mono (first_view_of (Q := fun p x r => bytes r.val = .ofFn (T.view p x)) D.view s kd mu h) fun _ e => by
    rw [e]; simp [firstView, Listing.code]
theorem slot_hash_spec (D : Draws T) (kd : Std.Array U8 64#usize) (x : Slice U8) (h : x.val.length < 2 ^ 59)
    (h' : x.val.length + 72 ≤ Usize.max) : link.slot_hash kd x ⦃ r => bytes r.val = slotOf T (bytes kd.val) (bytes x.val) ⦄ :=
  slot_hash_of (Q := fun p x r => bytes r.val = .ofFn (T.view p x)) D.view kd x h h'
theorem answers_spec (D : Draws T) (kd : Std.Array U8 64#usize) (x : Slice U8) (h : x.val.length < 2 ^ 59)
    (h' : x.val.length + 72 ≤ Usize.max) : link.answers kd x ⦃ r =>
      bytes r.val = .ofFn (T.view (ascii "answers") (bytes kd.val ++ str8 (bytes x.val))) ⦄ :=
  answers_of (Q := fun p x r => bytes r.val = .ofFn (T.view p x)) D.view kd x h h'
theorem next_view_spec (D : Draws T) (v : Std.Array U8 64#usize) (slots : Std.Array (Option (Std.Array U8 64#usize)) 6#usize) :
    link.next_view v slots ⦃ r => bytes r.val = nextView T (bytes v.val) (slots.val.map (·.map (bytes ·.val))) ⦄ :=
  next_view_of (Q := fun p x r => bytes r.val = .ofFn (T.view p x)) D.view v slots

end Refine.Stateless
