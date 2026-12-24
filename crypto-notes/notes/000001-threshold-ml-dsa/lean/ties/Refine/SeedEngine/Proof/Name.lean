import Refine.SeedEngine.Statement.Name
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.Keys.Blank
/-! # Salts, requests and the name of a batch -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine

/-! ## Sets and numbers -/
theorem Naming.members_card (n : ℕ) : (members n).card = ((List.range 32).filter n.testBit).length := by
  rw [members, Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe, Multiset.coe_card]
  simp
theorem Naming.members_le (n : ℕ) : (members n).card ≤ 32 := (Finset.card_filter_le _ _).trans (by simp)
@[step] theorem count_members_spec (x : U32) : core.num.U32.count_ones x ⦃ r => r.val = (members x.val).card ⦄ := by
  have := Naming.members_le x.val
  rw [core.num.U32.count_ones, spec_ok, ← Naming.members_card]
  exact u32_mk_val _ (by omega)
theorem targets_eq (r : name.Request) : targets r = members (r.preparers ||| r.outsiders).val := by
  ext j
  simp only [targets, Finset.mem_union, mem_members, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]
  tauto
theorem Naming.le_of_number (x : Common.Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1
    exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
theorem Naming.le_mod_pow (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  have := Naming.le_of_number (le n k)
  rwa [le_length, number_le] at this
theorem Naming.le_four_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : le 4 a = le 4 b) : a = b := by
  have := congrArg number h
  rw [number_le, number_le] at this
  omega
theorem Naming.le_four_of {a : Array U8 4#usize} {x : U32} (h : a.val = x.bv.toLEBytes.map (@UScalar.mk .U8)) : bytes a.val = le 4 x.val := by
  rw [h]; exact toLE_bytes 4 x.bv
theorem Naming.le_four_cast (x : Usize) : le 4 (UScalar.cast .U32 x).val = le 4 x.val := by
  rw [UScalar.cast_val_eq]; exact Naming.le_mod_pow 4 _

/-! ## Salts -/
open Classical in
@[step] theorem drawSalt_spec (k : keys.Keys) (kid fresh : Array U8 64#usize) :
    name.Salt.draw k kid fresh ⦃ s => s.kid = kid ∧
      (if ∃ x ∈ fresh.val, x.val ≠ 0 then s.setup = k.«name» else s.setup ≠ k.«name» ∧ ∀ r, ¬ Fits r k s) ∧
      bytes s.bytes.val = digest "seed-engine/salt" (bytes fresh.val ++ bytes kid.val ++ bytes k.«name».val ++ le 1 k.me.val) ∧ s.print = none ⦄ := by
  simp only [name.Salt.draw, lift, ct.open, bind_tc_ok, blank_eq, zeros_iff, decide_eq_true_eq]
  step with digest_spec "seed-engine/salt" _ ⟨by decide, by decide⟩ as ⟨d, hd⟩
  have : le 1 k.me.val = [byte (UScalar.cast .U8 k.me)] := by
    rw [← le_one, UScalar.cast_val_eq]; exact (Naming.le_mod_pow 1 _).symm
  have hd : bytes d.val = digest "seed-engine/salt" (bytes fresh.val ++ bytes kid.val ++ bytes k.«name».val ++ le 1 k.me.val) := by
    rw [hd, this]
    simp [joined, parts]
  by_cases c : ∃ x ∈ fresh.val, x.val ≠ 0
  · simp only [c, not_true, if_false, if_true, bind_tc_ok, spec_ok, hd, and_self]
  simp only [c, not_false_eq_true, if_true, if_false, bind_assoc]
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have l : k.«name».val.length = 64 := k.«name».property
  have ne : y ≠ k.«name» := fun e => by
    have := congrArg (·.val[0]!.val) e
    simp only [hy, Array.set_val_eq, show (0#usize : Usize).val = 0 from rfl] at this
    rw [getElem!_pos _ _ (by simp [l]), getElem!_pos _ _ (by simp [l]), List.getElem_set_self, UScalar.val_xor, ← hx] at this
    simpa using congrArg (x.val ^^^ ·) this
  exact ⟨ne, fun r f => ne (f.2.1.symm.trans f.2.2.1), hd⟩
/-- A salt on bytes that are not all zero names the set-up of its keys. -/
theorem drawSalt_fresh (k : keys.Keys) (kid fresh : Array U8 64#usize) (h : ∃ x ∈ fresh.val, x.val ≠ 0) :
    name.Salt.draw k kid fresh ⦃ s => s.kid = kid ∧ s.setup = k.«name» ∧
      bytes s.bytes.val = digest "seed-engine/salt" (bytes fresh.val ++ bytes kid.val ++ bytes k.«name».val ++ le 1 k.me.val) ∧ s.print = none ⦄ :=
  spec_mono (drawSalt_spec k kid fresh) fun _ a => ⟨a.1, (if_pos h).mp a.2.1, a.2.2⟩
@[step] theorem bytesSalt_spec (s : name.Salt) : name.Salt.impl.bytes s ⦃ r => r = s.bytes ⦄ := by
  simp [name.Salt.impl.bytes]
@[step] theorem key_name_spec (last : Array U8 64#usize) :
    name.key_name last ⦃ r => bytes r.val = digest "seed-engine/keyname" (bytes last.val) ⦄ := by
  unfold name.key_name
  step as ⟨s, hs⟩
  step as ⟨p, hp⟩
  refine spec_mono (digest_spec _ p ⟨by decide, by decide⟩) fun r h => ?_
  rw [h, hp, hs]
  simp [joined, parts]
@[step] theorem itemName_spec (g : Array U8 64#usize) (x : U16) :
    name.item g x ⦃ r => bytes r.val = digest "seed-engine/item" (bytes g.val ++ le 2 x.val) ⦄ := by
  simp only [name.item, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ ⟨by decide, by decide⟩) fun r h => ?_
  rw [h, ← u16_to_le]
  simp [joined, parts]
@[step] theorem runName_spec (request : Slice U8) :
    name.run request ⦃ r => bytes r.val = digest "seed-engine/run" (bytes request.val) ⦄ := by
  simp only [name.run, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ ⟨by decide, by decide⟩) fun r h => ?_
  rw [h]
  simp [joined, parts]

/-! ## encode and name -/
theorem Naming.salts_length (l : List (Array U8 64#usize)) : (l.map fun s => bytes s.val).flatten.length = 64 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : a.val.length = 64 := a.property
    simp only [List.map_cons, List.flatten_cons, List.length_append, ih, bytes_length, List.length_cons]
    omega
theorem requestBytes_length (r : name.Request) : (requestBytes r).length = 140 + r.body.val.length + 64 * r.salts.val.length := by
  have h1 : r.kid.val.length = 64 := r.kid.property
  have h2 : r.setup.val.length = 64 := r.setup.property
  simp only [requestBytes, List.length_append, Naming.salts_length, bytes_length, le_length]
  omega
theorem Naming.encode_loop_spec (v : alloc.vec.Vec (Array U8 64#usize)) (out : alloc.vec.Vec U8) (n : Usize) (hn : n.val = v.val.length)
    (h : out.val.length + 64 * v.val.length ≤ Usize.max) :
    name.Request.encode_loop ⟨0#usize, n⟩ v out ⦃ x => bytes x.val = bytes out.val ++ (v.val.map fun s => bytes s.val).flatten ⦄ := by
  unfold name.Request.encode_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => x.val.length = out.val.length + 64 * k ∧
    bytes x.val = bytes out.val ++ ((v.val.take k).map fun s => bytes s.val).flatten) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    simp only [name.Request.encode_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    have hl : s.val.length = 64 := by rw [hs]; simp
    step as ⟨y, hy⟩
    refine ⟨y, rfl, by rw [hy, List.length_append]; omega, ?_⟩
    rw [hy, bytes_append, h2, List.take_add_one, List.getElem?_eq_getElem (by omega), hs, ha]
    simp only [List.map_append, List.flatten_append, Option.toList_some, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, to_slice_val]
  · rintro it it' x e ⟨-, h2⟩
    simp only [name.Request.encode_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rw [h2, hn, List.take_length]⟩
theorem Naming.extend_known (v : alloc.vec.Vec U8) (s : Slice U8) {a b : Common.Bytes} (hv : bytes v.val = a) (hs : bytes s.val = b)
    (h : a.length + b.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => bytes r.val = a ++ b ⦄ := by
  subst hv hs
  exact spec_mono (extend_spec v s (by simpa using h)) fun r e => by rw [e, bytes_append]
@[step] theorem encodeRequest_spec (r : name.Request) (h : 140 + r.body.val.length + 64 * r.salts.val.length ≤ Usize.max) :
    name.Request.encode r ⦃ x => bytes x.val = requestBytes r ⦄ := by
  unfold name.Request.encode
  have hH : name.HEAD.val = 140 := by simp [name.HEAD]
  have h1 : r.kid.val.length = 64 := r.kid.property
  have h2 : r.setup.val.length = 64 := r.setup.property
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨s, hs⟩
  step with Naming.extend_known (.with_capacity U8 i4) s (a := []) (b := bytes r.kid.val) rfl (by simp [hs]) (by simp; omega) as ⟨o1, e1⟩
  step as ⟨s1, hs1⟩
  step with Naming.extend_known o1 s1 e1 (b := bytes r.setup.val) (by simp [hs1]) (by simp; omega) as ⟨o2, e2⟩
  step as ⟨a, ha⟩
  step as ⟨s2, hs2⟩
  step with Naming.extend_known o2 s2 e2 (b := le 4 r.preparers.val) (by simp [hs2, Naming.le_four_of ha]) (by simp; omega) as ⟨o3, e3⟩
  step as ⟨a1, ha1⟩
  step as ⟨s3, hs3⟩
  step with Naming.extend_known o3 s3 e3 (b := le 4 r.outsiders.val) (by simp [hs3, Naming.le_four_of ha1]) (by simp; omega) as ⟨o4, e4⟩
  step as ⟨i6, hi6⟩
  step as ⟨a2, ha2⟩
  step as ⟨s4, hs4⟩
  step with Naming.extend_known o4 s4 e4 (b := le 4 r.body.val.length)
    (by rw [hs4, to_slice_val, Naming.le_four_of ha2, hi6, Naming.le_four_cast, vec_len_val]) (by simp; omega) as ⟨o5, e5⟩
  step with Naming.extend_known o5 r.body.deref e5 (b := bytes r.body.val) (by simp) (by simp; omega) as ⟨o6, e6⟩
  have hl := congrArg List.length e6
  simp only [List.length_append, bytes_length, le_length, List.length_nil] at hl
  refine spec_mono (Naming.encode_loop_spec _ o6 _ (by simp) (by omega)) fun x e => ?_
  rw [e, e6, requestBytes, List.nil_append]
@[step] theorem nameRequest_spec (r : name.Request) (held : Slice U8)
    (h : 140 + r.body.val.length + 64 * r.salts.val.length ≤ Usize.max) :
    name.Request.name r held ⦃ x => bytes x.val = rid r (bytes held.val) ⦄ := by
  unfold name.Request.name
  step as ⟨b, hb⟩
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨s, hs⟩
  step as ⟨p, hp⟩
  refine spec_mono (digest_spec _ p ⟨by decide, by decide⟩) fun x e => ?_
  have hl : b.val.length = (requestBytes r).length := by rw [← hb, bytes_length]
  have : bytes s.val = le 4 (requestBytes r).length := by rw [hs, to_slice_val, Naming.le_four_of ha, hi, Naming.le_four_cast, vec_len_val, hl]
  rw [e, hp, rid, nameInput]
  simp [joined, parts, this, hb]

/-! ## decode -/
theorem Naming.salts_inj {l l' : List (Array U8 64#usize)} {x x' : Common.Bytes} (h : l.length = l'.length)
    (e : (l.map fun s => bytes s.val).flatten ++ x = (l'.map fun s => bytes s.val).flatten ++ x') : l = l' ∧ x = x' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons a l ih =>
    cases l' with
    | nil => simp at h
    | cons b l' =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at e
      obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
      obtain ⟨rfl, e3⟩ := ih (by simpa using h) e2
      exact ⟨by rw [Std.Array.ext _ _ (bytes_injective e1)], e3⟩
theorem requestBytes_inj {r r' : name.Request} {x x' : Common.Bytes} (h : Formed r) (h' : Formed r')
    (e : requestBytes r ++ x = requestBytes r' ++ x') : r = r' ∧ x = x' := by
  obtain ⟨k, s, p, o, b, l⟩ := r
  obtain ⟨k', s', p', o', b', l'⟩ := r'
  simp only [requestBytes, List.append_assoc] at e
  obtain ⟨e1, t1⟩ := List.append_inj e (by simp)
  obtain ⟨e2, t2⟩ := List.append_inj t1 (by simp)
  obtain ⟨e3, t3⟩ := List.append_inj t2 (by simp)
  obtain ⟨e4, t4⟩ := List.append_inj t3 (by simp)
  obtain ⟨e5, t5⟩ := List.append_inj t4 (by simp)
  obtain ⟨e6, t6⟩ := List.append_inj t5 (by simpa using Naming.le_four_inj h.1 h'.1 e5)
  obtain rfl := Std.Array.ext _ _ (bytes_injective e1)
  obtain rfl := Std.Array.ext _ _ (bytes_injective e2)
  obtain rfl := UScalar.eq_of_val_eq (Naming.le_four_inj p.hBounds p'.hBounds e3)
  obtain rfl := UScalar.eq_of_val_eq (Naming.le_four_inj o.hBounds o'.hBounds e4)
  obtain rfl := alloc.vec.Vec.ext _ _ (bytes_injective e6)
  obtain ⟨e7, e8⟩ := Naming.salts_inj (l := l.val) (l' := l'.val) (h.2.trans h'.2.symm) t6
  obtain rfl := alloc.vec.Vec.ext _ _ e7
  exact ⟨rfl, e8⟩
theorem requestBytes_head (r : name.Request) : ((requestBytes r).drop 128).take 4 = le 4 r.preparers.val ∧
    ((requestBytes r).drop 132).take 4 = le 4 r.outsiders.val ∧ ((requestBytes r).drop 136).take 4 = le 4 r.body.val.length := by
  have h1 : r.kid.val.length = 64 := r.kid.property
  have h2 : r.setup.val.length = 64 := r.setup.property
  have cut : ∀ (a b c : Common.Bytes) n, a.length = n → b.length = 4 → ((a ++ b ++ c).drop n).take 4 = b := by
    intro a b c n ha hb
    rw [List.append_assoc, List.drop_left' ha, List.take_left' hb]
  refine ⟨?_, ?_, ?_⟩
  · have := cut (bytes r.kid.val ++ bytes r.setup.val) (le 4 r.preparers.val) (le 4 r.outsiders.val ++ le 4 r.body.val.length ++
      bytes r.body.val ++ (r.salts.val.map fun s => bytes s.val).flatten) 128 (by simp) (by simp)
    simpa only [requestBytes, List.append_assoc] using this
  · have := cut (bytes r.kid.val ++ bytes r.setup.val ++ le 4 r.preparers.val) (le 4 r.outsiders.val) (le 4 r.body.val.length ++
      bytes r.body.val ++ (r.salts.val.map fun s => bytes s.val).flatten) 132 (by simp) (by simp)
    simpa only [requestBytes, List.append_assoc] using this
  · have := cut (bytes r.kid.val ++ bytes r.setup.val ++ le 4 r.preparers.val ++ le 4 r.outsiders.val) (le 4 r.body.val.length)
      (bytes r.body.val ++ (r.salts.val.map fun s => bytes s.val).flatten) 136 (by simp) (by simp)
    simpa only [requestBytes, List.append_assoc] using this
theorem numberName_spec (b : Slice U8) (i : Usize) (h : i.val + 4 ≤ b.val.length) :
    name.number b i ⦃ r => le 4 r.val = ((bytes b.val).drop i.val).take 4 ⦄ := by
  unfold name.number
  step as ⟨x0, h0⟩
  step as ⟨i1, e1⟩
  step as ⟨x1, h1⟩
  step as ⟨i2, e2⟩
  step as ⟨x2, h2⟩
  step as ⟨i3, e3⟩
  step as ⟨x3, h3⟩
  have : (b.val.drop i.val).take 4 = [x0, x1, x2, x3] := by
    refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
    have hj : j < 4 := by simp at hj; omega
    rw [List.getElem_take, List.getElem_drop]
    interval_cases j <;> simp [h0, h1, h2, h3, e1, e2, e3]
  rw [u32_from_le, ← bytes_drop, ← bytes_take, this]
  exact Naming.le_of_number (bytes [x0, x1, x2, x3])
theorem digestName_spec (b : Slice U8) (i : Usize) (h : i.val + 64 ≤ b.val.length) :
    name.digest b i ⦃ r => bytes r.val = ((bytes b.val).drop i.val).take 64 ⦄ := by
  unfold name.digest
  step as ⟨s, back, hs, hback⟩
  step as ⟨j, hj⟩
  step as ⟨s1, h1, h1'⟩
  step as ⟨s2, h2⟩
  rw [hback, h2, Array.from_slice_val _ _ (by simp at h1' ⊢; omega), h1, List.slice, bytes_take, bytes_drop]
  congr 1; omega
theorem Naming.decode_loop_spec (b : Slice U8) (len n : Usize) (v : alloc.vec.Vec (Array U8 64#usize)) (hv : v.val = [])
    (h : 140 + len.val + 64 * n.val ≤ b.val.length) : name.Request.decode_loop ⟨0#usize, n⟩ b len v ⦃ x => x.val.length = n.val ∧
      (x.val.map fun s => bytes s.val).flatten = ((bytes b.val).drop (140 + len.val)).take (64 * n.val) ⦄ := by
  unfold name.Request.decode_loop
  have hH : name.HEAD.val = 140 := by simp [name.HEAD]
  have hb := b.property
  refine index_loop _ (fun k (x : alloc.vec.Vec (Array U8 64#usize)) => x.val.length = k ∧
    (x.val.map fun s => bytes s.val).flatten = ((bytes b.val).drop (140 + len.val)).take (64 * k)) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    simp only [name.Request.decode_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with digestName_spec b i3 (by omega) as ⟨a, ha⟩
    step as ⟨y, hy⟩
    refine ⟨y, rfl, by simp [hy, h1], ?_⟩
    rw [hy, List.map_append, List.flatten_append, h2, Nat.mul_add_one, List.take_add, List.drop_drop]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, ha]
    congr 3; omega
  · rintro it it' x e hx
    simp only [name.Request.decode_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, hx⟩
/-- Bytes that hold a formed request have the length that their head gives. -/
theorem Naming.length_of_head {x : Common.Bytes} {p o l : U32} (hp : le 4 p.val = (x.drop 128).take 4) (ho : le 4 o.val = (x.drop 132).take 4)
    (hl : le 4 l.val = (x.drop 136).take 4) (h : ∃ r, Formed r ∧ requestBytes r = x) :
    x.length = 140 + l.val + 64 * (members (p ||| o).val).card := by
  obtain ⟨r, f, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := requestBytes_head r
  obtain rfl := UScalar.eq_of_val_eq (Naming.le_four_inj p.hBounds r.preparers.hBounds (hp.trans h1))
  obtain rfl := UScalar.eq_of_val_eq (Naming.le_four_inj o.hBounds r.outsiders.hBounds (ho.trans h2))
  rw [requestBytes_length, f.2, targets_eq, Naming.le_four_inj l.hBounds f.1 (hl.trans h3)]
@[step] theorem decodeRequest_spec (b : Slice U8) : name.Request.decode b ⦃ x => match x with
    | .Ok r => Formed r ∧ requestBytes r = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ r, Formed r ∧ requestBytes r = bytes b.val ⦄ := by
  unfold name.Request.decode
  have hH : name.HEAD.val = 140 := by simp [name.HEAD]
  have hb := b.property
  dsimp only
  split
  · rename_i c
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    rintro ⟨r, -, e⟩
    have := congrArg List.length e
    rw [requestBytes_length, bytes_length] at this
    scalar_tac
  rename_i c
  have c : 140 ≤ b.val.length := by scalar_tac
  step with numberName_spec b 128#usize (by simp; omega) as ⟨p, hp⟩
  step with numberName_spec b 132#usize (by simp; omega) as ⟨o, ho⟩
  step with numberName_spec b 136#usize (by simp; omega) as ⟨l, hl⟩
  have key := Naming.length_of_head hp ho hl
  rw [bytes_length] at key
  step as ⟨len, hlen⟩
  have hlen : len.val = l.val := by rw [hlen]; scalar_tac
  step as ⟨t, ht⟩
  step as ⟨n, hn⟩
  step as ⟨count, hc⟩
  have hm := Naming.members_le (p ||| o).val
  have hc : count.val = (members (p ||| o).val).card := by rw [hc, ← ht, ← hn]; scalar_tac
  step as ⟨i5, h5⟩
  split
  · rename_i c1
    refine (spec_ok _).2 ⟨rfl, fun h => ?_⟩
    have := key h
    scalar_tac
  rename_i c1
  have c1 : 140 + len.val ≤ b.val.length := by scalar_tac
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  split
  · rename_i c2
    refine (spec_ok _).2 ⟨rfl, fun h => ?_⟩
    have := key h
    scalar_tac
  rename_i c2
  have c2 : b.val.length = 140 + len.val + 64 * count.val := by scalar_tac
  step with Naming.decode_loop_spec b len count (.with_capacity _ count) rfl (by omega) as ⟨salts, s1, s2⟩
  step as ⟨i10, h10⟩
  step as ⟨s, hs, hs'⟩
  step as ⟨body, hbody⟩
  step with digestName_spec b 0#usize (by simp; omega) as ⟨kid, hk⟩
  step with digestName_spec b 64#usize (by simp; omega) as ⟨setup, hu⟩
  have hbl : body.val.length = l.val := by
    rw [hbody, hs, List.slice, List.length_take, List.length_drop]; omega
  have hbb : bytes body.val = ((bytes b.val).drop 140).take len.val := by
    rw [hbody, hs, List.slice, bytes_take, bytes_drop, hH, show i10.val - 140 = len.val by omega]
  refine ⟨⟨hbl ▸ l.hBounds, by rw [targets_eq]; exact s1.trans hc⟩, ?_⟩
  simp only [requestBytes]
  rw [hk, hu, hp, ho, hbl, hl, hbb, s2]
  show ((bytes b.val).drop 0).take 64 ++ ((bytes b.val).drop 64).take 64 ++ ((bytes b.val).drop 128).take 4 ++
    ((bytes b.val).drop 132).take 4 ++ ((bytes b.val).drop 136).take 4 ++ _ ++ _ = _
  rw [List.drop_zero, ← List.take_add, ← List.take_add, ← List.take_add, ← List.take_add, ← List.take_add, ← List.take_add,
    List.take_of_length_le (by rw [bytes_length]; omega)]

/-! ## The tests of a request -/
theorem Naming.members_disjoint (a b : U32) : Disjoint (members a.val) (members b.val) ↔ (a &&& b).val = 0 := by
  rw [Finset.disjoint_left, UScalar.val_and]
  refine ⟨fun h => Nat.eq_of_testBit_eq fun j => ?_, fun h j ha hb => ?_⟩
  · rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases c : j < 32
    · have := @h j
      simp only [mem_members] at this
      cases e : a.val.testBit j <;> simp_all
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.hBounds (Nat.pow_le_pow_right (by norm_num) (by simpa using c)))]; rfl
  · have := congrArg (·.testBit j) h
    simp only [mem_members] at ha hb
    simp [ha.2, hb.2] at this
theorem Naming.members_below (a : U32) (n : ℕ) : (∀ j ∈ members a.val, j < n) ↔ a.val >>> n = 0 := by
  refine ⟨fun h => Nat.eq_of_testBit_eq fun j => ?_, fun h j hj => ?_⟩
  · rw [Nat.testBit_shiftRight, Nat.zero_testBit]
    by_cases c : n + j < 32
    · by_contra e
      have := h (n + j) (mem_members.2 ⟨c, by simpa using e⟩)
      omega
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le a.hBounds (Nat.pow_le_pow_right (by norm_num) (by simpa using c)))
  · by_contra c
    have := congrArg (·.testBit (j - n)) h
    simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at this
    rw [show n + (j - n) = j by omega, (mem_members.1 hj).2] at this
    cases this
theorem Naming.members_mem (a j : ℕ) (h : j < 32) : j ∈ members a ↔ (a >>> j) &&& 1 = 1 := by
  rw [mem_members, Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  simp [h]
theorem Naming.members_low (a j : ℕ) : members (a &&& (2 ^ j - 1)) = (members a).filter (· < j) := by
  ext i
  simp only [mem_members, Finset.mem_filter, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  tauto
theorem fits_on (r : name.Request) (k : keys.Keys) (s : name.Salt) (h : Valid k.terms ∧ k.me.val < k.terms.n.val) :
    name.Request.fits r k s ⦃ x => x = orOrder (Fits r k s) ⦄ := by
  obtain ⟨⟨-, h1, h2, -⟩, h3⟩ := h
  unfold name.Request.fits
  step as ⟨t, ht⟩
  simp only [array_eq, bind_tc_ok]
  apply spec_bind (Pₘ := fun g : Bool => (g = true ↔ Fits r k s))
  · rw [Fits, targets_eq, Naming.members_disjoint, Naming.members_below, Naming.members_mem _ _ (by omega)]
    have ht : r.preparers ||| r.outsiders = t := UScalar.eq_of_val_eq (by rw [ht])
    rw [ht]
    split
    swap; · simp_all
    split
    swap; · simp_all
    split
    swap; · simp_all
    step as ⟨i, hi⟩
    rw [← hi]
    split
    swap; · exact (spec_ok _).2 ⟨nofun, fun c => absurd (UScalar.eq_of_val_eq c.2.2.2.1) ‹_›⟩
    step as ⟨i1, hi1⟩
    rw [← hi1]
    split
    swap; · exact (spec_ok _).2 ⟨nofun, fun c => absurd (UScalar.eq_of_val_eq c.2.2.2.2.1) ‹_›⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have e3 : i2.val &&& 1 = i3.val := by rw [hi3, UScalar.val_and]; rfl
    rw [← hi2, e3]
    split
    swap; · exact (spec_ok _).2 ⟨nofun, fun c => absurd (UScalar.eq_of_val_eq c.2.2.2.2.2.1) ‹_›⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have e5 : (members r.preparers.val).card = i5.val := by rw [hi5, ← hi4]; scalar_tac
    rw [e5, ← hi6]
    split
    swap; · exact (spec_ok _).2 ⟨nofun, fun c => absurd c.2.2.2.2.2.2.1 ‹_›⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    have e9 : (members t.val).card = i9.val := by rw [hi9, ← hi8]; scalar_tac
    rw [e9, ← vec_len_val, decide_eq_true_iff]
    refine ⟨fun c => ⟨of_decide_eq_true ‹_›, of_decide_eq_true ‹_›, of_decide_eq_true ‹_›, congrArg _ ‹i = _›, congrArg _ ‹i1 = _›,
      congrArg _ ‹i3 = _›, ‹i5 > i6›, congrArg _ c⟩, fun c => UScalar.eq_of_val_eq c.2.2.2.2.2.2.2⟩
  · intro g hg
    cases g <;> simp_all [orOrder]
@[step] theorem fits_spec (r : name.Request) (k : keys.Keys) (s : name.Salt) (h : Fit k) :
    name.Request.fits r k s ⦃ x => x = orOrder (Fits r k s) ⦄ := fits_on r k s ⟨h.valid, h.me⟩
theorem admits_on (r : name.Request) (k : keys.Keys) (s : name.Salt) (h : Valid k.terms ∧ k.me.val < k.terms.n.val) :
    name.Request.admits r k s ⦃ x => x = orOrder (Admits r k s) ⦄ := by
  unfold name.Request.admits
  step with fits_on r k s h as ⟨x, hx⟩
  obtain ⟨⟨-, -, h2, -⟩, h3⟩ := h
  by_cases f : Fits r k s
  swap
  · simp [hx, orOrder, f, Admits, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp only [hx, orOrder, f, Admits, if_true, true_and, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨t, ht⟩
  step as ⟨i1, h1⟩
  have p : 2 ^ k.me.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1 : i1.val = 2 ^ k.me.val := by
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by scalar_tac)]
  have := Nat.two_pow_pos k.me.val
  step as ⟨i2, h2⟩
  step as ⟨before, hb⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  have e : i4.val = place r k.me.val := by
    rw [place, targets_eq, ← Naming.members_low, ← ht, ← h1, ← h2, ← UScalar.val_and, ← hb, ← h3, h4]; scalar_tac
  have lt : place r k.me.val < r.salts.val.length := by
    rw [f.2.2.2.2.2.2.2]
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨_, f.2.2.2.2.2.1, lt_irrefl _⟩)
  step as ⟨a, ha⟩
  rw [array_eq, List.getElem?_eq_getElem lt]
  simp only [e] at ha
  by_cases c : a = s.bytes <;> simp [c, ← ha]
@[step] theorem admits_spec (r : name.Request) (k : keys.Keys) (s : name.Salt) (h : Fit k) :
    name.Request.admits r k s ⦃ x => x = orOrder (Admits r k s) ⦄ := admits_on r k s ⟨h.valid, h.me⟩

/-! ## The claims -/
theorem salts_holds : Salts := ⟨drawSalt_spec, bytesSalt_spec⟩
theorem names_holds : Names := ⟨key_name_spec, itemName_spec, runName_spec⟩
theorem requests_holds : Requests := by
  intro W
  have m : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
  refine ⟨fun r held h1 h2 => ⟨encodeRequest_spec r (by omega), nameRequest_spec r held (by omega)⟩, decodeRequest_spec,
    fun r b f e => spec_mono (decodeRequest_spec b) ?_, fun r r' held held' f f' e => ?_⟩
  · rintro (r' | _) h
    · rw [(requestBytes_inj (x := []) (x' := []) h.1 f (by rw [h.2, e])).1]
    · exact absurd ⟨r, f, e.symm⟩ h.2
  · simp only [nameInput, List.append_assoc] at e
    exact requestBytes_inj f f' (List.append_inj e (by simp)).2
theorem admission_holds : Admission := fun r k s h => ⟨fits_on r k s ⟨h.fit.valid, h.fit.me⟩, admits_on r k s ⟨h.fit.valid, h.fit.me⟩⟩

end Refine.SeedEngine.Proof
