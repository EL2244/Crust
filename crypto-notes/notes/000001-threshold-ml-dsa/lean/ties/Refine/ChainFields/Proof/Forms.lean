import Refine.ChainFields.Statement
import Refine.Chain.Proof.Bytes
import Refine.Maps.All
/-! # Fields, leaders and the record -/
noncomputable section
namespace Refine.ChainFields
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_fields Spec Classical
open Common (Bytes)

theorem key_val : varve.wire.KEY.val = 32 := by simp [varve.wire.KEY]
theorem set_val : votes.SET.val = 16 := by simp [votes.SET]

theorem number_lt : ∀ b : Bytes, number b < 256 ^ b.length := by
  intro b
  induction b using List.reverseRecOn with
  | nil => simp [number]
  | append_singleton b x ih =>
    have := x.isLt
    simp only [number, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton,
      pow_succ] at ih ⊢
    omega

@[step] theorem number_spec (b : Slice U8) (h : b.length ≤ 16) : votes.number b ⦃ r => r.val = number (Rust.bytes b.val) ⦄ := by
  unfold votes.number votes.number_loop
  refine Rust.index_loop _ (fun i x => x.val = number (Rust.bytes (b.val.take i))) _ _ _ _ (by simp) (by simp [number]) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < b.val.length := by simpa using hi
    have lt := number_lt (Rust.bytes (b.val.take i.val))
    have : 256 ^ (Rust.bytes (b.val.take i.val)).length ≤ 256 ^ 15 := Nat.pow_le_pow_right (by omega) (by have : b.val.length ≤ 16 := h; simp; omega)
    simp only [votes.number_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    have := y.hBounds
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_add_one, Rust.bytes_append]
    simp [hz, ha, hx, hy, hi, number]
  · intro it it' x e hx
    simpa [votes.number_loop.body, e] using hx

@[step] theorem zero_spec (b : Slice U8) : votes.zero b ⦃ r => r = true ↔ ∀ x ∈ Rust.bytes b.val, x = 0 ⦄ := by
  unfold votes.zero votes.zero_loop
  refine spec_mono (Rust.all_loop _ (fun i => b.val[i]! = 0#u8) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    have hi : i.val < b.val.length := by simpa using hi
    simp only [votes.zero_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    cases x
    · simp
    · simp only [if_true]
      step as ⟨y, hy⟩
      simp [hy, hi]
  · intro it it' x e
    simp [votes.zero_loop.body, e]
  · intro r h
    rw [h]
    simp only [true_and, Rust.bytes, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro a x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have := a j (by simp) (by simpa using hj)
      rw [getElem!_pos b.val j hj] at this
      rw [this]; rfl
    · intro a j _ hj
      have hj : j < b.val.length := by simpa using hj
      rw [getElem!_pos b.val j hj]
      exact Rust.byte_injective (a _ (List.getElem_mem hj))

theorem field_spec (w : Words64) (size : Usize) (view : U64) (keys : Slice U8) (h : keys.length < 2 ^ 32) :
    votes.field size view keys ⦃ r => octets r = field size.val view.val (Rust.bytes keys.val) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  unfold votes.field field
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have lu : i.val = 8 + keys.val.length := by simpa using hi
  split
  · rename_i c
    have c : size.val < 8 + keys.val.length := by rw [← lu]; simpa using c
    simp [octets, c]
  · rename_i c
    have c : 8 + keys.val.length ≤ size.val := by rw [← lu]; simpa using c
    refine spec_bind (Rust.extend_spec _ _ (by simp [alloc.vec.Vec.with_capacity, w'])) fun v hv => ?_
    have e : Rust.bytes v.val = _root_.Consensus.be 8 view.val := by
      rw [hv, ← Refine.Chain.bytes_to_be_bytes]; simp [core.num.U64.to_be_bytes, alloc.vec.Vec.with_capacity]
    have l8 : v.val.length = 8 := by rw [hv]; simp [alloc.vec.Vec.with_capacity]
    step as ⟨u, hu⟩
    step as ⟨t, ht⟩
    rw [Rust.bytes_length, if_pos c]
    simp only [octets, Option.map_some, ht, List.resize, hu, l8, List.length_append]
    rw [if_pos (by omega), List.take_of_length_le (by simp [l8, c]), Rust.bytes_append, Rust.bytes_append, e]
    simp [zeros, Rust.bytes, Nat.sub_sub, Rust.byte]

@[step] theorem view_of_spec (b : Slice U8) (h : 8 ≤ b.length) : votes.view_of b ⦃ r => r.val = viewOf (Rust.bytes b.val) ⦄ := by
  unfold votes.view_of viewOf
  step as ⟨s, hs⟩
  have hs : s.val = b.val.take 8 := by simpa using hs
  step as ⟨i, hi⟩
  have lt := number_lt (Rust.bytes s.val)
  have : (Rust.bytes s.val).length = 8 := by simp [hs, h]
  rw [this] at lt
  rw [← Rust.bytes_take, ← hs, ← hi]
  scalar_tac

@[step] theorem ends_at_spec (b : Slice U8) (len : Usize) (h : 8 ≤ b.length) :
    votes.ends_at b len ⦃ r => r = (keysOf (Rust.bytes b.val) len.val).isSome ⦄ := by
  have h : 8 ≤ b.val.length := h
  unfold votes.ends_at keysOf
  step as ⟨i, hi⟩
  have hi : i.val = b.val.length - 8 := by simpa using hi
  split
  · rename_i c
    have c : len.val ≤ i.val := c
    step as ⟨j, hj⟩
    step as ⟨s, hs⟩
    refine spec_mono (zero_spec s) fun r hr => ?_
    rw [hs, Rust.bytes_drop, hj] at hr
    have : 8 + len.val ≤ (Rust.bytes b.val).length := by simp; omega
    by_cases z : ∀ x ∈ (Rust.bytes b.val).drop (8 + len.val), x = 0
    · rw [if_pos ⟨this, z⟩, hr.2 z]; rfl
    · rw [if_neg fun y => z y.2]; simpa using fun y => z (hr.1 y)
  · rename_i c
    have c : ¬ len.val ≤ i.val := c
    have : ¬ 8 + len.val ≤ (Rust.bytes b.val).length := by simp; omega
    simp [this, -Rust.bytes_length]

theorem max_fields_spec (n : Usize) (h : n.val ≤ 1024) : votes.max_fields n ⦃ r => r.val = maxFields n.val ⦄ := by
  have big := Rust.usize_big
  have hkey := key_val
  have hset := set_val
  unfold votes.max_fields maxFields faults
  simp only [lift, bind_tc_ok]
  have e : (core.num.Usize.saturating_sub n 1#usize).val = n.val - 1 := by
    show (BitVec.ofNat _ _).toNat = _
    have := n.hBounds
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp
  step as ⟨f, hf⟩
  rw [e] at hf
  have hf : f.val = (n.val - 1) / 3 := hf
  have hf' : f.val ≤ 341 := by omega
  have hn : f.val ≤ n.val := by omega
  step as ⟨a, ha⟩
  have : varve.wire.KEY.val * a.val ≤ Usize.max := by rw [hkey]; omega
  have : varve.wire.KEY.val * f.val ≤ Usize.max := by rw [hkey]; omega
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  have hc' : c.val = 32 * f.val := by rw [hc, key_val]
  step as ⟨d, hd⟩
  have hb' : b.val = 32 * a.val := by rw [hb, key_val]
  have : f.val * d.val ≤ 341 * 11000 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨g, hg⟩
  step as ⟨k, hk⟩
  simp_all

theorem drawn_spec (s : Array U8 32#usize) (n : U32) (h : 1 ≤ n.val) :
    votes.drawn s n ⦃ r => r.val = number ((Rust.bytes s.val).take 16) % n.val ⦄ := by
  unfold votes.drawn
  step as ⟨a, ha⟩
  have ha : a.val = s.val.take 16 := by simpa using ha
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  step as ⟨j, hj⟩
  have : j.val < n.val := by rw [hj]; exact Nat.mod_lt _ (by have : 0 < n.val := h; simpa using this)
  have e : (UScalar.cast .U32 j).val = j.val := by scalar_tac
  rw [e, hj, hi, ha, Rust.bytes_take]; simp

theorem forms (w : Words64) : Forms := by
  refine ⟨field_spec w, fun b h => ⟨view_of_spec b h, fun len => ends_at_spec b len h⟩, max_fields_spec,
    fun epoch view seed n h => ⟨?_, fun s => drawn_spec s n h⟩⟩
  unfold votes.elect
  cases seed with
  | some s => exact spec_mono (drawn_spec s n h) fun r hr => ⟨hr, hr ▸ Nat.mod_lt _ h⟩
  | none =>
    simp only [lift, bind_tc_ok]
    step as ⟨j, hj⟩
    have : j.val < n.val := by rw [hj]; exact Nat.mod_lt _ (by have : 0 < n.val := h; simpa using this)
    have e : (UScalar.cast .U32 j).val = j.val := by scalar_tac
    rw [e]
    refine ⟨?_, this⟩
    rw [hj, core.num.U64.wrapping_add_val_eq]
    simp [leader, UScalar.size, U64.size, U64.numBits]

/-! ## The record -/
open Refine.Maps alloc.collections.btree.map
instance : Cmp (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64) := ⟨pair_cmp _ _⟩
theorem toAt_key (a : U64 × U64) : toAt a = key a := rfl
theorem toAt_inj {a b : U64 × U64} : toAt a = toAt b ↔ a = b := key_inj (K := U64 × U64)
/-- The entries with their rounds as numbers. -/
def held (l : List ((U64 × U64) × RValue)) : List (At × RValue) := l.map fun x => (toAt x.1, x.2)

theorem pcmp : PCmp core.cmp.PartialOrdU64 := ⟨fun _ _ => congrArg (fun c => ok (some c)) (compare_nat _ _)⟩
theorem lt_eq (a b : U64 × U64) :
    Pair.Insts.CoreCmpPartialOrdPair.lt core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 a b = ok (decide (toAt a < toAt b)) := by
  rw [_root_.Pair.Insts.CoreCmpPartialOrdPair.lt, core.cmp.PartialOrd.lt_body,
    @pair_partial_cmp _ _ _ _ _ _ _ _ _ _ pcmp pcmp]
  simp [toAt_key]; rfl
theorem ne_eq' (a b : U64 × U64) :
    Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqU64 core.cmp.PartialEqU64 a b = ok (decide (toAt a ≠ toAt b)) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  by_cases c : a1 = b1 <;> by_cases d : a2 = b2 <;> simp [_root_.Pair.Insts.CoreCmpPartialEqPair.ne, toAt_inj, c, d]

theorem trim_spec (m : BTreeMap (U64 × U64) RValue Global) (hl : m.items.length ≤ 65537) (f t b : U64 × U64) :
    votes.Record.put_loop m f t b ⦃ r => held r.items = trim (toAt f) (held m.items) ∧ r.items <:+ m.items ⦄ := by
  have := Rust.usize_big
  unfold votes.Record.put_loop
  refine loop.spec_decr_nat (·.items.length)
    (fun x => trim (toAt f) (held x.items) = trim (toAt f) (held m.items) ∧ x.items <:+ m.items) _ _ _ ?_ ⟨rfl, List.suffix_rfl⟩
  rintro ⟨l⟩ ⟨h1, h2⟩
  have len := h2.length_le
  dsimp only at h1 h2 len ⊢
  unfold votes.Record.put_loop.body votes.Record.yields
  cases l with
  | nil => simpa [BTreeMap.first_key_value, held, trim] using h1
  | cons x l =>
    obtain ⟨a, v⟩ := x
    have e : (⟨BitVec.ofNat _ (l.length + 1)⟩ : Usize).val = l.length + 1 := Rust.usize_mk_val _ (by simp at len; omega)
    simp only [BTreeMap.first_key_value, List.head?_cons, bind_tc_ok, uncurry_apply_pair, BTreeMap.len, List.length_cons,
      lt_eq, BTreeMap.pop_first]
    simp only [held, List.map_cons, trim, List.length_map] at h1
    by_cases c : 256 < l.length + 1
    · have c' : (⟨BitVec.ofNat _ (l.length + 1)⟩ : Usize) > votes.KEPT := by
        show votes.KEPT.val < _; rw [e]; simpa [votes.KEPT] using c
      rw [if_pos c']
      by_cases d : toAt a < toAt f
      · rw [if_pos ⟨c, d⟩] at h1
        simpa [d, held] using ⟨h1, (List.suffix_cons _ _).trans h2⟩
      · rw [if_neg (fun z => d z.2)] at h1
        simpa [d, held] using ⟨h1, h2⟩
    · have c' : ¬ (⟨BitVec.ofNat _ (l.length + 1)⟩ : Usize) > votes.KEPT := by
        show ¬ votes.KEPT.val < _; rw [e]; simpa [votes.KEPT] using c
      rw [if_neg c', if_neg (fun z => c z.1)] at *
      simpa [held] using ⟨h1, h2⟩

theorem spare_spec (l : List ((U64 × U64) × RValue)) (f t b : U64 × U64) :
    votes.Record.spare_loop ⟨l⟩ f t b ⦃ r => r = (l.find? fun x => x.1 ≠ f ∧ x.1 ≠ t ∧ x.1 ≠ b).map (·.1) ⦄ := by
  unfold votes.Record.spare_loop
  refine loop.spec_decr_nat (·.items.length) (fun x => (x.items.find? fun x => x.1 ≠ f ∧ x.1 ≠ t ∧ x.1 ≠ b) =
    l.find? fun x => x.1 ≠ f ∧ x.1 ≠ t ∧ x.1 ≠ b) _ _ _ ?_ rfl
  rintro ⟨m⟩ h
  dsimp only at h ⊢
  unfold votes.Record.spare_loop.body
  cases m with
  | nil => rw [← h]; simp [Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  | cons x m =>
    obtain ⟨a, v⟩ := x
    simp only [Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_tc_ok, uncurry_apply_pair, ne_eq',
      ne_eq, toAt_inj]
    rw [← h]
    by_cases c1 : a = f <;> by_cases c2 : a = t <;> by_cases c3 : a = b <;> simp [c1, c2, c3]

theorem drop_found {K V κ : Type} [Keyed K κ] [LinearOrder κ] (p : K × V → Bool) : ∀ {l : List (K × V)}, Rises l →
    ∀ x, l.find? p = some x → drop l (key x.1) = l.eraseP p
  | [], _, _, h => by simp at h
  | y :: l, hl, x, h => by
    have lo := (rises_cons.1 hl).1
    by_cases c : p y
    · obtain rfl : y = x := by simpa [c] using h
      rw [List.eraseP_cons_of_pos c, drop, List.filter_cons_of_neg (by simp)]
      exact List.filter_eq_self.2 fun z hz => by simpa using ne_of_gt (lo z hz)
    · rw [List.find?_cons_of_neg c] at h
      rw [List.eraseP_cons_of_neg c, ← drop_found p (rises_cons.1 hl).2 x h, drop,
        List.filter_cons_of_pos (by simpa using ne_of_lt (lo x (List.mem_of_find?_eq_some h)))]
      rfl

theorem records : Records := by
  have := Rust.usize_big
  refine ⟨by simp [votes.Record.Insts.CoreDefaultDefault.default, BTreeMapKVGlobal.Insts.CoreDefaultDefault.default,
    Pair.Insts.CoreDefaultDefault.default, toRecord, toAt]; rfl, fun r a v h => ?_⟩
  have hr : Rises r.held.items := by simpa [toRecord, Rises, List.pairwise_map, toAt_key] using h.1
  have hl : r.held.items.length ≤ 65536 := by simpa [toRecord] using h.2
  unfold votes.Record.put Record.put
  step as ⟨old, m, _, hm⟩
  have lm : m.items.length ≤ 65537 := by rw [hm, hr.length_put]; split <;> omega
  have em : held m.items = (toRecord r).held.filter (·.1 < toAt a) ++ (toAt a, v) :: (toRecord r).held.filter (toAt a < ·.1) := by
    simp [hm, held, put, below, above, toRecord, List.filter_map, Function.comp_def, toAt_key]
    rfl
  refine spec_bind (trim_spec m lm _ _ _) fun m1 ⟨h1, h2⟩ => ?_
  have r1 : Rises m1.items := (hm ▸ hr.put a v).sublist h2.sublist
  have l1 := h2.length_le
  step as ⟨i, hi⟩
  have most : votes.MOST ⦃ x => x.val = 65536 ⦄ := by
    unfold votes.MOST
    refine spec_mono (Usize.ShiftLeft_IScalar_spec _ _ (by decide) (by cases System.Platform.numBits_eq <;> simp [*])) fun x hx => ?_
    rw [hx.1]; exact Nat.mod_eq_of_lt (by scalar_tac)
  refine spec_bind most fun k hk => ?_
  rw [← em, show (toRecord r).floor = toAt r.floor from rfl, ← h1]
  have lh : (held m1.items).length = i.val := by simp [held, hi]
  simp only [lh]
  split
  · rename_i c
    have c : 65536 < i.val := hk ▸ c
    rw [if_pos c]
    simp only [votes.Record.spare, BTreeMap.iter, bind_tc_ok]
    refine spec_bind (spare_spec _ _ _ _) fun o ho => ?_
    have er : (held m1.items).eraseP (fun x => x.1 ≠ toAt r.floor ∧ x.1 ≠ (toRecord r).tested ∧ x.1 ≠ (toRecord r).built) =
        held (m1.items.eraseP fun x => x.1 ≠ r.floor ∧ x.1 ≠ r.tested ∧ x.1 ≠ r.built) := by
      simp [held, List.eraseP_map, Function.comp_def, toRecord, toAt_inj]
    rw [er]
    cases hf : m1.items.find? fun x => x.1 ≠ r.floor ∧ x.1 ≠ r.tested ∧ x.1 ≠ r.built with
    | none =>
      rw [hf] at ho
      subst ho
      rw [List.eraseP_of_forall_not (by simpa using List.find?_eq_none.1 hf)]
      exact (spec_ok _).2 rfl
    | some x =>
      rw [hf] at ho
      subst ho
      dsimp only [Option.map_some]
      step as ⟨old, m2, _, hm2⟩
      rw [← drop_found _ r1 x hf, ← hm2]; rfl
  · rename_i c
    have c : ¬ 65536 < i.val := hk ▸ c
    rw [if_neg c]
    exact (spec_ok _).2 rfl

end Refine.ChainFields
