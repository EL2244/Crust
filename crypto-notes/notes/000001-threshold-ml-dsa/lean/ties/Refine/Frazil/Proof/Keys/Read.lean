import Refine.Frazil.Proof.Keys.Write
/-! # A share from its stored form -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.key (Group Share)
open frazil.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA power2Round)
open Refine.Mldsa (vq AllRed IsMatrix Gives used matrixOf read)
open Refine.SeedEngine.Large (P RedP)

open Keys Residue
namespace Keys
theorem or_zero (a b : U64) : (a ||| b).val = 0 ↔ a.val = 0 ∧ b.val = 0 := by
  rw [UScalar.val_or, Nat.or_eq_zero_iff]
theorem read_loop_spec (n : Usize) (bound o : U64) (v : alloc.vec.Vec U64) (hn : v.val.length = n.val) (h1 : 1 ≤ bound.val)
    (h2 : bound.val ≤ 2 ^ 62) (hv : ∀ x ∈ v.val, x.val < 2 ^ 62) :
    key.read_loop ⟨0#usize, n⟩ bound o v ⦃ r => (r.val = 0 ↔ o.val = 0 ∧ ∀ x ∈ v.val, x.val < bound.val) ⦄ := by
  unfold key.read_loop
  refine index_loop _ (fun k (r : U64) => r.val = 0 ↔ o.val = 0 ∧ ∀ x ∈ v.val.take k, x.val < bound.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    simp only [key.read_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, ?_⟩
    have lt := hv y (hy ▸ List.getElem_mem _)
    have : c.val = 0 ↔ y.val < bound.val := by
      rw [hc, core.num.U64.wrapping_sub_val_eq, Nat.shiftRight_eq_div_pow, show UScalar.size .U64 = 2 ^ 64 by simp [U64.size, U64.numBits]]
      omega
    rw [or_zero, hx, this, List.take_succ_eq_append_getElem (by omega), ← hy]
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, and_assoc]
  · intro it it' x e hx
    simp only [key.read_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by rwa [List.take_of_length_le hn.le] at hx⟩
/-- The n bytes from place a on. -/
def part (b : Slice U8) (a n : ℕ) : Bytes := ((bytes b.val).drop a).take n
theorem part_length {b : Slice U8} {a n : ℕ} (h : a + n ≤ b.val.length) : (part b a n).length = n := by simp [part]; omega
theorem part_add (b : Slice U8) (a m n : ℕ) : part b a (m + n) = part b a m ++ part b (a + m) n := by
  rw [part, List.take_add, List.drop_drop]; rfl
theorem read_spec (W : Words64) (b : Slice U8) (a count bits : Usize) (bound o : U64) (len : ℕ) (hl : 8 * len = count.val * bits.val)
    (hc : count.val < 2 ^ 56) (hb : bits.val ≤ 56) (ha : a.val + len ≤ b.val.length) (h1 : 1 ≤ bound.val) (h2 : bound.val ≤ 2 ^ 62) :
    key.read b a count bits bound o ⦃ v a' o' => v.val.length = count.val ∧ (∀ x ∈ v.val, x.val < 2 ^ bits.val) ∧
      pack bits.val (nats v.val) = part b a.val len ∧ a'.val = a.val + len ∧ (o'.val = 0 ↔ o.val = 0 ∧ ∀ x ∈ v.val, x.val < bound.val) ⦄ := by
  unfold key.read
  have := b.property
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 count rfl as ⟨z, hz⟩
  step with Wide.bytes_spec W count bits hc hb as ⟨n, hn⟩
  have hn : n.val = len := by omega
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step as ⟨i, hi⟩
  step as ⟨s, hs, hs'⟩
  have lz : z.slice.val.length = count.val := by show z.val.length = _; simp [hz]
  have es : bytes s.val = part b a.val len := by rw [hs, List.slice, bytes_take, bytes_drop, part, hi, hn, Nat.add_sub_cancel_left]
  step with Pads.wide_run W z.slice s bits true hb (by rw [← bytes_length, es, part_length ha, lz]; omega) as ⟨y, hy⟩
  have hy : nats y.val = split bits.val count.val (number (part b a.val len)) := by
    rw [hy, lz, es, show nats z.slice.val = List.replicate count.val 0 by show nats z.val = _; simp [hz, nats]]
    refine List.ext_getElem (by simp [moved, split_length]) fun j h h' => ?_
    have := (split_lt _ _ _ _ (List.getElem_mem h')).trans_le (Nat.pow_le_pow_right (by norm_num) (hb.trans (by norm_num : 56 ≤ 64)))
    simp [moved, Nat.mod_eq_of_lt (by simpa using this)]
  have ly : y.val.length = count.val := by rw [← nats_length, hy, split_length]
  have lt : ∀ x ∈ y.val, x.val < 2 ^ bits.val := fun x hx => split_lt _ count.val _ x.val (by rw [← hy]; exact List.mem_map_of_mem hx)
  step with read_loop_spec count bound o ⟨y⟩ ly h1 h2 (fun x hx =>
    (lt x hx).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) as ⟨o', ho⟩
  step as ⟨a', ha'⟩
  exact ⟨ly, lt, by rw [show nats (alloc.vec.Vec.val ⟨y⟩) = _ from hy, pack_split (by rw [part_length ha, hl])], by omega, ho⟩
theorem narrow_spec (w : zeroize.Zeroizing (alloc.vec.Vec U64)) (lane : alloc.vec.Vec U32) (h : lane.val.length = w.val.val.length)
    (lt : ∀ x ∈ w.val.val, x.val < 2 ^ 23) : key.read_lane_loop ⟨0#usize, lane.len⟩ w lane ⦃ r => nats r.val = nats w.val.val ⦄ := by
  unfold key.read_lane_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length = lane.val.length ∧ nats (r.val.take k) = nats (w.val.val.take k))
    _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < lane.val.length := by simpa using hi
    simp only [key.read_lane_loop.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨y, hy⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, h1], ?_⟩
    have := lt y (hy ▸ List.getElem_mem _)
    rw [hb, alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, List.getElem_set_self,
      List.take_succ_eq_append_getElem (by omega), nats_append, nats_append, h2, ← hy]
    simp only [nats, List.map_cons, List.map_nil, UScalar.cast_val_eq]
    rw [Nat.mod_eq_of_lt (show y.val < 2 ^ UScalarTy.U32.numBits from this.trans (by decide))]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [key.read_lane_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨x, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [h1]), List.take_of_length_le (by simp [h])] at h2
theorem lt_iff {ty ty' : UScalarTy} {a : List (UScalar ty)} {b : List (UScalar ty')} (h : nats a = nats b) (m : ℕ) :
    (∀ x ∈ a, x.val < m) ↔ ∀ x ∈ b, x.val < m := by
  have (ty) (l : List (UScalar ty)) : (∀ x ∈ l, x.val < m) ↔ ∀ y ∈ nats l, y < m := by simp [nats]
  rw [this, this, h]
theorem read_lane_spec (W : Words64) (b : Slice U8) (a : Usize) (o : U64) (ha : a.val + 3680 ≤ b.val.length) :
    key.read_lane b a o ⦃ l a' o' => l.val.length = 1280 ∧ (∀ y ∈ l.val, y.val < 2 ^ 23) ∧ pack 23 (nats l.val) = part b a.val 3680 ∧
      a'.val = a.val + 3680 ∧ (o'.val = 0 ↔ o.val = 0 ∧ Red l.val) ⦄ := by
  have pl : Array.index_usize profile.PLACES 0#usize = ok 1280#usize := by unfold profile.PLACES; rfl
  have hq : (UScalar.cast .U64 mldsa.ring.Q).val = q := by unfold mldsa.ring.Q; rfl
  simp only [key.read_lane, bind_tc_ok, lift, pl, zeroize.Zeroizing.new]
  step with read_spec W b a 1280#usize 23#usize _ o 3680 (by simp) (by simp) (by simp) ha (by rw [hq]; decide) (by rw [hq]; decide)
    as ⟨w, c', o', k1, k2, k3, k4, k5⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 1280#usize rfl as ⟨z, hz⟩
  step with narrow_spec ⟨w⟩ z (by rw [hz, List.length_replicate]; exact k1.symm) k2 as ⟨l, hl⟩
  have hl : nats l.val = nats w.val := hl
  exact ⟨by rw [← nats_length, hl, nats_length, k1], (lt_iff hl _).2 k2, by rw [hl]; exact k3, k4, by rw [k5, hq, ← lt_iff hl]; rfl⟩
theorem lanes_loop (W : Words64) (n : Usize) (b : Slice U8) (a : Usize) (hn : n.val ≤ 11) (ha : a.val + n.val * 3680 ≤ b.val.length) :
    Share.read_loop0 ⟨0#usize, n⟩ b a 0#u64 (alloc.vec.Vec.new _) ⦃ a' o v => a'.val = a.val + n.val * 3680 ∧ v.val.length = n.val ∧
      (∀ x ∈ v.val, x.val.length = 1280 ∧ ∀ y ∈ x.val, y.val < 2 ^ 23) ∧
      (v.val.flatMap fun x => pack 23 (nats x.val)) = part b a.val (n.val * 3680) ∧ (o.val = 0 ↔ ∀ x ∈ v.val, Red x.val) ⦄ := by
  unfold Share.read_loop0
  have := umax W
  refine index_loop _ (fun k (s : Usize × U64 × alloc.vec.Vec (alloc.vec.Vec U32)) => s.1.val = a.val + k * 3680 ∧ s.2.2.val.length = k ∧
      (∀ x ∈ s.2.2.val, x.val.length = 1280 ∧ ∀ y ∈ x.val, y.val < 2 ^ 23) ∧
      (s.2.2.val.flatMap fun x => pack 23 (nats x.val)) = part b a.val (k * 3680) ∧ (s.2.1.val = 0 ↔ ∀ x ∈ s.2.2.val, Red x.val))
    _ _ _ _ (by simp) (by simp [part]) ?_ ?_
  · rintro i it it' ⟨c, o, v⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [Share.read_loop0.body, e, bind_tc_ok]
    step with read_lane_spec W b c o (by omega) as ⟨l, c', o', k1, k2, k3, k4, k5⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, by dsimp only; omega, by simp [hv, h2], fun x hx => ?_, ?_, ?_⟩
    · rw [hv] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h3 x hx
      · rw [List.eq_of_mem_singleton hx]
        exact ⟨k1, k2⟩
    · dsimp only
      rw [hv, List.flatMap_append, h4, Nat.succ_mul, part_add, ← h1, ← k3]; simp
    · dsimp only
      rw [k5, h5, hv]
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
  · rintro it it' ⟨c, o, v⟩ e h
    simp only [Share.read_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem ring_loop (W : Words64) (p : Profile) (row : Tabled p) (b : Slice U8) (a : Usize) (o : U64)
    (ha : a.val + p.slots.val * planeBytes p ≤ b.val.length) :
    Share.read_loop1 ⟨0#usize, p.slots⟩ b p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards p.levers a o (alloc.vec.Vec.new _)
      ⦃ a' o' v => a'.val = a.val + p.slots.val * planeBytes p ∧ v.val.length = p.slots.val ∧
      (∀ x ∈ v.val, x.val.length = deg p * 2816 ∧ Under (heldBits p) x.val) ∧
      (v.val.flatMap fun x => pack (heldBits p) (nats x.val)) = part b a.val (p.slots.val * planeBytes p) ∧ (o'.val = 0 ↔ o.val = 0) ⦄ := by
  unfold Share.read_loop1
  have := umax W
  obtain ⟨-, -, s9, -, d8, h22⟩ := sizes row
  obtain ⟨-, -, -, small, -, -, held, -⟩ := numbers' W p row
  refine index_loop _ (fun k (s : Usize × U64 × alloc.vec.Vec (alloc.vec.Vec U64)) => s.1.val = a.val + k * planeBytes p ∧
      s.2.2.val.length = k ∧ (∀ x ∈ s.2.2.val, x.val.length = deg p * 2816 ∧ Under (heldBits p) x.val) ∧
      (s.2.2.val.flatMap fun x => pack (heldBits p) (nats x.val)) = part b a.val (k * planeBytes p) ∧ (s.2.1.val = 0 ↔ o.val = 0))
    _ _ _ _ (by simp) (by simp [part]) ?_ ?_
  · rintro i it it' ⟨c, o1, v⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have := Nat.mul_le_mul_right (planeBytes p) (show i.val + 1 ≤ p.slots.val from hi)
    rw [Nat.succ_mul] at this
    have := both_val
    simp only [Share.read_loop1.body, e, bind_tc_ok]
    step with small as ⟨s, hs⟩
    have hm := hs.2.1
    step as ⟨n, hn⟩
    rw [both_val, hm] at hn
    step with held as ⟨w, hw⟩
    step with held as ⟨w', hw'⟩
    step as ⟨t, ht⟩
    have pw : 2 ^ heldBits p ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) h22
    have ht : t.val = 2 ^ heldBits p := by
      rw [ht, hw', Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)]
    have := Nat.two_pow_pos (heldBits p)
    step with read_spec W b c n w t o1 (planeBytes p) (by rw [hn, hw, planeBytes]; ring) (by omega) (by omega) (by omega) (by omega) (by omega)
      as ⟨x, c', o', k1, k2, k3, k4, k5⟩
    step as ⟨v', hv⟩
    rw [hw] at k2 k3
    refine ⟨_, rfl, by dsimp only; rw [Nat.succ_mul]; omega, by simp [hv, h2], fun y hy => ?_, ?_, ?_⟩
    · rw [hv] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact h3 y hy
      · rw [List.eq_of_mem_singleton hy]; exact ⟨k1.trans hn, k2⟩
    · dsimp only
      rw [hv, List.flatMap_append, h4, Nat.succ_mul, part_add, ← h1, ← k3]; simp
    · dsimp only
      rw [k5, h5, ht]; exact and_iff_left k2
  · rintro it it' ⟨c, o, v⟩ e h
    simp only [Share.read_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- Vectors of the right lengths and widths are fixed by their bytes. -/
theorem vectors_inj {p : Profile} {l l' : List (alloc.vec.Vec U32)} {r r' : List (alloc.vec.Vec U64)} {g g' : List U64}
    (a : l.length = storedLanes p ∧ ∀ x ∈ l, x.val.length = 1280 ∧ ∀ y ∈ x.val, y.val < 2 ^ 23)
    (a' : l'.length = storedLanes p ∧ ∀ x ∈ l', x.val.length = 1280 ∧ ∀ y ∈ x.val, y.val < 2 ^ 23)
    (b : r.length = p.slots.val ∧ ∀ x ∈ r, x.val.length = deg p * 2816 ∧ Under (heldBits p) x.val)
    (b' : r'.length = p.slots.val ∧ ∀ x ∈ r', x.val.length = deg p * 2816 ∧ Under (heldBits p) x.val)
    (c : g.length = 128 ∧ ∀ y ∈ g, y.val < 2 ^ 49) (c' : g'.length = 128 ∧ ∀ y ∈ g', y.val < 2 ^ 49)
    (e : (l.flatMap fun v => pack 23 (nats v.val)) ++ (r.flatMap fun v => pack (heldBits p) (nats v.val)) ++ pack 49 (nats g) =
      (l'.flatMap fun v => pack 23 (nats v.val)) ++ (r'.flatMap fun v => pack (heldBits p) (nats v.val)) ++ pack 49 (nats g')) :
    l = l' ∧ r = r' ∧ g = g' := by
  obtain ⟨e, e3⟩ := List.append_inj' e (by rw [pack_length, pack_length, nats_length, nats_length, c.1, c'.1])
  have L {x : alloc.vec.Vec U32} (h : x.val.length = 1280 ∧ ∀ y ∈ x.val, y.val < 2 ^ 23) : (pack 23 (nats x.val)).length = 3680 := by
    rw [pack_length, nats_length, h.1]
  obtain ⟨e1, e2⟩ := List.append_inj e (by rw [flat_length fun x hx => L (a.2 x hx), flat_length fun x hx => L (a'.2 x hx), a.1, a'.1])
  refine ⟨flat_inj (fun _ => L) (fun x y hx hy e => ?_) a.2 a'.2 (a.1.trans a'.1.symm) e1,
    flat_inj (n := planeBytes p) (fun x hx => by rw [pack_length, nats_length, hx.1, plane_eq]) (fun x y hx hy e => ?_) b.2 b'.2
      (b.1.trans b'.1.symm) e2, nats_inj (pack_inj (nats_lt c.2) (nats_lt c'.2) (by simp [c.1, c'.1]) e3)⟩
  · exact alloc.vec.Vec.ext _ _ (nats_inj (pack_inj (nats_lt hx.2) (nats_lt hy.2) (by simp [hx.1, hy.1]) e))
  · exact alloc.vec.Vec.ext _ _ (nats_inj (pack_inj (nats_lt hx.2) (nats_lt hy.2) (by simp [hx.1, hy.1]) e))
theorem wide_of {p : Profile} {l r g} (h : FitVectors p l r g) : (l.length = storedLanes p ∧ ∀ x ∈ l, x.val.length = 1280 ∧ ∀ y ∈ x.val, y.val < 2 ^ 23) ∧
    (g.length = 128 ∧ ∀ y ∈ g, y.val < 2 ^ 49) :=
  ⟨⟨h.lane.1, fun x hx => ⟨(h.lane.2 x hx).1, fun y hy => ((h.lane.2 x hx).2 y hy).trans (by decide)⟩⟩, h.gamma.1,
    fun y hy => (h.gamma.2 y hy).trans P_lt⟩
theorem five {a b c d e a' b' c' d' e' : Bytes} (h : a ++ b ++ c ++ d ++ e = a' ++ b' ++ c' ++ d' ++ e') (ha : a.length = a'.length)
    (hb : b.length = b'.length) (hc : c.length = c'.length) (hd : d.length = d'.length) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  obtain ⟨h, r5⟩ := List.append_inj h (by simp [*])
  obtain ⟨h, r4⟩ := List.append_inj h (by simp [*])
  obtain ⟨h, r3⟩ := List.append_inj h (by simp [*])
  obtain ⟨h, r2⟩ := List.append_inj h ha
  exact ⟨h, r2, r3, r4, r5⟩
theorem cut5 (b : Slice U8) : bytes b.val = part b 0 4645 ++ part b 4645 1 ++ part b 4646 32 ++ part b 4678 64 ++ (bytes b.val).drop 4742 := by
  rw [← part_add, ← part_add b 0 4646 32, ← part_add b 0 4678 64, part, List.drop_zero, List.take_append_drop]
end Keys

theorem share_inj {sh sh' : Share} (h : ShareOn Read sh) (h' : ShareOn Read sh') (e : storedShare sh = storedShare sh') : sh = sh' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := five e (by rw [groupBytes_length h.group, groupBytes_length h'.group]) (by simp) (by simp) (by simp)
  have g := group_inj h.group h'.group e1
  have := (sizes h.group.row.1).1
  have := (sizes h'.group.row.1).1
  have me : sh.me = sh'.me := UScalar.eq_of_val_eq (Store.le_one_inj (by have := h.me; omega) (by have := h'.me; omega) e2)
  have v' := h'.vectors
  rw [vectorBytes, vectorBytes] at e5
  rw [← g] at v' e5
  obtain ⟨a, b, c⟩ := vectors_inj (wide_of h.vectors).1 (wide_of v').1 h.vectors.ring v'.ring (wide_of h.vectors).2 (wide_of v').2 e5
  have := Std.Array.ext _ _ (bytes_injective e3)
  have := Std.Array.ext _ _ (bytes_injective e4)
  have := alloc.vec.Vec.ext _ _ a
  have := alloc.vec.Vec.ext _ _ b
  have := alloc.vec.Vec.ext _ _ c
  cases sh; cases sh'; simp_all
set_option maxHeartbeats 800000 in
@[step] theorem share_decode_spec (W : Words64) (b : Slice U8) : Share.decode b ⦃ r => match r with
    | .Ok sh => ShareOn Read sh ∧ storedShare sh = bytes b.val
    | .Err e => (¬ ∃ sh, ShareOn Read sh ∧ storedShare sh = bytes b.val) ∧
        e = if 4742 ≤ b.val.length ∧ ¬ ∃ p, Read p ∧ profileBytes p = (bytes b.val).take 5 then .Order else .Malformed ⦄ := by
  unfold Share.decode Share.read
  have := umax W
  have := b.property
  step as ⟨n, hn⟩
  step as ⟨n1, hn1⟩
  split
  · have : b.val.length < 4742 := by scalar_tac
    refine (spec_ok _).2 ⟨fun ⟨sh, hs, e⟩ => ?_, by rw [if_neg (by omega)]⟩
    have := congrArg List.length e
    rw [stored_length hs, bytes_length] at this; omega
  have hl : 4742 ≤ b.val.length := by scalar_tac
  have parts {sh : Share} (hs : ShareOn Read sh) (e : storedShare sh = bytes b.val) := five (e.trans (cut5 b))
    (by rw [groupBytes_length hs.group, part_length (by omega)]) (by rw [part_length (by omega)]; simp)
    (by rw [part_length (by omega)]; simp) (by rw [part_length (by omega)]; simp)
  step as ⟨n3, hn3⟩
  step as ⟨s, hs, hs'⟩
  have es : bytes s.val = part b 0 4645 := by simp [hs, hn3, part, bytes_take]
  have ls : s.val.length = 4645 := by rw [← bytes_length, es, part_length (by omega)]
  have e5 : (bytes s.val).take 5 = (bytes b.val).take 5 := by rw [es, part, List.drop_zero, List.take_take]; rfl
  step with group_decode_spec W s as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    exact ⟨fun ⟨sh, h, e⟩ => hr.1 ⟨_, h.group, (parts h e).1.trans es.symm⟩, by rw [hr.2, e5]; simp [ls, hl]⟩
  | Ok g =>
    obtain ⟨hg, eg⟩ := hr
    have yes : ¬ (4742 ≤ b.val.length ∧ ¬ ∃ p, Read p ∧ profileBytes p = (bytes b.val).take 5) := fun c => c.2 ⟨_, hg.row, by
      rw [← e5, ← eg, groupBytes]; simp only [List.append_assoc]; rw [List.take_left' (profileBytes_length _)]⟩
    have same {sh : Share} (h : ShareOn Read sh) (e : storedShare sh = bytes b.val) : sh.group = g :=
      group_inj h.group hg ((parts h e).1.trans (es.symm.trans eg.symm))
    obtain ⟨n25, -, s9, l9, -⟩ := sizes hg.row.1
    have big := vectorSize_le hg.row.1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair]
    step as ⟨n4, hn4⟩
    step as ⟨x, hx⟩
    step as ⟨n6, hn6⟩
    step as ⟨a, ha⟩
    have me : (UScalar.cast .Usize x).val = x.val := by simp
    have ex : le 1 x.val = part b 4645 1 := by
      rw [le_one, part, List.take_one, List.head?_drop, hx]
      simp [bytes, hn4, List.getElem?_eq_getElem (show 4645 < b.val.length by omega)]
    split
    · refine (spec_ok _).2 ⟨fun ⟨sh, h, e⟩ => ?_, by first | rfl | rw [if_neg yes]⟩
      have := h.me
      have := Store.le_one_inj (by have := (sizes h.group.row.1).1; omega) (by scalar_tac) ((parts h e).2.1.trans ex.symm)
      rw [same h e] at *
      scalar_tac
    have lt : x.val < g.profile.n.val := by scalar_tac
    step with vector_bytes_spec W _ hg.row.1 as ⟨m, hm⟩
    step as ⟨m1, hm1⟩
    split
    · refine (spec_ok _).2 ⟨fun ⟨sh, h, e⟩ => ?_, by first | rfl | rw [if_neg yes]⟩
      have := congrArg List.length e
      rw [stored_length h, same h e, bytes_length] at this
      scalar_tac
    have len : b.val.length = 4742 + vectorSize g.profile := by scalar_tac
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    step as ⟨i12, h12⟩
    step as ⟨i13, h13⟩
    step as ⟨s2, h2, h2'⟩
    step as ⟨s3, h3⟩
    step as ⟨i14, h14⟩
    step as ⟨i15, h15⟩
    step as ⟨i16, h16⟩
    step as ⟨i17, h17⟩
    step as ⟨s5, h5, h5'⟩
    step as ⟨s6, h6⟩
    step with stored_lanes_on hg.row.1 as ⟨k, hk⟩
    unfold vectorSize at len big
    step with lanes_loop W k b a (by omega) (by rw [hk]; omega) as ⟨a1, o1, v, k1, k2, k3, k4, k5⟩
    rw [hk] at k1 k2 k4
    step with ring_loop W _ hg.row.1 b a1 o1 (by omega) as ⟨a2, o2, v1, j1, j2, j3, j4, j5⟩
    step with large_P as ⟨pp, hp⟩
    have := P_lt
    step with read_spec W b a2 profile.GAMMA 49#usize pp o2 784 (by simp [gamma_val]) (by simp [gamma_val]) (by simp) (by omega)
      (by rw [hp]; decide) (by omega) as ⟨v2, a3, o3, i1, i2, i3, i4, i5⟩
    rw [gamma_val] at i1
    have all : (v.val.flatMap fun x => pack 23 (nats x.val)) ++ (v1.val.flatMap fun x => pack (heldBits g.profile) (nats x.val)) ++
        pack 49 (nats v2.val) = (bytes b.val).drop 4742 := by
      rw [k4, j4, show pack 49 (nats v2.val) = _ from i3, j1, k1, ← part_add, Nat.add_assoc, ← part_add, part,
        show a.val = 4742 by omega, List.take_of_length_le (by simp; omega)]
    simp only [ct.open, bind_tc_ok]
    split
    · rename_i c
      refine (spec_ok _).2 ⟨fun ⟨sh, h, e⟩ => ?_, by first | rfl | rw [if_neg yes]⟩
      have fit := h.vectors
      have e5 := (parts h e).2.2.2.2.trans all.symm
      rw [vectorBytes] at e5
      rw [same h e] at fit e5
      obtain ⟨c1, -, c3⟩ := vectors_inj (wide_of fit).1 ⟨k2, k3⟩ fit.ring ⟨j2, j3⟩ (wide_of fit).2 ⟨i1, i2⟩ e5
      have : o3.val = 0 := i5.2 ⟨j5.2 (k5.2 fun y hy => (fit.lane.2 y (c1 ▸ hy)).2), fun y hy => hp ▸ fit.gamma.2 y (c3 ▸ hy)⟩
      exact absurd this (by simpa [UScalar.eq_equiv] using c)
    · rename_i c
      have z : o3.val = 0 := by simpa [UScalar.eq_equiv] using c
      obtain ⟨z1, z2⟩ := i5.1 z
      refine (spec_ok _).2 ⟨⟨hg, me ▸ lt, ⟨k2, fun y hy => ⟨(k3 y hy).1, k5.1 (j5.1 z1) y hy⟩⟩, ⟨j2, j3⟩, i1, fun y hy => hp ▸ z2 y hy⟩, ?_⟩
      rw [cut5 b, storedShare, vectorBytes]
      dsimp only
      rw [all, eg, es, me, ex, h3, h6, Array.from_slice_val _ _ (by simp only [Slice.length] at h2'; simp; omega),
        Array.from_slice_val _ _ (by simp only [Slice.length] at h5'; simp; omega), h2, h5, List.slice, List.slice, bytes_take, bytes_take,
        bytes_drop, bytes_drop, show i11.val = 4646 by omega, show i13.val = 4678 by omega, show i15.val = 4678 by omega,
        show i17.val = 4742 by omega]
      rfl

end Refine.Frazil.Proof
