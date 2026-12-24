import Refine.OutsideTables.Proof.Keys.Write
import Refine.SeedEngine.Proof.Terms.Pieces
/-! # A share from its stored form -/
noncomputable section
namespace Refine.OutsideTables.Proof.Keys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.key (Record Share Keygen Host)
open seed_engine.keys (Keys Terms)
open Refine.Frazil (GroupOn Read ShareOn Listed Seeded Serves Sized groupBytes deg heldBits)
open Refine.Frazil.Proof (group_decode_spec group_encode_on group_inj group_bytes_spec groupBytes_length)
open Refine.Frazil.Proof.Keys (full_slice)
open Refine.SeedEngine.Large (P)
open Refine.OutsideTables.Proof.Pairs (array_inj)
open Refine.Frazil.Proof.Keys (planeBytes plane_eq pack_length nats_lt P_lt gamma_val both_val flat_length part_length part_add split_pack
  split_length split_lt number_pack ofDigits_split or_zero read_loop_spec narrow_spec large_P nats_inj lt_iff)
set_option linter.unusedSimpArgs false

abbrev piece' := Frazil.Proof.Keys.part
/-- The bytes hold c values of w bits under m and no fill bit. -/
def Packed (w c m : ℕ) (x : Bytes) : Prop := number x < 2 ^ (w * c) ∧ ∀ y ∈ split w c (number x), y < m
theorem packed_pack {w c m : ℕ} {l : List ℕ} (hc : l.length = c) (hm : m ≤ 2 ^ w) (h : ∀ y ∈ l, y < m) : Packed w c m (pack w l) ∧ split w c (number (pack w l)) = l := by
  have h' : ∀ y ∈ l, y < 2 ^ w := fun y hy => (h y hy).trans_le hm
  subst hc
  exact ⟨⟨number_pack h' ▸ Put.ofDigits_lt h', by rwa [split_pack h']⟩, split_pack h'⟩
theorem Packed.pack {w c m : ℕ} {x : Bytes} (h : Packed w c m x) (hl : x.length = (c * w + 7) / 8) : pack w (split w c (number x)) = x := by
  rw [SeedEngine.pack, ofDigits_split _ _ h.1, split_length, ← hl, Frazil.Proof.Keys.le_number]
theorem fill_iff (x : Bytes) (a : Fin 256) {N : ℕ} (h1 : 8 * x.length ≤ N) : number (x ++ [a]) < 2 ^ N ↔ a.val >>> (N - 8 * x.length) = 0 := by
  have lt : number x < 2 ^ (8 * x.length) := by rw [pow_mul]; exact number_lt x
  rw [Rows.number_concat, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _), show N = N - 8 * x.length + 8 * x.length by omega, pow_add,
    Nat.add_sub_cancel]
  generalize 2 ^ (8 * x.length) = B at *
  generalize 2 ^ (N - 8 * x.length) = A at *
  constructor
  · intro h; by_contra c
    have := Nat.mul_le_mul_right B (not_lt.1 c); omega
  · intro h
    have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega
theorem read_spec (W : Words64) (b : Slice U8) (a count bits : Usize) (bound o : U64) (len : ℕ) (hl : len = (count.val * bits.val + 7) / 8) (h0 : 0 < len)
    (hc : count.val < 2 ^ 20) (hb : bits.val ≤ 56) (ha : a.val + len ≤ b.val.length) (h1 : 1 ≤ bound.val) (h2 : bound.val ≤ 2 ^ 62) :
    key.read b a count bits bound o ⦃ v a' o' => nats v.val = split bits.val count.val (number (piece' b a.val len)) ∧ a'.val = a.val + len ∧
      (o'.val = 0 ↔ o.val = 0 ∧ Packed bits.val count.val bound.val (piece' b a.val len)) ⦄ := by
  unfold key.read
  have := b.property; have := umax W
  have big : count.val * bits.val ≤ 2 ^ 20 * 56 := Nat.mul_le_mul hc.le hb
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 count rfl as ⟨z, hz⟩
  step with Wide.bytes_spec W count bits (by omega) hb as ⟨n, hn⟩
  have hn : n.val = len := by omega
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step as ⟨i, hi⟩
  step as ⟨s, hs, hs'⟩
  have lz : z.slice.val.length = count.val := by show z.val.length = _; simp [hz]
  have es : bytes s.val = piece' b a.val len := by rw [hs, List.slice, bytes_take, bytes_drop, piece', Frazil.Proof.Keys.part, hi, hn, Nat.add_sub_cancel_left]
  step with Pads.wide_run W z.slice s bits true hb (by rw [← bytes_length, es, part_length ha, lz]; omega) as ⟨y, hy⟩
  have hy : nats y.val = split bits.val count.val (number (piece' b a.val len)) := by
    rw [hy, lz, es, show nats z.slice.val = List.replicate count.val 0 by show nats z.val = _; simp [hz, nats]]
    refine List.ext_getElem (by simp [moved, split_length]) fun j h h' => ?_
    have := (split_lt _ _ _ _ (List.getElem_mem h')).trans_le (Nat.pow_le_pow_right (by norm_num) (hb.trans (by norm_num : 56 ≤ 64)))
    simp [moved, Nat.mod_eq_of_lt (by simpa using this)]
  have ly : y.val.length = count.val := by rw [← nats_length, hy, split_length]
  have lt : ∀ x ∈ y.val, x.val < 2 ^ bits.val := fun x hx => split_lt _ count.val _ x.val (by rw [← hy]; exact List.mem_map_of_mem hx)
  refine spec_bind (show key.read_loop _ _ _ _ ⦃ _ ⦄ from read_loop_spec count bound o ⟨y⟩ ly h1 h2 fun x hx =>
    (lt x hx).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) fun o' ho => ?_
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨c, hc'⟩
  step as ⟨m, hm⟩
  step as ⟨m1, hm1⟩
  step as ⟨m2, hm2⟩
  step as ⟨m3, hm3⟩
  step as ⟨t, ht⟩
  step as ⟨a', ha'⟩
  refine ⟨hy, by omega, ?_⟩
  have cut : piece' b a.val len = piece' b a.val (len - 1) ++ [byte c] := by
    conv_lhs => rw [show len = len - 1 + 1 by omega, piece', part_add]
    congr 1
    rw [Frazil.Proof.Keys.part, List.drop_eq_getElem_cons (by simp; omega), hc']
    simp [bytes, hk, hj, hn, show a.val + len - 1 = a.val + (len - 1) by omega]
  have lp : (piece' b a.val (len - 1)).length = len - 1 := part_length (by omega)
  rw [or_zero, ho, Packed, ← hy, and_assoc, and_comm (b := t.val = 0), cut, fill_iff _ _ (by rw [lp, Nat.mul_comm bits.val]; omega), lp, ht,
    show m3.val = bits.val * count.val - 8 * (len - 1) by rw [Nat.mul_comm bits.val]; omega]
  simp [nats]
/-- The bytes of one slot are well formed. -/
def GoodSlot (p : Profile) (b : Slice U8) (a : ℕ) : Prop :=
  Packed (heldBits p.inner) (deg p.inner * 2816) (2 ^ heldBits p.inner) (piece' b a (planeBytes p.inner)) ∧ Packed 49 4 P (piece' b (a + planeBytes p.inner) 25)
theorem slots_loop (W : Words64) {p} (row : Row p) (b : Slice U8) (n a : Usize) (o : U64) (ring : alloc.vec.Vec (alloc.vec.Vec U64)) (locks : alloc.vec.Vec forms.Both)
    (hn : n.val = slots p) (hr : ring.val = []) (hk : locks.val = []) (ha : a.val + slots p * (planeBytes p.inner + 57) ≤ b.val.length) :
    Share.decode_loop1 ⟨0#usize, n⟩ p b ring locks a o ⦃ p' r l o' => p' = p ∧ r.val.length = slots p ∧ l.val.length = slots p ∧
      (o'.val = 0 ↔ o.val = 0 ∧ ∀ s < slots p, GoodSlot p b (a.val + (planeBytes p.inner + 57) * s)) ∧
      (o'.val = 0 → (∀ v ∈ r.val, Sized (deg p.inner * 2816) (2 ^ heldBits p.inner) v.val) ∧ (∀ x ∈ l.val, Has (4, 1) x (vals x)) ∧
        (r.val.zip l.val).flatMap (slotBytes p) = piece' b a.val ((planeBytes p.inner + 57) * slots p)) ⦄ := by
  have := umax W; have z := size_le row; have := sizes row; have := b.property
  have d2 := row.base.1.toTabled.deg_le
  have h17 := Frazil.Proof.heldBits_le p.inner; have r17 := Frazil.Proof.ringBits_le p.inner
  have pos : 0 < planeBytes p.inner := Nat.mul_pos (by omega) (by omega)
  unfold Share.decode_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec U64) × alloc.vec.Vec forms.Both × Usize × U64) =>
      s.1.val.length = k ∧ s.2.1.val.length = k ∧ s.2.2.1.val = a.val + (planeBytes p.inner + 57) * k ∧
      (s.2.2.2.val = 0 ↔ o.val = 0 ∧ ∀ t < k, GoodSlot p b (a.val + (planeBytes p.inner + 57) * t)) ∧
      (s.2.2.2.val = 0 → (∀ v ∈ s.1.val, Sized (deg p.inner * 2816) (2 ^ heldBits p.inner) v.val) ∧ (∀ x ∈ s.2.1.val, Has (4, 1) x (vals x)) ∧
        (s.1.val.zip s.2.1.val).flatMap (slotBytes p) = piece' b a.val ((planeBytes p.inner + 57) * k)))
    _ _ _ _ (by simp) (by simp [hr, hk, Frazil.Proof.Keys.part]) ?_ ?_
  · rintro i it it' ⟨r, l, c, o1⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have room := Nat.mul_le_mul_right (planeBytes p.inner + 57) (show i.val + 1 ≤ slots p by omega)
    rw [Nat.succ_mul, Nat.mul_comm i.val] at room
    have := both_val
    simp only [Share.decode_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step with Frazil.Proof.small_on row.base.1.toTabled as ⟨s, hs⟩
    have hm := hs.2.1
    step as ⟨m, hm'⟩
    rw [both_val, hm] at hm'
    step with Frazil.Proof.held_on row.base.1.toTabled as ⟨w, hw⟩
    step as ⟨t, ht⟩
    have pw : 2 ^ heldBits p.inner ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) z.2.2.2
    have ht : t.val = 2 ^ heldBits p.inner := by
      rw [ht, hw, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)]
    have := Nat.two_pow_pos (heldBits p.inner)
    step with read_spec W b c m w t o1 (planeBytes p.inner) (by rw [hm', hw, plane_eq]) pos (by omega) (by omega) (by omega) (by omega) (by omega)
      as ⟨x, c1, o2, k1, k2, k3⟩
    rw [hw, hm'] at k1 k3
    step as ⟨r', hr'⟩
    step with large_P as ⟨pp, hp⟩
    have := P_lt
    step with read_spec W b c1 4#usize 49#usize pp o2 25 rfl (by omega) (by simp) (by simp) (by omega) (by rw [hp]; decide) (by omega)
      as ⟨y, c2, o3, j1, j2, j3⟩
    step as ⟨d, hd⟩
    step as ⟨u, hu, lu⟩
    step as ⟨κ, hκ⟩
    simp only [lift, bind_tc_ok]
    step as ⟨l', hl'⟩
    step as ⟨c3, hc3⟩
    rw [ht, h3] at k3
    rw [hp, k3, k2, h3] at j3
    refine ⟨_, rfl, by simp [hr', h1], by simp [hl', h2], by dsimp only; rw [Nat.mul_succ]; omega, ?_, fun g => ?_⟩
    · dsimp only
      rw [j3, h4, Nat.forall_lt_succ_right, GoodSlot]; simp only [and_assoc]
    · obtain ⟨⟨g1, g2⟩, g3⟩ := j3.1 g
      obtain ⟨q1, q2, q3⟩ := h5 g1
      rw [h3] at k1
      rw [k2, h3] at j1
      have sx : Sized (deg p.inner * 2816) (2 ^ heldBits p.inner) x.val := ⟨by rw [← nats_length, k1, split_length], fun v hv => g2.2 _ (k1 ▸ List.mem_map_of_mem hv)⟩
      have ly : y.val.length = 4 := by rw [← nats_length, j1, split_length]
      have hy : Has (4, 1) ⟨y, alloc.slice.Slice.into_vec (Array.make 1#usize [κ]).to_slice⟩ (vals ⟨y, alloc.slice.Slice.into_vec (Array.make 1#usize [κ]).to_slice⟩) :=
        ⟨ly ▸ holds_self fun v hv => g3.2 _ (j1 ▸ List.mem_map_of_mem hv), rfl⟩
      obtain ⟨κ', e1, e2⟩ := lock_bytes hy
      obtain rfl : κ = κ' := (List.cons.inj e1).1
      dsimp only
      refine ⟨by rw [hr']; exact List.forall_mem_append.2 ⟨q1, by simpa using sx⟩, by rw [hl']; exact List.forall_mem_append.2 ⟨q2, by simpa using hy⟩, ?_⟩
      have eu : (bytes u.val).take 32 = piece' b c2.val 32 := by
        rw [hu, Setup.bytes_slice, hd, Nat.add_sub_cancel_left, List.take_take, min_self]; rfl
      rw [hr', hl', List.zip_append (h1.trans h2.symm), List.flatMap_append, q3, List.zip_cons_cons, List.zip_nil_right, List.flatMap_singleton, slotBytes, e2]
      dsimp only
      rw [k1, j1, g2.pack (by rw [part_length (by omega), plane_eq]), g3.pack (part_length (by omega)), hκ, eu, SeedEngine.Batch.Proof.Terms.kBytes_kOf (part_length (by omega)),
        Nat.mul_succ, piece', part_add, show planeBytes p.inner + 57 = planeBytes p.inner + (25 + 32) from rfl, part_add, part_add, j2, k2, h3]
  · rintro it it' ⟨r, l, c, o1⟩ e ⟨h1, h2, -, h4, h5⟩
    simp only [Share.decode_loop1.body, e, bind_tc_ok]
    rw [hn] at h1 h2 h4 h5
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h2, h4, h5⟩

end Refine.OutsideTables.Proof.Keys
