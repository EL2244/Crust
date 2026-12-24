import Refine.OutsideTables.Proof.Keys.Read
/-! # The stored form fixes a share, and decode reads it -/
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
open Refine.Frazil.Proof.Keys (planeBytes plane_eq pack_length pack_inj nats_lt P_lt gamma_val both_val flat_length flat_inj part_length part_add
  split_length narrow_spec large_P nats_inj lt_iff split_lt)
set_option linter.unusedSimpArgs false

theorem slot_inj {p : Profile} {x y : alloc.vec.Vec U64 × forms.Both} (hx : Sized (deg p.inner * 2816) (2 ^ heldBits p.inner) x.1.val ∧ Has (4, 1) x.2 (vals x.2))
    (hy : Sized (deg p.inner * 2816) (2 ^ heldBits p.inner) y.1.val ∧ Has (4, 1) y.2 (vals y.2)) (e : slotBytes p x = slotBytes p y) : x = y := by
  obtain ⟨k, e1, e2⟩ := lock_bytes hx.2
  obtain ⟨k', e1', e2'⟩ := lock_bytes hy.2
  rw [slotBytes, slotBytes, e2, e2'] at e
  obtain ⟨a, e⟩ := List.append_inj e (by rw [pack_length, pack_length, nats_length, nats_length, hx.1.1, hy.1.1])
  obtain ⟨b, c⟩ := List.append_inj' e (by rw [kLen, kLen])
  have a := nats_inj (pack_inj (nats_lt hx.1.2) (nats_lt hy.1.2) (by simp [hx.1.1, hy.1.1]) a)
  have b := nats_inj (pack_inj (nats_lt fun v hv => (Has.red hx.2 v hv).trans P_lt) (nats_lt fun v hv => (Has.red hy.2 v hv).trans P_lt)
    (by simp [(Has.lens hx.2).1, (Has.lens hy.2).1]) b)
  have c : k = k' := elK_inj (by rw [← SeedEngine.Batch.Proof.Terms.kOf_kBytes (elK k), c, SeedEngine.Batch.Proof.Terms.kOf_kBytes])
  obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, y2, y3⟩ := y
  rw [alloc.vec.Vec.ext x1 y1 a, alloc.vec.Vec.ext x2 y2 b, alloc.vec.Vec.ext x3 y3 (e1.trans (c ▸ e1'.symm))]
theorem share_inj {sh sh' : Share} (h : FitShare sh) (h' : FitShare sh') (ep : sh.record.profile = sh'.record.profile) (e : storedShare sh = storedShare sh') :
    sh = sh' := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Frazil.Proof.Keys.six e (by rw [groupBytes_length h.record.group.1, groupBytes_length h'.record.group.1])
    (by simp) (by simp) (by simp) (by simp)
  have r : sh.record = sh'.record := records_ext ⟨h.record, ep, e3, e1⟩ ⟨h'.record, rfl, rfl, rfl⟩
  have := sizes h.record.row; have := sizes h'.record.row
  have me : sh.me = sh'.me := UScalar.eq_of_val_eq (Rows.le_inj (by have := h.me; omega) (by have := h'.me; omega) e2)
  have v := vecs h; have v' := vecs h'
  rw [vectorBytes, vectorBytes] at e6
  rw [← r] at v' e6
  obtain ⟨e6, c⟩ := List.append_inj e6 (by simp [pack_length, v.key.1.1, v.key.2.1, v'.key.1.1, v'.key.2.1])
  obtain ⟨a, b⟩ := List.append_inj e6 (by simp [pack_length, v.key.1.1, v'.key.1.1])
  have a := nats_inj (pack_inj (nats_lt fun x hx => (v.key.1.2 x hx).trans (by decide)) (nats_lt fun x hx => (v'.key.1.2 x hx).trans (by decide))
    (by simp [v.key.1.1, v'.key.1.1]) a)
  have b := nats_inj (pack_inj (nats_lt fun x hx => (v.key.2.2 x hx).trans P_lt) (nats_lt fun x hx => (v'.key.2.2 x hx).trans P_lt)
    (by simp [v.key.2.1, v'.key.2.1]) b)
  have c := flat_inj (f := slotBytes sh.record.profile) (fun _ hx => slot_length hx.1.1) (fun _ _ => slot_inj)
    (fun x hx => ⟨v.ring.2 _ (List.of_mem_zip hx).1, v.locks.2 _ (List.of_mem_zip hx).2⟩)
    (fun x hx => ⟨v'.ring.2 _ (List.of_mem_zip hx).1, v'.locks.2 _ (List.of_mem_zip hx).2⟩) (by simp [v.ring.1, v.locks.1, v'.ring.1, v'.locks.1]) c
  have c1 := congrArg (List.map Prod.fst) c
  have c2 := congrArg (List.map Prod.snd) c
  rw [List.map_fst_zip (by rw [v.ring.1, v.locks.1]), List.map_fst_zip (by rw [v'.ring.1, v'.locks.1])] at c1
  rw [List.map_snd_zip (by rw [v.ring.1, v.locks.1]), List.map_snd_zip (by rw [v'.ring.1, v'.locks.1])] at c2
  have := array_inj e4; have := array_inj e5
  have := alloc.vec.Vec.ext _ _ a; have := alloc.vec.Vec.ext _ _ b; have := alloc.vec.Vec.ext _ _ c1; have := alloc.vec.Vec.ext _ _ c2
  cases sh; cases sh'
  simp only [Share.mk.injEq] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
theorem piece_of {b : Slice U8} {a n : ℕ} {x y : Bytes} (e : (bytes b.val).drop a = x ++ y) (l : x.length = n) :
    piece' b a n = x ∧ (bytes b.val).drop (a + n) = y := by
  rw [piece', Frazil.Proof.Keys.part, ← List.drop_drop, e]
  exact ⟨List.take_left' l, List.drop_left' l⟩
theorem cut6 (b : Slice U8) : bytes b.val = piece' b 0 4645 ++ piece' b 4645 1 ++ piece' b 4646 64 ++ piece' b 4710 32 ++ piece' b 4742 64 ++ (bytes b.val).drop 4806 := by
  rw [piece', ← part_add, ← part_add b 0 4646 64, ← part_add b 0 4710 32, ← part_add b 0 4742 64, Frazil.Proof.Keys.part, List.drop_zero,
    List.take_append_drop]
/-- The vectors of a stored share are well formed. -/
theorem stored_good {sh : Share} (h : FitShare sh) {b : Slice U8} (e : vectorBytes sh = (bytes b.val).drop 4806) : let p := sh.record.profile
    Packed 23 1280 q (piece' b 4806 3680) ∧ Packed 49 128 P (piece' b 8486 784) ∧ ∀ s < slots p, GoodSlot p b (9270 + (planeBytes p.inner + 57) * s) := by
  intro p
  have v := vecs h
  rw [vectorBytes, List.append_assoc] at e
  obtain ⟨a1, e⟩ := piece_of e.symm (n := 3680) (by rw [pack_length, nats_length, v.key.1.1])
  obtain ⟨a2, e⟩ := piece_of e (n := 784) (by rw [pack_length, nats_length, v.key.2.1])
  refine ⟨a1 ▸ (packed_pack (by simp [v.key.1.1]) (by decide) (nats_lt v.key.1.2)).1, a2 ▸ (packed_pack (by simp [v.key.2.1]) P_lt.le (nats_lt v.key.2.2)).1,
    fun s hs => ?_⟩
  have lz : s < (sh.ring.val.zip sh.locks.val).length := by simpa [v.ring.1, v.locks.1] using hs
  have mem : (sh.ring.val.zip sh.locks.val)[s].1 ∈ sh.ring.val ∧ (sh.ring.val.zip sh.locks.val)[s].2 ∈ sh.locks.val := List.of_mem_zip (List.getElem_mem lz)
  have one := Setup.flatMap_piece (slotBytes p) (planeBytes p.inner + 57) _ (fun x hx => slot_length (v.ring.2 _ (List.of_mem_zip hx).1).1) s lz
  generalize (sh.ring.val.zip sh.locks.val)[s] = x at one mem
  obtain ⟨k, -, e2⟩ := lock_bytes (v.locks.2 _ mem.2)
  erw [← e, List.drop_drop] at one
  have cut := (List.take_append_drop (planeBytes p.inner + 57) ((bytes b.val).drop (9270 + (planeBytes p.inner + 57) * s))).symm
  rw [one, slotBytes, e2, List.append_assoc, List.append_assoc] at cut
  obtain ⟨b1, cut⟩ := piece_of cut (n := planeBytes p.inner) (by rw [pack_length, nats_length, (v.ring.2 _ mem.1).1, plane_eq])
  obtain ⟨b2, -⟩ := piece_of cut (n := 25) (by rw [pack_length, nats_length, (Has.lens (v.locks.2 _ mem.2)).1]; rfl)
  exact ⟨b1 ▸ (packed_pack ((nats_length _).trans (v.ring.2 _ mem.1).1) le_rfl (nats_lt (v.ring.2 _ mem.1).2)).1,
    b2 ▸ (packed_pack (by simp [(Has.lens (v.locks.2 _ mem.2)).1]) P_lt.le (nats_lt (Has.red (v.locks.2 _ mem.2)))).1⟩
theorem narrow (w : zeroize.Zeroizing (alloc.vec.Vec U64)) (lane : alloc.vec.Vec U32) (n : Usize) (h : lane.val.length = n.val) (h' : w.val.val.length = n.val)
    (lt : ∀ x ∈ w.val.val, x.val < 2 ^ 23) : Share.decode_loop0 ⟨0#usize, n⟩ lane w ⦃ r => nats r.val = nats w.val.val ⦄ := by
  obtain rfl : lane.len = n := UScalar.eq_of_val_eq (by simpa using h)
  exact narrow_spec w lane (h.trans h'.symm) lt
theorem parts {sh : Share} {b : Slice U8} (hs : FitShare sh) (e : storedShare sh = bytes b.val) : groupBytes sh.record.group = piece' b 0 4645 ∧
    le 1 sh.me.val = piece' b 4645 1 ∧ bytes sh.record.tie.val = piece' b 4646 64 ∧ vectorBytes sh = (bytes b.val).drop 4806 := by
  have l := congrArg List.length e
  rw [stored_length hs, bytes_length] at l
  have := Frazil.Proof.Keys.six (e.trans (cut6 b))
    (by rw [groupBytes_length hs.record.group.1, part_length (by omega)]) (by rw [part_length (by omega)]; simp)
    (by rw [part_length (by omega)]; simp) (by rw [part_length (by omega)]; simp) (by rw [part_length (by omega)]; simp)
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.2.2⟩
/-- What decode gives. -/
def Decoded (p : Profile) (b : Bytes) : core.result.Result Share Abort → Prop
  | .Ok sh => FitShare sh ∧ sh.record.profile = p ∧ storedShare sh = b
  | .Err e => (¬ ∃ sh, FitShare sh ∧ sh.record.profile = p ∧ storedShare sh = b) ∧ e = if ¬ Row p ∨
      b.length = 9270 + slots p * (deg p.inner * 352 * heldBits p.inner + 57) ∧
        claimed p ((b.drop 4646).take 64) (b.take 4645) = .error .Order then .Order else .Malformed
theorem malformed {p} {b : Slice U8} {r} (row : Row p) (e : claimed p (piece' b 4646 64) (piece' b 0 4645) = .ok r)
    (c : ∀ sh, FitShare sh → sh.record.profile = p → storedShare sh = bytes b.val → False) :
    (ok (.Err .Malformed) : Result (core.result.Result Share Abort)) ⦃ Decoded p (bytes b.val) ⦄ :=
  (spec_ok _).2 ⟨fun ⟨sh, h, e1, e2⟩ => c sh h e1 e2, (if_neg (not_or.2 ⟨fun c => c row, fun c => nomatch (e.symm.trans c.2 : _ = Except.error Abort.Order)⟩)).symm⟩
theorem refused {p} {b : Slice U8} {a} (row : Row p) (len : b.val.length = 9270 + slots p * (planeBytes p.inner + 57))
    (e : claimed p (piece' b 4646 64) (piece' b 0 4645) = .error a) : Decoded p (bytes b.val) (.Err a) := by
  refine ⟨fun ⟨sh, h, e1, e2⟩ => (claimed_err e).1 ⟨_, h.record, e1, (parts h e2).2.2.1, (parts h e2).1⟩, ?_⟩
  rcases (claimed_err e).2 with rfl | rfl
  · exact (if_pos (.inr ⟨by rw [bytes_length, len]; rfl, e⟩)).symm
  · exact (if_neg (not_or.2 ⟨fun c => c row, fun c => nomatch (e.symm.trans c.2 : _ = Except.error Abort.Order)⟩)).symm
attribute [local irreducible] split SeedEngine.pack Frazil.Proof.Keys.part
set_option maxHeartbeats 800000 in
theorem share_decode_spec (W : Words64) (p) (b : Slice U8) : Share.decode p b ⦃ Decoded p (bytes b.val) ⦄ := by
  have := umax W; have := b.property
  unfold Share.decode
  step with valid_spec W as ⟨v, hv⟩
  split
  swap; · exact (spec_ok _).2 ⟨fun ⟨sh, h, e, _⟩ => ‹¬ _› (hv.2 (e ▸ h.record.row)), (if_pos (.inl (mt hv.2 ‹_›))).symm⟩
  have row := hv.1 ‹_›
  have m25 : p.m.val ≤ 25 := (sizes row).2.2.2.1
  step with stored_bytes_spec W row as ⟨n, hn⟩
  unfold vectorSize at hn
  split
  · refine (spec_ok _).2 ⟨fun ⟨sh, h, e1, e⟩ => ?_, (if_neg (not_or.2 ⟨fun c => c row, fun c => ?_⟩)).symm⟩
    · have := congrArg List.length e
      rw [stored_length h, e1, vectorSize, bytes_length] at this; scalar_tac
    · have := c.1
      rw [bytes_length, ← planeBytes] at this; scalar_tac
  have len : b.val.length = 9270 + slots p * (planeBytes p.inner + 57) := by scalar_tac
  obtain ⟨N, eN⟩ : ∃ N, N = slots p * (planeBytes p.inner + 57) := ⟨_, rfl⟩
  have len' := len
  rw [← eN] at len'
  replace eN : id (N = _) := eN
  replace len : id (_ = _) := len
  clear hn hv
  step as ⟨n2, hn2⟩
  step as ⟨x, hx⟩
  simp only [ct.open, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  have me : (UScalar.cast .Usize x).val = x.val := by simp
  have ex : le 1 x.val = piece' b 4645 1 := by
    rw [le_one, piece', Frazil.Proof.Keys.part, List.take_one, List.head?_drop, hx]
    simp [bytes, hn2, List.getElem?_eq_getElem (show 4645 < b.val.length by omega)]
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨s1, hs1, l1⟩
  step as ⟨s2, hs2⟩
  step as ⟨i9, h9⟩
  step as ⟨s3, hs3, l3⟩
  step with claim_spec W as ⟨y, hy⟩
  have et : bytes ((Array.repeat 64#usize 0#u8).from_slice s2).val = piece' b 4646 64 := by
    rw [Setup.filled _ _ (by scalar_tac), hs2, hs1, Setup.bytes_slice, h8, h7, h6, h5, piece', Frazil.Proof.Keys.part]
  have eg : bytes s3.val = piece' b 0 4645 := by rw [hs3, Setup.bytes_slice, h9, piece', Frazil.Proof.Keys.part]
  rw [et, eg] at hy
  generalize e : claimed p _ _ = w at hy
  rcases y with r | a <;> rcases w with a' | r' <;> cases hy
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    exact refused row len e
  have R := claimed_ok e
  have bad := malformed row e
  clear et eg hs1 hs2 hs3 l1 l3 h5 h6 h7 h8 h9 hx
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 1280#usize rfl as ⟨z0, hz0, lz0⟩
  step with slots_spec W row as ⟨k1, hk1⟩
  step with slots_spec W row as ⟨k2, hk2⟩
  step with head_spec as ⟨a, ha⟩
  step as ⟨i12, h12⟩
  step as ⟨i13, h13⟩
  step as ⟨s5, hs5, l5⟩
  step as ⟨s6, hs6⟩
  step as ⟨i14, h14⟩
  step as ⟨s8, hs8, l8⟩
  step as ⟨s9, hs9⟩
  have hq : (UScalar.cast .U64 mldsa.ring.Q).val = q := by unfold mldsa.ring.Q; rfl
  step with read_spec W b a 1280#usize 23#usize _ 0#u64 3680 rfl (by omega) (by simp) (by simp) (by omega) (by rw [hq]; decide) (by rw [hq]; decide)
    as ⟨u, a1, o1, u1, u2, u3⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  have lu : u.val.length = 1280 := by rw [← nats_length, u1, split_length]
  refine spec_bind (narrow ⟨u⟩ z0 1280#usize lz0 lu fun y hy => split_lt 23 1280 _ y.val (by rw [← u1]; exact List.mem_map_of_mem hy)) fun t ht => ?_
  have ht : nats t.val = nats u.val := ht
  step with large_P as ⟨pp, hp⟩
  have := P_lt
  step with read_spec W b a1 frazil.profile.GAMMA 49#usize pp o1 784 (by rw [gamma_val]; rfl) (by omega) (by simp [gamma_val]) (by simp) (by omega)
    (by rw [hp]; decide) (by omega) as ⟨g, a2, o2, g1, g2, g3⟩
  step with slots_spec W row as ⟨k3, hk3⟩
  step with slots_loop W row b k3 a2 o2 _ _ hk3 (with_capacity_val k1) (with_capacity_val k2) (by rw [← show N = _ from eN]; omega) as ⟨p', ring, locks, o3, j0, j1, j2, j3, j4⟩
  subst j0
  rw [ha, hq] at u3; rw [ha] at u1
  rw [u2, ha, hp, gamma_val] at g3; rw [u2, ha, gamma_val] at g1
  rw [g2, u2, ha] at j3 j4
  split
  swap
  · refine bad fun sh h e1 e2 => ‹¬ _› (decide_eq_true (UScalar.eq_of_val_eq ?_))
    have := stored_good h (parts h e2).2.2.2
    rw [e1] at this
    exact j3.2 ⟨g3.2 ⟨u3.2 ⟨trivial, this.1⟩, this.2.1⟩, this.2.2⟩
  have zero : o3.val = 0 := by rw [show o3 = 0#u64 from of_decide_eq_true ‹_›]; rfl
  split
  swap
  · refine bad fun sh h e1 e2 => ?_
    have := h.me
    have := Rows.le_inj (n := 1) (by rw [e1] at this; omega) x.hBounds ((parts h e2).2.1.trans ex.symm)
    rw [e1] at *
    scalar_tac
  obtain ⟨q1, q2, q3⟩ := j4 zero
  obtain ⟨q4, q5⟩ := g3.1 (j3.1 zero).1
  have q6 := (u3.1 q4).2
  have P' := R.2.1
  refine (spec_ok _).2 ⟨⟨R.1, by dsimp only; rw [P']; scalar_tac, ⟨⟨by rw [← nats_length, ht, nats_length, lu], fun y hy => q6.2 y.val (by rw [← u1, ← ht]; exact List.mem_map_of_mem hy)⟩,
    ⟨by rw [← nats_length, g1, split_length], fun y hy => q5.2 y.val (by rw [← g1]; exact List.mem_map_of_mem hy)⟩⟩, by dsimp only; rw [P']; exact ⟨j1, q1⟩,
    by dsimp only; rw [P']; exact ⟨j2, q2⟩⟩, P', ?_⟩
  have tail : (bytes b.val).drop 4806 = piece' b 4806 3680 ++ piece' b 8486 784 ++ piece' b 9270 ((planeBytes p'.inner + 57) * slots p') := by
    rw [piece', ← part_add b 4806 3680 784, ← part_add b 4806 4464, Frazil.Proof.Keys.part, List.take_of_length_le (by rw [Nat.mul_comm, ← show N = _ from eN]; simp; omega)]
  rw [cut6 b, tail, storedShare, vectorBytes]
  dsimp only
  erw [P', q3]
  rw [R.2.2.2, R.2.2.1, me, ex, ht, u1, g1, q6.pack (part_length (by omega)), q5.pack (part_length (by omega)),
    Setup.filled _ _ (by scalar_tac), Setup.filled _ _ (by scalar_tac), hs6, hs9, hs5, hs8, Setup.bytes_slice, Setup.bytes_slice, h12, h13, h14, ha]
  unfold piece' Frazil.Proof.Keys.part
  rfl

theorem shared_holds : Shared := fun W => ⟨fun sh => ⟨rfl, fun h => ⟨share_encode_spec W sh h, by rw [stored_length h]; exact stored_bytes_spec W h.record.row,
  fun k x hk hx => ⟨share_fits_spec W sh k x h hk hx, macs_spec W sh k x h hk hx⟩⟩⟩, fun _ _ => share_inj,
  fun p b => spec_mono (share_decode_spec W p b) fun r h => by cases r <;> exact h⟩

end Refine.OutsideTables.Proof.Keys
