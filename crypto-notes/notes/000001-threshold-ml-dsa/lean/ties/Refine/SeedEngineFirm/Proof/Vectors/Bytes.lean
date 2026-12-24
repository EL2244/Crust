import Refine.SeedEngineFirm.Proof.Vectors.InSlot
import Refine.SeedEngineFirm.Proof.Vectors.Planes
import Refine.SeedEngine.Proof.Bundle.Cover
import Refine.SeedEngine.Proof.Wide
import Refine.SeedEngine.Proof.Short.Bytes
import Refine.SeedEngine.Proof.Images
/-! # Points to bytes and back -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open Refine.SeedEngine.Batch.Check (upto)
variable {P : Plan} {r : ℕ} {l : Load} {a : program.firm.Load}

/-- The ring, count and bytes of a vector that travels as points. -/
structure Pointed (m : ℕ) (l : Load) : Prop where
  ring : LaneRing l.ring ∨ ∃ n, l.ring = .Z n ∧ 1 ≤ n.val ∧ n.val ≤ 41
  count : l.count < cap
  bytes : l.bytes = ringBytes l.ring (if l.ring = .Bit ∨ ∃ n, l.ring = .Z n then m * l.count else l.count)
theorem upto_le {a m : ℕ} (h : 0 < m) : a ≤ m * upto a m ∧ upto a m ≤ a := by
  have := Nat.lt_mul_div_succ (a + m - 1) h
  rw [Nat.mul_succ] at this
  refine ⟨by unfold upto; omega, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h).2 ?_)⟩
  have := Nat.le_mul_of_pos_right a h
  rw [Nat.succ_mul]
  omega
/-- The points of a bundle hold the lanes of its fullest slot. -/
theorem IsBundle.room {s most} (h : IsBundle P l s most) (hm : 0 < deg P) : l.count ≤ most ∧
    if l.ring = .Bit ∨ ∃ n, l.ring = .Z n then most ≤ deg P * l.count else most = l.count := by
  have u := upto_le (a := most) hm
  rw [h.count]
  rcases h.ring with (e | e | e) | ⟨n, e, -⟩ <;> rw [e] <;> simp [wordCount, u.1, u.2]
theorem IsBundle.pointed {s most} (h : IsBundle P l s most) (hm : 0 < deg P) : Pointed (deg P) l := by
  obtain ⟨a, b⟩ := h.room hm
  refine ⟨h.ring, a.trans_lt h.full.2, ?_⟩
  rw [h.bytes]
  split_ifs at b ⊢
  · rfl
  · rw [b]
theorem pointed (h : Carried P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) (hi : InPoints P l) : Pointed (deg P) l := by
  have hm : 0 < deg P := by have := h.framed.deg_bounds; omega
  rcases hi with c | ⟨p, c⟩ | ⟨c, run, b⟩
  · obtain ⟨s, most, B⟩ := packed_is (spaced h.laid) h1 h2 hl c
    exact B.pointed hm
  · obtain ⟨-, a, -, b, c⟩ := bare_is h h1 h2 hl c
    exact ⟨.inl (.inr (.inl a)), c, by rw [b, a]; simp⟩
  · obtain ⟨p, -, -, e1, e2, e3, -⟩ := plain_is (spaced h.laid) h1 h2 hl c run b
    exact ⟨.inl (.inl b), e1 ▸ (upto_le hm).2.trans_lt e3, by rw [e2, b, if_pos (.inl rfl), Nat.mul_comm]; rfl⟩
theorem _root_.Refine.SeedEngineFirm.IsLoad.fields (h : IsLoad a l) : a.ask.class = classAt l.ring ∧ a.ring = l.ring ∧
    a.ask.count.val = l.count ∧ a.senders.val = l.senders ∧ (a.ask.slots.1.val, a.ask.slots.2.val) = l.slots ∧ carryOf a.carry = l.carry := by
  refine ⟨class_at h.1, ?_⟩
  rw [h.2]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem points_bit {m c d v} (h : IsPoints m .Bit c d v) : ∃ x y, d = .Words x ∧ v = .k y ∧ Planes m m c x.val y := by
  obtain ⟨h, t⟩ := h
  unfold IsVec at h
  split at h <;> first | exact (t rfl).elim | exact ⟨_, _, rfl, rfl, h.2⟩ | simp at h
theorem points_residue {m c d v} (h : IsPoints m .Residue c d v) :
    ∃ x, d = .Residues x ∧ v = .q (x.val.map res) ∧ x.val.length = c ∧ Red x.val := by
  obtain ⟨h, t⟩ := h
  unfold IsVec at h
  split at h <;> first | exact (t rfl).elim | exact ⟨_, rfl, h.2.2.2 ▸ rfl, h.2.1, h.2.2.1⟩ | simp at h
theorem points_short {m c d v} (h : IsPoints m .Short c d v) :
    ∃ x, d = .Residues x ∧ v = .ten (x.val.map resS) ∧ x.val.length = c ∧ RedS x.val := by
  obtain ⟨h, t⟩ := h
  unfold IsVec at h
  split at h <;> first | exact (t rfl).elim | exact ⟨_, rfl, h.2.2.2 ▸ rfl, h.2.1, h.2.2.1⟩ | simp at h
theorem grid_eq {α : Type} (m n : ℕ) (f : ℕ → ℕ → α) :
    ((List.range m).flatMap fun c => (List.range n).map (f c)) = (List.range (m * n)).map fun j => f (j / n) (j % n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append, List.flatMap_singleton, List.map_map]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    have hi := List.mem_range.1 hi
    simp only [Function.comp]
    rw [Nat.mul_comm m n, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_zero]
theorem le_bits {n : ℕ} {l : List U64} {f : ℕ → Bool} (h : ∀ j, bit l j = (decide (j < n) && f j)) :
    le ((n + 7) / 8) (wide l) = pack 1 ((List.range n).map fun j => (f j).toNat) := by
  rw [pack, List.length_map, List.length_range, Nat.mul_one]
  refine le_of_bits fun i _ => ?_
  rw [show ((List.range n).map fun j => (f j).toNat) = ((List.range n).map f).map Bool.toNat by rw [List.map_map]; rfl, ofDigits_bit]
  refine (h i).trans ?_
  by_cases c : i < n <;> simp [c, List.getD_eq_getElem?_getD]
theorem pack_length (w : ℕ) (v : List ℕ) : (pack w v).length = (v.length * w + 7) / 8 := by simp [pack]

theorem put_planes (W : Words64) {m : ℕ} (mm : Usize) (hm : mm.val = m) (h8 : m ≤ 8) (x : alloc.vec.Vec U64) (w : Usize)
    (hc : a.ask.count.val < 2 ^ 40) (hw : w.val = (a.ask.count.val + 63) / 64) (hx : x.val.length = m * w.val) (all : alloc.vec.Vec U64)
    {n} (hn : n = (m * a.ask.count.val + 63) / 64) (ha : all.val = List.replicate n 0#u64) :
    bundle.firm.put_loop a ⟨0#usize, mm⟩ (.Words x) w all ⦃ r => r.val.length = n ∧ ∀ j, bit r.val j =
      (decide (j < m * a.ask.count.val) && bit x.val (64 * (j / a.ask.count.val * w.val) + j % a.ask.count.val)) ⦄ := by
  have M := umax W
  have b1 : m * a.ask.count.val ≤ 8 * a.ask.count.val := Nat.mul_le_mul_right _ h8
  have b2 : m * w.val ≤ 8 * w.val := Nat.mul_le_mul_right _ h8
  unfold bundle.firm.put_loop
  refine index_loop _ (fun c (v : alloc.vec.Vec U64) => v.val.length = n ∧ ∀ j, bit v.val j =
    (decide (j < c * a.ask.count.val) && bit x.val (64 * (j / a.ask.count.val * w.val) + j % a.ask.count.val))) _ _ _ _ (by simp)
    ⟨by simp [ha], fun j => by rw [bit_all_zero fun z hz => List.eq_of_mem_replicate (ha ▸ hz)]; simp⟩ ?_ ?_
  · rintro c it it' v hc' en ⟨g1, g2⟩
    have k1 : (c.val + 1) * a.ask.count.val ≤ m * a.ask.count.val := Nat.mul_le_mul_right _ (by omega)
    have k2 : (c.val + 1) * w.val ≤ m * w.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at k1 k2
    simp only [bundle.firm.put_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, store.Data.words]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with Usize.mul_spec (x := i2) (y := w) (by rw [e2, Nat.add_mul]; omega) as ⟨i3, e3⟩
    rw [e2, Nat.add_mul, Nat.one_mul] at e3
    have lx : x.deref.val.length = m * w.val := by rw [deref_val, hx]
    step as ⟨s2, e4, l4⟩
    have l4 : s2.val.length = w.val := by rw [e4, List.slice, List.length_take, List.length_drop]; omega
    have sv : v.slice.val = v.val := rfl
    refine spec_bind (copy_bits_spec W v.slice s2 i 0#usize a.ask.count (by rw [sv]; omega) (by omega) (by rw [sv]; omega) (by simp; omega)
      fun b hb => by simp [sv, g2, ei]) ?_
    rintro o ⟨lo, ho⟩
    refine (spec_ok _).2 ⟨_, rfl, by simpa [sv, g1] using lo, fun j => ?_⟩
    show bit o.val j = _
    rw [ho j, ei, sv, Nat.add_mul, Nat.one_mul]
    split_ifs with d
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le d.1
      have ht : t < a.ask.count.val := by omega
      rw [e4, deref_val, bit_slice _ (by simp; omega), e1, Nat.mul_comm c.val a.ask.count.val, Nat.mul_add_div (by omega), Nat.mul_add_mod,
        Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
      simp [ht]
    · rw [g2]
      congr 1
      simp; omega
  · rintro it it' v en g
    simp only [bundle.firm.put_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ g⟩

theorem put_spec (W : Words64) {t : keys.Terms} (ht : Valid t) (ha : IsLoad a l) (hp : Pointed (degreeOf t) l) (d v) (out : alloc.vec.Vec U8)
    (hd : IsPoints (degreeOf t) l.ring l.count d v) (ho : out.val.length < 2 ^ 59) : bundle.firm.put t a d out ⦃ o =>
      bytes o.val = bytes out.val ++ putPoints (degreeOf t) l.ring v ∧ (putPoints (degreeOf t) l.ring v).length = l.bytes ⦄ := by
  have M := umax W
  have D := (degree_of ht).1
  have h8 := D.bounds.2.1
  obtain ⟨f1, f2, f3, -⟩ := ha.fields
  have hc := hp.count
  have hb := hp.bytes
  rw [cap_eq, ← f3] at hc
  have b1 : degreeOf t * a.ask.count.val ≤ 8 * a.ask.count.val := Nat.mul_le_mul_right _ h8
  unfold bundle.firm.put
  step as ⟨e, he⟩
  simp only [class_eq, f1, bind_tc_ok]
  rw [← f3] at hd hb
  rcases hp.ring with (c | c | c) | ⟨n, c, n1, n2⟩ <;> rw [c] at hd hb ⊢
  · obtain ⟨x, y, rfl, rfl, pl⟩ := points_bit hd
    rw [if_pos (by simp [classAt, classOf])]
    step as ⟨w, hw⟩
    have hw : w.val = (a.ask.count.val + 63) / 64 := hw
    refine spec_bind (Usize.mul_spec (x := e.m) (y := a.ask.count) (by rw [he.2.1]; omega)) fun i hi => ?_
    rw [he.2.1] at hi
    step as ⟨i1, e1⟩
    step with fromElem_spec core.clone.CloneU64 0#u64 rfl i1 as ⟨all, hall⟩
    step with put_planes W e.m he.2.1 h8 x w (by omega) hw (hw ▸ pl.1) all (n := i1.val) (by rw [e1, hi]; rfl) hall as ⟨all1, g1, g2⟩
    refine spec_bind (Usize.mul_spec (x := e.m) (y := a.ask.count) (by rw [he.2.1]; omega)) fun i2 e2 => ?_
    rw [he.2.1] at e2
    have e1 : i1.val = (i.val + 63) / 64 := e1
    step with put_bits_spec W out all1.deref i2 (by omega) (by rw [deref_val]; omega) (by omega) as ⟨o, eo⟩
    refine spec_bind (Cover.wipe_words all1) fun _ _ => (spec_ok _).2 ?_
    have e : putPoints (degreeOf t) .Bit (.k y) = le ((i2.val + 7) / 8) (wide all1.val) := by
      rw [e2, le_bits g2, ← grid_eq _ _ fun c i => (bit x.val (64 * (c * w.val) + i)).toNat, putPoints, Vec.ks, pl.lanes, hw]
      exact congrArg _ (List.flatMap_congr fun c hc => by
        rw [List.map_map]; exact List.map_congr_left fun i _ => congrArg _ (coords_lane D _ _ _ (List.mem_range.1 hc)))
    rw [e, eo, deref_val, hb, if_pos (.inl rfl), e2]
    exact ⟨rfl, by simp [ringBytes]⟩
  · obtain ⟨x, rfl, rfl, h1, h2⟩ := points_residue hd
    rw [if_neg (by simp [classAt, classOf]), if_neg (by simp [classAt, classOf])]
    simp only [store.Data.residues, bind_tc_ok]
    rw [if_neg (by simp [classAt, classOf])]
    refine spec_mono (put_values_spec W out x.deref 23#usize (by omega) (by rw [deref_val]; omega) (by simp) fun z hz =>
      (h2 z (deref_val x ▸ hz)).trans (by simp [q])) fun o eo => ?_
    have e : putPoints (degreeOf t) .Residue (.q (x.val.map res)) = pack 23 (nats x.val) :=
      congrArg (pack 23) ((List.map_map ..).trans (List.map_congr_left fun z hz => ZMod.val_cast_of_lt (h2 z hz)))
    rw [e, eo, pack_length, nats_length, h1, hb, deref_val]
    exact ⟨rfl, by simp [ringBytes]⟩
  · obtain ⟨x, rfl, rfl, h1, h2⟩ := points_short hd
    rw [if_neg (by simp [classAt, classOf]), if_neg (by simp [classAt, classOf])]
    simp only [store.Data.residues, bind_tc_ok]
    rw [if_pos (by simp [classAt, classOf])]
    refine spec_mono (put_values_spec W out x.deref 10#usize (by omega) (by rw [deref_val]; omega) (by simp) fun z hz =>
      (h2 z (deref_val x ▸ hz)).trans (by simp)) fun o eo => ?_
    have e : putPoints (degreeOf t) .Short (.ten (x.val.map resS)) = pack 10 (nats x.val) :=
      congrArg (pack 10) ((List.map_map ..).trans (List.map_congr_left fun z hz => ZMod.val_cast_of_lt (h2 z hz)))
    rw [e, eo, pack_length, nats_length, h1, hb, deref_val]
    exact ⟨rfl, by simp [ringBytes]⟩
  · obtain ⟨x, rfl, h1, rfl⟩ := hd
    rw [if_neg (by simp [classAt, classOf]), if_pos (by simp [classAt, classOf]), bits_eq (f2.trans c)]
    simp only [store.Data.wide, bind_tc_ok]
    refine spec_mono (put_wide_spec W out x.deref n (by omega) (by rw [deref_val]; omega) (by omega)) fun o eo => ?_
    have e : putPoints (degreeOf t) (.Z n) (.two n.val (pointsZ (degreeOf t) n.val (degreeOf t) a.ask.count.val x.val)) =
        pack n.val ((nats x.val).map (· % 2 ^ n.val)) := by
      rw [putPoints, Vec.ls_two, ringPlanes, pointsZ]
      simp only [List.map_map]
      rw [grid_eq]
      refine congrArg _ (List.ext_getElem (by simp [h1]) fun j a' b => ?_)
      have hj : j < degreeOf t * a.ask.count.val := by simpa using a'
      simp only [List.getElem_map, List.getElem_range, Function.comp]
      rw [coordsZ_along D n1 _ (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hj)), Nat.div_add_mod', getElem!_pos]
    rw [e, eo, pack_length, List.length_map, nats_length, h1, hb, deref_val]
    exact ⟨rfl, by simp [ringBytes]⟩

theorem take_spec (W : Words64) {t : keys.Terms} (ht : Valid t) (ha : IsLoad a l) (hp : Pointed (degreeOf t) l) (b : Slice U8) :
    bundle.firm.take t a b ⦃ o => Matches (IsPoints (degreeOf t) l.ring l.count) o (orElse .Malformed (takeBundle (degreeOf t) l (bytes b.val))) ⦄ := by
  have M := umax W
  have h8 := (degree_of ht).1.bounds.2.1
  obtain ⟨f1, f2, f3, -⟩ := ha.fields
  have hc := hp.count
  rw [cap_eq, ← f3] at hc
  have b1 : degreeOf t * a.ask.count.val ≤ 8 * a.ask.count.val := Nat.mul_le_mul_right _ h8
  unfold bundle.firm.take takeBundle
  step as ⟨e, he⟩
  rw [f1, ← f3]
  rcases hp.ring with (c | c | c) | ⟨n, c, n1, n2⟩ <;> rw [c]
  · simp only [show classAt .Bit = .Bits from rfl]
    refine spec_bind (Usize.mul_spec (x := e.m) (y := a.ask.count) (by rw [he.2.1]; omega)) fun i hi => ?_
    rw [he.2.1] at hi
    step with take_bits_spec W b i (by omega) as ⟨o, ho⟩
    rw [hi] at ho
    rcases Take.cases ho with ⟨rfl, e1⟩ | ⟨v, y, rfl, e1, hv⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, e1]
      exact (spec_ok _).2 rfl
    · have e2 := e1
      rw [unpackBits] at e2
      split at e2 <;> cases e2
      rename_i k
      rw [bytes_length] at k
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, e1]
      step with planes_spec W e.m b a.ask.count (by rw [he.2.1]; exact h8) (by omega) (by rw [he.2.1]; omega) (by omega) as ⟨p, hp⟩
      rw [he.2.1] at hp
      exact ⟨⟨rfl, hp⟩, nofun⟩
  · simp only [show classAt .Residue = .Long from rfl, decode]
    step with take_residues_spec W b a.ask.count (by omega) as ⟨o, ho⟩
    rcases Take.cases ho with ⟨rfl, e1⟩ | ⟨v, y, rfl, e1, hv⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, e1]
      exact (spec_ok _).2 rfl
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, e1]
      obtain ⟨u1, u2⟩ := Option.filter_eq_some_iff.1 e1
      obtain rfl : nats v.val = y := hv
      rw [unpack] at u1
      split at u1 <;> simp only [Option.some.injEq, reduceCtorEq] at u1
      refine (spec_ok _).2 ⟨⟨rfl, by simpa [split] using (congrArg List.length u1).symm, fun z hz =>
        of_decide_eq_true u2 _ (List.mem_map_of_mem hz), by simp [nats, res, List.map_eq_flatMap, List.flatMap_assoc]⟩, nofun⟩
  · simp only [show classAt .Short = .Short from rfl, decode]
    step with fp.take_spec W b a.ask.count (by omega) as ⟨o, ho⟩
    rcases Take.cases ho with ⟨rfl, e1⟩ | ⟨v, y, rfl, e1, hv⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, e1]
      exact (spec_ok _).2 rfl
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, e1]
      obtain ⟨u1, u2⟩ := Option.filter_eq_some_iff.1 e1
      obtain rfl : nats v.val = y := hv
      rw [unpack] at u1
      split at u1 <;> simp only [Option.some.injEq, reduceCtorEq] at u1
      refine (spec_ok _).2 ⟨⟨rfl, by simpa [split] using (congrArg List.length u1).symm, fun z hz =>
        of_decide_eq_true u2 _ (List.mem_map_of_mem hz), by simp [nats, resS, List.map_eq_flatMap, List.flatMap_assoc]⟩, nofun⟩
  · simp only [show classAt (.Z n) = .Wide from rfl, bits_eq (f2.trans c), bind_tc_ok]
    refine spec_bind (Usize.mul_spec (x := e.m) (y := a.ask.count) (by rw [he.2.1]; omega)) fun i hi => ?_
    rw [he.2.1] at hi
    step with take_wide_spec W b i n (by omega) (by omega) as ⟨o, ho⟩
    rw [hi] at ho
    rcases Take.cases ho with ⟨rfl, e1⟩ | ⟨v, y, rfl, e1, hv⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, e1]
      exact (spec_ok _).2 rfl
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, e1]
      subst hv
      rw [unpack] at e1
      split at e1 <;> simp only [Option.some.injEq, reduceCtorEq] at e1
      exact (spec_ok _).2 ⟨v, rfl, by simpa [split] using (congrArg List.length e1).symm, rfl⟩

end Refine.SeedEngineFirm.Proof.Vectors
