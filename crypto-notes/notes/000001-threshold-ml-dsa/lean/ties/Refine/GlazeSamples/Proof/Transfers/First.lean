import Refine.GlazeSamples.Proof.Transfers.Holder
/-! # The base transfers, and the first message of a run -/
noncomputable section
namespace Refine.GlazeSamples.Transfers.Turns
open GlazeLasting hiding check_eq
open GlazeLasting.Setup.Turns
open GlazeLasting.Setup hiding Run Chooser Holder End RunIs ChooserIs HolderIs EndIs turnBytes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)
open Glaze (F Words64 strs)
open GlazeJoined (cut)
open MoulinUnaided (Word fp_add fp_sub fp_mul fp_reduce)
open MoulinUnaided.Wire (Holding)
open Trees (Grown)

def Names (p : setup.transfers.Pair) (e : End) : Prop :=
  bytes p.«name».val = e.psid ∧ p.own.val = e.own ∧ p.partner.val = e.partner ∧ (p.grower ↔ Grows e.own e.partner) ∧ p.count.val = 220
/-- A step gives the reply of n bytes and the state of the text, or its refusal with the names kept. -/
def Stepped (n : ℕ) (e : End) : core.result.Result (alloc.vec.Vec U8) error.Abort × setup.transfers.Pair → Except error.Abort (Bytes × End) → Prop
  | (.Ok o, p), .ok y => bytes o.val = y.1 ∧ EndIs p y.2 ∧ y.1.length = n
  | (.Err a, p), .error b => a = b ∧ Names p e
  | _, _ => False
theorem word_at {l : List U64} {v : List F} (h : Holding l v) {i : ℕ} (hi : i < l.length) : Word l[i]! v[i]! := by
  have len := h.size_eq
  have := nats_at h hi
  rw [getElem!_pos (v.map _) i (by simpa [← len] using hi), List.getElem_map] at this
  rw [Word, this, getElem!_pos v i (len ▸ hi)]
theorem due_none {T : Type} : setup.transfers.due (none : Option T) = ok (.Err .State) := rfl
theorem due_some {T : Type} (x : T) : setup.transfers.due (some x) = ok (.Ok x) := rfl
theorem take_eq {T : Type} (x : Option T) : core.option.Option.take x = (x, none) := rfl
theorem fp_clone : moulin_core.field.Fp.Insts.CoreCloneClone.clone moulin_core.field.Fp.ZERO = ok moulin_core.field.Fp.ZERO := rfl
theorem pack_len (v : List F) : (MoulinUnaided.Wire.packMod v).length = (v.length * 44 + 7) / 8 := by
  simp [MoulinUnaided.Wire.packMod, MoulinUnaided.Wire.pack, MoulinUnaided.Wire.clog_p]

variable [X : Ext] [L : Sponges.Laws] [S : Streams.Laws] [T : Trees.Laws] {O : Grown} [G : Trees.Grows O] {p e d key} (h : EndIs p e) (hd : DrawsIs d key)
omit X S T G in
theorem prefix_spec {p : setup.transfers.Pair} {y} (h : bytes p.«name».val = y) : setup.transfers.Pair.base p ⦃ x => IsPrefix x (prefixOf "glaze-lasting/base" [y]) ⦄ := by
  unfold setup.transfers.Pair.base
  simp only [lift, bind_tc_ok]
  exact spec_mono (L.new _ (spells "glaze-lasting/base" (by simp)) (by simp [Parts, Array.make])) fun x hx => by simpa [parts, Array.make, h] using hx
include h hd
theorem pair_grow (w : Words64) (k : Usize) (hk : k.val = if p.grower then 1 else 2) (s : Slice U8) (hs : s.val.length = 64 * 216) :
    setup.transfers.Pair.grow p k d s ⦃ r => let y := e.grow O key k.val (bytes s.val)
      bytes r.1.val = y.1 ∧ EndIs r.2 y.2 ∧ y.1.length = if k.val = 1 then 19230 else 18528 ⦄ := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := h.names
  unfold setup.transfers.Pair.grow
  simp only [zn, zm, zd, bind_tc_ok, full_mut, full_at, Std.uncurry_apply_pair]
  refine spec_bind (S.bytes _ _ hd (spells "run-root" (by simp))) fun y ⟨y1, y2⟩ => ?_
  have ly : y.val.length = 864 := y1.trans (by rw [Slice.length, to_slice_val]; exact (Array.repeat 864#usize 0#u8).property)
  refine spec_bind (run_spec _ _ _ k _ (by split_ifs at hk <;> omega) n5) fun r hr => ?_
  refine spec_bind (grow_spec (O := O) w hr _ s (by rw [to_slice_val, back_val _ _ ly, ly]) hs) fun ⟨c, o⟩ ⟨c1, c2, c3⟩ => ?_
  rw [to_slice_val, back_val _ _ ly, y2, ← y1, show y.length = 864 from ly, n1, n2, n3] at c1 c2
  refine (spec_ok _).2 ⟨c2, ⟨h.names, h.next, h.handed, h.under, h.receiving, .some ⟨c1, hk⟩, h.holder, h.sending⟩, ?_⟩
  show (Run.grow _ O _ _).2.length = _
  erw [← c2]
  rw [bytes_length, c3, Run.size]; split <;> rfl
omit T G in
theorem choose_spec : setup.transfers.Pair.choose p d ⦃ r => ∀ y, Stepped 1188 e r (e.step O key 0 y) ⦄ := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := h.names
  have := usize_big; have bv := base_val; have wv := wide_val
  unfold setup.transfers.Pair.choose
  simp only [End.step, if_true, take_eq, Std.uncurry_apply_pair]
  have hh := h.handed
  generalize p.handed = a, e.handed = b at hh
  rcases hh with ⟨hz, ha⟩ | _
  swap
  · simp only [due_none, bind_tc_ok, branch_err, GlazeLasting.Setup.Turns.residual, spec_ok]
    exact fun _ => ⟨rfl, h.names⟩
  rename_i a b
  obtain ⟨z, x⟩ := b
  dsimp only at hz ha
  have lz := hz.size_eq; have la := ha.size_eq
  simp only [due_some, bind_tc_ok, branch_ok, due, Option.elim, ok_bind, zn, zm, sd, sn]
  refine spec_bind (prefix_spec n1) fun pre hp => ?_
  have : setup.transfers.WIDE.val * params.BASE.val = 1080 := by rw [wv, bv]
  step as ⟨i1, e1⟩
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ z.length = 1080 ∧ x.length = 216) (by
    split <;> rename_i c <;> simp only [UScalar.eq_equiv, vec_len_val, spec_ok, decide_eq_true_eq, Bool.false_eq_true, false_iff] at c ⊢ <;> omega) fun b hb => ?_
  simp only [check_eq, bind_tc_ok, hb]
  split <;> rename_i sized
  swap
  · simp only [branch_err, bind_tc_ok, GlazeLasting.Setup.Turns.residual, need_neg sized, error_bind, spec_ok]
    exact fun _ => ⟨rfl, h.names⟩
  simp only [branch_ok, bind_tc_ok, need_pos sized, ok_bind, full_mut, Std.uncurry_apply_pair]
  refine spec_bind (S.bytes _ _ hd (spells "base-bit" (by simp))) fun y ⟨y1, y2⟩ => ?_
  have ly : y.val.length = 27 := by simpa using y1
  replace y2 : bytes y.val = e.draw key "base-bit" 27 := by rw [y2, n3]; simp [End.draw]
  step with filled core.clone.CloneU8 0#u8 rfl as ⟨c0, hc0⟩
  step as ⟨i2, e2⟩
  step with filled core.clone.CloneU8 0#u8 rfl as ⟨s0, hs0⟩
  step with filled moulin_core.field.Fp.Insts.CoreCloneClone _ fp_clone as ⟨d0, hd0⟩
  have hy := has_bits y.val
  rw [y2] at hy
  set bt := fun t => (bitsOf (e.draw key "base-bit" 27) t).val with hbt
  set A := fun t => Fin.ofNat 256 (bt t) with hA
  set B := fun t => e.str t fun i => z[5 * t + i]! with hB
  set D := fun t => (bt t : F) - x[t]! with hD
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 × alloc.vec.Vec U8 × alloc.vec.Vec U64 => bytes r.1.val = (List.range 216).map A ∧
    bytes r.2.1.val = (List.range 216).flatMap B ∧ Holding r.2.2.val ((List.range 216).map D)) ?_ ?_
  · unfold setup.transfers.Pair.choose_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec U8 × alloc.vec.Vec U8 × alloc.vec.Vec U64) => Wrote byte r.1.val 216 k ((List.range k).map A) ∧
      Wrote byte r.2.1.val (32 * 216) (32 * k) ((List.range k).flatMap B) ∧ Wrote (·.val) r.2.2.val 216 k ((List.range k).map fun t => (D t).val)) _ _ _ _ (by simp)
      ⟨.start (by rw [hc0, List.length_replicate, bv]), .start (by rw [hs0, List.length_replicate, e2, bv]), .start (by rw [hd0, List.length_replicate, bv])⟩ ?_ ?_
    · rintro t it it' ⟨c, s, v⟩ ht q ⟨a1, a2, a3⟩
      have l1 := a1.1; have l2 := a2.1; have l3 := a3.1
      dsimp only at a1 a2 a3 l1 l2 l3
      simp only [setup.transfers.Pair.choose_loop.body, q, bind_tc_ok, zd, sd, sm, lift]
      step as ⟨i, hi⟩
      step as ⟨u, hu⟩
      step as ⟨j, hj⟩
      step as ⟨g, hg, _⟩
      have one : (g &&& 1#u8).val = bt t.val := by
        rw [UScalar.val_and, hg, show (1#u8).val = 1 from rfl, low_bit, hu, ← getElem!_pos (Array.val _), back_val _ _ ly, hy i.val (by omega) _ (show _ < 8 by omega),
          show UScalarTy.U8.numBits * i.val + j.val = t.val by show 8 * _ + _ = _; omega]
      step with vec_mut c t (by omega) as ⟨_, back, _, hb⟩
      step with vec_at (back (g &&& 1#u8)) t (by simp [hb]; omega) as ⟨g', hg'⟩
      rw [hb, List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩] at hg'
      step with fp_reduce as ⟨f, hf⟩
      step with vec_at a.other t (by omega) as ⟨f1, hf1⟩
      step with fp_sub hf (hf1 ▸ word_at ha (by omega)) as ⟨f2, hf2⟩
      step with vec_mut v t (by omega) as ⟨_, back1, _, hb1⟩
      have : setup.transfers.WIDE.val * t.val = 5 * t.val := by rw [wv]
      step as ⟨i7, e7⟩
      step with vec_from a.wide i7 (by omega) as ⟨k, hk⟩
      step as ⟨i8, e8⟩
      step as ⟨i9, e9⟩
      step as ⟨i10, e10⟩
      step with vec_range_mut s i8 i10 (by omega) as ⟨r, back2, _, lr, hb2⟩
      step with base_spec (x := fun i => z[5 * t.val + i]!) hp t k (by simp [hk]; omega) (fun i hi => by
        rw [hk, List.getElem!_drop, show i7.val + i = 5 * t.val + i by omega]; exact word_at hz (by omega)) r (by omega) as ⟨m, m1, m2⟩
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · have : byte (g &&& 1#u8) = A t.val := Fin.ext (one.trans (Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by decide))).symm)
        rw [hb, map_succ, ← this]; exact a1.set _ (by omega)
      · have := a2.put m1 (by omega)
        rw [hb2, e8, flat_succ, Nat.mul_succ]
        rwa [show m.val.map byte = B t.val from m2] at this
      · have e3 : f2.val = (D t.val).val := by rw [hf2, hg', show (UScalar.cast .U64 (g &&& 1#u8)).val = (g &&& 1#u8).val by simp, one]
        rw [hb1, map_succ, ← e3]; exact a3.set _ (by omega)
    · rintro it it' ⟨c, s, v⟩ q ⟨a1, a2, a3⟩
      simp only [setup.transfers.Pair.choose_loop.body, q, bind_tc_ok]
      rw [bv] at a1 a2 a3
      exact ⟨_, rfl, a1.all, a2.all, a3.all.trans (List.map_map ..).symm⟩
  rintro ⟨c, s, v⟩ ⟨a1, a2, a3⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (MoulinUnaided.Wire.write_values_p (by rw [deref_val]; exact a3) (by simp; omega)) fun o ho => (spec_ok _).2 fun _ => ?_
  exact ⟨ho, ⟨h.names, h.next, .none, .some ⟨a1, a2, by simp, flat_length B 32 (by simp [hB, End.str]) _⟩, h.receiving, h.chooser, h.holder, h.sending⟩,
    by simp [pack_len]⟩

theorem first_spec (w : Words64) (y : Slice U8) (hy : y.val.length = 1188) (grower : p.grower) :
    setup.transfers.Pair.first p d y ⦃ r => Stepped 19230 e r (e.step O key 1 (bytes y.val)) ⦄ := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := h.names
  have := usize_big; have bv := base_val; have wv := wide_val
  unfold setup.transfers.Pair.first
  simp only [End.step, if_true, one_ne_zero, if_false, take_eq, Std.uncurry_apply_pair]
  have hh := h.handed
  generalize p.handed = a, e.handed = b at hh
  rcases hh with ⟨hK, hD⟩ | _
  swap
  · simp only [due_none, bind_tc_ok, branch_err, GlazeLasting.Setup.Turns.residual, spec_ok]
    exact ⟨rfl, h.names⟩
  rename_i a b
  obtain ⟨K, D⟩ := b
  dsimp only at hK hD
  have lK := hK.size_eq; have lD := hD.size_eq
  simp only [due_some, bind_tc_ok, branch_ok, due, Option.elim, ok_bind, sd, sn]
  refine spec_bind (prefix_spec n1) fun pre hp => ?_
  have : setup.transfers.WIDE.val * params.BASE.val = 1080 := by rw [wv, bv]
  step as ⟨i1, e1⟩
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ K.length = 1080 ∧ D.length = 270) (by
    split <;> rename_i c
    · step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      simp only [UScalar.eq_equiv, vec_len_val, decide_eq_true_eq] at c ⊢; omega
    · simp only [UScalar.eq_equiv, vec_len_val, spec_ok, Bool.false_eq_true, false_iff] at c ⊢; omega) fun b hb => ?_
  simp only [check_eq, bind_tc_ok, hb]
  split <;> rename_i sized
  swap
  · simp only [branch_err, bind_tc_ok, GlazeLasting.Setup.Turns.residual, need_neg sized, error_bind, spec_ok]
    exact ⟨rfl, h.names⟩
  simp only [branch_ok, bind_tc_ok, need_pos sized, ok_bind]
  step with MoulinUnaided.Wire.vector_values as ⟨v, hv⟩
  rw [bv, MoulinUnaided.Wire.Form.mod, MoulinUnaided.Wire.clog_p] at hv
  refine spec_bind (MoulinUnaided.Wire.read_words (by rw [hv]; exact ⟨by dsimp only; omega, by decide, fun _ => by decide⟩)
    (by have := congrArg MoulinUnaided.Wire.Form.bits hv; simp only [MoulinUnaided.Wire.formOf] at this; omega) (by rw [hv, hy]; rfl)) fun ws hw => ?_
  rw [hv, MoulinUnaided.Wire.Form.read] at hw
  set dd := MoulinUnaided.Wire.unpack 44 216 (bytes y.val)
  have lw : ws.val.length = 216 := by rw [← nats_length, hw]; exact List.length_ofFn
  have small : ∀ x ∈ dd, x < 2 ^ 44 := fun x hx => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact Nat.mod_lt _ (by decide)
  step as ⟨i2, e2⟩
  step with filled core.clone.CloneU8 0#u8 rfl as ⟨s0, hs0⟩
  set x := fun t i => K[5 * t + i]! - (dd[t]! : F) * D[5 * (t / 4) + i]! with hx
  set B := fun t => e.str t (x t) ++ e.str t fun i => x t i + D[5 * (t / 4) + i]! with hB
  refine spec_bind (Pₘ := fun r : U64 × alloc.vec.Vec U8 => (r.1.val = 0 ↔ ∀ x ∈ dd, x < Moulin.P) ∧ bytes r.2.val = (List.range 216).flatMap B) ?_ ?_
  · unfold setup.transfers.Pair.first_loop0
    refine index_loop _ (fun k (r : U64 × alloc.vec.Vec U8 × Std.Array U64 5#usize) => (r.1.val = 0 ↔ ∀ t < k, dd[t]! < Moulin.P) ∧
      Wrote byte r.2.1.val (64 * 216) (64 * k) ((List.range k).flatMap B)) _ _ _ _ (by simp) ⟨iff_of_true rfl (by simp), .start (by rw [hs0, List.length_replicate, e2, bv])⟩ ?_ ?_
    · rintro t it it' ⟨o, s, val⟩ ht q ⟨a1, a2⟩
      have l2 := a2.1
      dsimp only at a1 a2 l2
      simp only [setup.transfers.Pair.first_loop0.body, q, bind_tc_ok, sd, sm, lift, full_at]
      step with MoulinUnaided.p_spec as ⟨pp, hpp⟩
      have pv : Moulin.P = 16476570255361 := rfl
      step as ⟨pm, hpm⟩
      step with vec_at ws t (by omega) as ⟨u, hu⟩
      have eu : u.val = dd[t.val]! := hu ▸ nats_at hw (by omega)
      have su : u.val < 2 ^ 44 := small _ (hw ▸ hu ▸ List.mem_map_of_mem (by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _))
      step as ⟨i4, e4, _⟩
      have top : i4.val = 0 ↔ dd[t.val]! < Moulin.P := by
        rw [e4, core.num.U64.wrapping_sub_val_eq, Scalar.size_eq, Nat.shiftRight_eq_div_pow, ← eu]
        show (pm.val + (2 ^ 64 - u.val)) % 2 ^ 64 / 2 ^ 63 = 0 ↔ _
        omega
      step with vec_at ws t (by omega) as ⟨u', hu'⟩
      step with fp_reduce as ⟨f, hf⟩
      rw [hu', ← hu, eu] at hf
      step as ⟨i6, e6⟩
      have : setup.transfers.WIDE.val * i6.val = 5 * i6.val := by rw [wv]
      step as ⟨i7, e7⟩
      step with vec_from a.other i7 (by omega) as ⟨k, hk⟩
      have lk : 5 ≤ k.val.length := by simp [hk]; omega
      have wk : ∀ i < 5, Word k.val[i]! D[5 * (t.val / 4) + i]! := fun i hi => by
        rw [hk, List.getElem!_drop, show i7.val + i = 5 * (t.val / 4) + i by omega]; exact word_at hD (by omega)
      refine spec_bind (Pₘ := fun r : Std.Array U64 5#usize => ∀ i < 5, Word r.val[i]! (x t.val i)) ?_ fun v1 h1 => ?_
      · unfold setup.transfers.Pair.first_loop0_loop0
        refine each_loop (fun r : Std.Array U64 5#usize => r.val) _ (fun i r => Word r (x t.val i)) _ _ _ (by simp [wv]) ?_ ?_
        · intro i it it' r hi q _ _
          simp only [setup.transfers.Pair.first_loop0_loop0.body, q, bind_tc_ok, sd, sm]
          have : setup.transfers.WIDE.val * t.val = 5 * t.val := by rw [wv]
          step as ⟨j1, f1⟩
          step as ⟨j2, f2⟩
          step with vec_at a.wide j2 (by omega) as ⟨g, hg⟩
          step as ⟨g1, hg1⟩
          rw [← getElem!_pos k.val] at hg1
          step with fp_mul hf (hg1 ▸ wk _ (by omega)) as ⟨g2, hg2⟩
          step with fp_sub (hg ▸ word_at hK (by omega)) hg2 as ⟨g3, hg3⟩
          step as ⟨r', hr'⟩
          exact ⟨_, g3, rfl, by simp [hr'], by rwa [show j2.val = 5 * t.val + i.val by omega] at hg3⟩
        · intro it it' r q _ done _
          simp only [setup.transfers.Pair.first_loop0_loop0.body, q, bind_tc_ok]
          exact ⟨_, rfl, fun i hi => done i (by omega)⟩
      step as ⟨j1, f1⟩
      step as ⟨j2, f2⟩
      step as ⟨j3, f3⟩
      step with vec_range_mut s j1 j3 (by omega) as ⟨r, back, _, lr, hb⟩
      refine spec_bind (base_spec (x := x t.val) hp t v1.to_slice (by simp) (by rw [to_slice_val]; exact h1) r (by omega)) fun m ⟨m1, m2⟩ => ?_
      have one := a2.put m1 (by omega)
      rw [← f1, ← hb] at one
      have l' := one.1
      refine spec_bind (Pₘ := fun r : Std.Array U64 5#usize => ∀ i < 5, Word r.val[i]! (x t.val i + D[5 * (t.val / 4) + i]!)) ?_ fun v2 h2 => ?_
      · unfold setup.transfers.Pair.first_loop0_loop1
        refine each_loop (fun r : Std.Array U64 5#usize => r.val) _ (fun i r => Word r (x t.val i + D[5 * (t.val / 4) + i]!)) _ _ _ (by simp [wv]) ?_ ?_
        · intro i it it' r hi q _ same
          simp only [setup.transfers.Pair.first_loop0_loop1.body, q, bind_tc_ok, sd, sm]
          step as ⟨g, hg⟩
          step as ⟨g1, hg1⟩
          rw [← getElem!_pos k.val] at hg1
          rw [← getElem!_pos r.val, same] at hg
          step with fp_add (hg ▸ h1 _ (by omega)) (hg1 ▸ wk _ (by omega)) as ⟨g2, hg2⟩
          step as ⟨r', hr'⟩
          exact ⟨_, g2, rfl, by simp [hr'], hg2⟩
        · intro it it' r q _ done _
          simp only [setup.transfers.Pair.first_loop0_loop1.body, q, bind_tc_ok]
          exact ⟨_, rfl, fun i hi => done i (by omega)⟩
      step as ⟨j4, f4⟩
      step as ⟨j5, f5⟩
      step as ⟨j6, f6⟩
      step as ⟨j7, f7⟩
      step with vec_range_mut (back m) j5 j7 (by omega) as ⟨r', back', _, lr', hb'⟩
      refine spec_bind (base_spec (x := fun i => x t.val i + D[5 * (t.val / 4) + i]!) hp t v2.to_slice (by simp) (by rw [to_slice_val]; exact h2) r' (by omega)) fun m' ⟨m3, m4⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · simp only [UScalar.val_or, Nat.or_eq_zero_iff, a1, top, Nat.forall_lt_succ_right]
      · have two := one.put m3 (by omega)
        rw [show m.val.map byte = _ from m2, show m'.val.map byte = _ from m4] at two
        rw [hb', show j5.val = j1.val + 32 by omega, flat_succ, show 64 * (t.val + 1) = j1.val + 32 + 32 by omega, hB, ← List.append_assoc]; exact two
    · rintro it it' ⟨o, s, val⟩ q ⟨a1, a2⟩
      simp only [setup.transfers.Pair.first_loop0.body, q, bind_tc_ok]
      rw [bv] at a1 a2
      have ld : dd.length = 216 := by rw [← hw, nats_length, lw]
      refine ⟨_, rfl, a1.trans ⟨fun q x hx => ?_, fun q t ht => ?_⟩, a2.all⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [← getElem!_pos dd i hi]; exact q i (ld ▸ hi)
      · rw [getElem!_pos dd t (ld ▸ ht)]; exact q _ (List.getElem_mem _)
  rintro ⟨o, s⟩ ⟨a1, a2⟩
  simp only [Std.uncurry_apply_pair]
  step as ⟨o', e'⟩
  subst o'
  simp only [check_eq, bind_tc_ok, decide_eq_true_eq, UScalar.eq_equiv o, show (0#u64).val = 0 from rfl, show o.val = 0 ↔ _ from a1]
  split <;> rename_i fits
  swap
  · simp only [branch_err, bind_tc_ok, GlazeLasting.Setup.Turns.residual, need_neg fits, error_bind, spec_ok]
    exact ⟨rfl, h.names⟩
  simp only [branch_ok, bind_tc_ok, need_pos fits, ok_bind]
  have h' : EndIs { p with handed := none } { e with handed := none } := ⟨h.names, h.next, .none, h.under, h.receiving, h.chooser, h.holder, h.sending⟩
  refine spec_bind (pair_grow (O := O) h' hd w 1#usize (by simp [grower]) _ (by
    rw [deref_val, ← bytes_length, show bytes s.val = _ from a2, flat_length B 64 (by simp [hB, End.str])])) fun ⟨o, p'⟩ q => (spec_ok _).2 ?_
  rw [deref_val, show bytes s.val = _ from a2] at q
  exact q
end Refine.GlazeSamples.Transfers.Turns
