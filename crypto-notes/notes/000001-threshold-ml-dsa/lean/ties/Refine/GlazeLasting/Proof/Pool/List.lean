import Refine.GlazeLasting.Proof.Pool.Send
import Refine.GlazeLasting.Proof.Pool.Fill
import Refine.GlazeJoined.Proof.Pool.List
/-! # List and Roots -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs
open Glaze (Runs.step Runs.bind Runs.map Runs.some)
open Relation (Short blockOf leafOf LeafOk)
open Strings (front)
open GlazeJoined.Pooled.Sn (runs_each head_spec)

theorem short_val : strings.SHORT = 48#usize := by unfold strings.SHORT; rfl
theorem short_front {d x} (h : Short d x) : front d = x := by
  rw [front, h.1, List.take_append_of_le_length h.2.ge, List.take_of_length_le h.2.le]
theorem shorts_front {v : List GlazeJoined.Digest} {l} (h : List.Forall₂ Short v l) : v.map front = l ∧ ∀ y ∈ l, y.length = 48 := by
  induction h with
  | nil => exact ⟨rfl, nofun⟩
  | cons p _ ih => exact ⟨by rw [List.map_cons, short_front p, ih.1], List.forall_mem_cons.2 ⟨p.2, ih.2⟩⟩
theorem short_of {d : GlazeJoined.Digest} {x} (h : bytes d.val = x ++ zeros 16) (l : x.length = 48) : Short d x := ⟨by rw [GlazeJoined.Padded, h, l], l⟩
theorem head48 {d x} (h : Short d x) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) d ⟨48#usize⟩
    ⦃ s => bytes s.val = x ∧ s.val.length = 48 ⦄ := head_spec h.1 (n := 48#usize) h.2 (by simp)

variable [Ext] (w : Words64) [Requests] [Strings.Laws] [Tossed.Laws] [Relation.Leaves] {R} [Relation.Proves R] [Relation.Fixes R]
  {r : pool.Run} {ρ : Run} (h : Reads r ρ) (K : glaze_joined.keys.Key) (ν) (hk : Small 31 (ip K.tested.kappa))
/-- The lengths that List reads. -/
structure Drawn (ρ : Run) : Prop where
  (place : ρ.place < ρ.size) (seeds : ρ.seeds.length = ρ.ask.L.blocks) (mu : ρ.mu.length = ρ.ask.L.blocks) (e : ρ.e.length = ρ.ask.L.coins)
include w h
theorem leaves_runs (d : Drawn ρ) (b : Usize) (hb : b.val < ρ.ask.L.blocks) {x} (hx : blockOf x = ρ.block (keyWith K ν) b.val) :
    Runs (r.leaves x b) (ρ.leavesOf (keyWith K ν) b.val) fun v l => List.Forall₂ Short v.val l ∧ l.length = ρ.ask.L.per := by
  have big : Usize.max = 2 ^ 64 - 1 := wide w
  have fit := h.request.fits.layout
  have := fit.coins_le'
  have per := h.request.layout.per
  have room : (b.val + 1) * ρ.ask.L.per ≤ ρ.ask.L.coins := by rw [Layout.coins, mul_comm ρ.ask.L.per]; exact Nat.mul_le_mul_right _ hb
  have split : (b.val + 1) * ρ.ask.L.per = b.val * ρ.ask.L.per + ρ.ask.L.per := by ring
  have := fit.blocks_le
  have le : r.listed.e.val.length = ρ.ask.L.coins := by rw [← d.e, ← h.e.2, List.length_map]
  have lm : r.listed.mu.val.length = ρ.ask.L.blocks := by rw [← d.mu, ← h.mu.1, List.length_map]
  unfold pool.Run.leaves Run.leavesOf
  rw [← hx]
  refine Runs.step (spec_mono (Usize.mul_spec (by rw [per]; omega)) fun i1 h1 => Runs.step (spec_mono (Usize.add_spec (by simp; omega)) fun i2 h2 =>
    Runs.step (spec_mono (Usize.mul_spec (by rw [per, h2]; simp; omega)) fun i3 h3 => ?_)))
  rw [per] at h1 h3; rw [h2] at h3
  simp only [← h1]
  refine Runs.bind (Q := fun (v : relation.Block × alloc.vec.Vec relation.Pre) t => v.1 = x ∧ v.2.val.map leafOf = t ∧ (∀ y ∈ v.2.val, LeafOk y) ∧
    t.length = ρ.ask.L.per) ?_ ?_
  · unfold pool.Run.leaves_loop
    refine runs_each _ _ (fun (v : alloc.vec.Vec relation.Pre) t => v.val.map leafOf = t ∧ ∀ y ∈ v.val, LeafOk y) _ _ _ _ (by simp at h3; omega) _
      ⟨rfl, nofun⟩ (fun i it it' v t hi ht e ⟨p1, p2⟩ => ?_) fun it it' v t e ht p => ?_
    · simp only [pool.Run.leaves_loop.body, e, bind_tc_ok, Std.lift, Std.uncurry_apply_pair]
      have lt : i.val < r.listed.e.val.length := by omega
      have run := Strings.Laws.fixed x.context.to_slice x.seed i (by simp)
      rw [to_slice_val] at run
      refine Runs.map run fun f y _ ⟨f1, f2⟩ => ?_
      subst f1
      obtain ⟨-, -, g1, g2, g3, g4⟩ := f2
      simp only [vec_at _ lt, vec_at _ (show b.val < r.listed.mu.val.length by omega), bind_tc_ok]
      have m1 : r.listed.e.val[i.val]! ∈ r.listed.e.val := by rw [getElem!_pos r.listed.e.val i.val lt]; exact List.getElem_mem _
      have m2 : r.listed.mu.val[b.val]! ∈ r.listed.mu.val := by rw [getElem!_pos r.listed.mu.val b.val (by omega)]; exact List.getElem_mem _
      refine spec_bind (Strings.Laws.pre f _ _ (by simpa [Glaze.fixedOf] using g1) (fun v hv => g2 _ (List.mem_map_of_mem hv))
        (lt_trans g3 (by norm_num)) (lt_trans g4 (by norm_num)) (List.forall_mem_cons.2 ⟨h.e.1 _ m1, h.mu.2 _ m2⟩)) fun p hp => ?_
      have : v.val.length = t.length := by rw [← p1, List.length_map]
      refine spec_bind (alloc.vec.Vec.push_spec v p (by have := fit.per_le; omega)) fun v' hv' => ?_
      rw [Glaze.vec_zeroize _ 0#i128 fun _ => rfl, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [hv', List.map_append, p1, List.map_singleton, hp.1, ← h.e.2, ← h.mu.1]
        simp [Glaze.fixedOf, lt, show b.val < r.listed.mu.val.length by omega]
      · intro y hy; rw [hv'] at hy
        exact (List.mem_append.1 hy).elim (p2 y) fun q => List.mem_singleton.1 q ▸ hp.2
    · simp only [pool.Run.leaves_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, p.1, p.2, ht⟩
  rintro ⟨x', pre⟩ held - ⟨e', q1, q2, q3⟩
  obtain rfl : x = x' := e'.symm
  have lp : pre.val.length = ρ.ask.L.per := by rw [← q3, ← q1, List.length_map]
  have sh : pool.shape r.request.tossed = ok (if ρ.ask.tossed then relation.TOSSED else relation.PLAIN) := by
    rw [h.request.tossed, pool.shape]; split <;> rfl
  simp only [sh, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
  refine Runs.step (spec_mono (Usize.mul_spec (by rw [per]; omega)) fun i4 h4 => ?_)
  rw [per, ← h1] at h4
  have cast : (UScalar.cast .U64 i4).val = i1.val := by rw [UScalar.cast_val_eq, h4]; exact Nat.mod_eq_of_lt (by simp; omega)
  have c := Relation.Leaves.leaves ρ.ask.tossed x (UScalar.cast .U64 i4) pre.deref (by simp [cast, lp]; omega) (by simpa using q2)
  rw [cast, deref_val, show pre.val.map leafOf = held from q1] at c
  exact c.mono fun v l _ hl => ⟨hl.1, by rw [hl.2]; simpa using lp⟩
include hk
theorem node_runs (d : Drawn ρ) (b : Usize) (hb : b.val < ρ.ask.L.blocks) (roots : ρ.ask.tossed → ρ.roots.length = ρ.size * ρ.ask.entry)
    (few : ρ.leaves.length < 2 ^ 20 ∧ ρ.caps.length < 2 ^ 20 ∧ ρ.halves.length < 2 ^ 20) :
    Runs (r.node K b) (ρ.node R (keyWith K ν) b.val) fun x y => Short x.1 y.1 ∧ y.2.2.length = 48 * ρ.ask.L.per ∧ (ρ.ask.tossed → y.2.1.length = 48) ∧
      Reads x.2 { ρ with leaves := ρ.leaves ++ [y.2.2], caps := if ρ.ask.tossed then ρ.caps else ρ.caps ++ [y.2.1]
                         halves := if ρ.ask.tossed then ρ.halves ++ y.2.1 else ρ.halves } := by
  have big := usize_big
  have fit := h.request.fits.layout
  have := fit.per_le; have := fit.1; have := fit.blocks_le; have en := h.request.fits.entry; have sz : ρ.size ≤ 32 := h.request.fits.size.2
  have l1 : r.listed.leaves.val.length = ρ.leaves.length := by rw [← h.kept.2.2, owned, List.length_map]
  have l2 : r.listed.caps.val.length = ρ.caps.length := by rw [← h.kept.2.1, owned, List.length_map]
  have l3 : r.listed.halves.val.length = ρ.halves.length := by rw [← h.heard.2.2.2, text, bytes_length]
  unfold pool.Run.node Run.node
  refine Runs.step (spec_mono (block_spec w h d.place d.seeds K ν hk b hb) fun x hx => ?_)
  refine Runs.bind (leaves_runs w h K ν d b hb hx) fun lv l _ ⟨hl, ll⟩ => ?_
  obtain ⟨us, each⟩ := shorts_front hl
  have lv' : lv.val.length = ρ.ask.L.per := hl.length_eq.trans ll
  simp only [Std.lift, bind_tc_ok, ← hx]
  refine Runs.step (spec_mono (Strings.Laws.rootAndPath x.context.to_slice lv.deref 0#usize (by simp) (by simp [lv']; omega) (by simp [lv']; omega))
    fun ⟨o, _⟩ ⟨ho, _⟩ => ?_)
  refine Runs.step (spec_mono (Strings.Laws.packed lv.deref (by simp [lv']; omega)) fun v hv => ?_)
  refine Runs.step (spec_mono (alloc.vec.Vec.push_spec _ v (by omega)) fun v1 hv1 => ?_)
  simp only [deref_val, to_slice_val, us] at ho hv
  have fl : text v = l.flatten := by rw [hv, List.flatMap_def, us]
  have lf : l.flatten.length = 48 * ρ.ask.L.per := by rw [List.length_flatten, List.map_congr_left each]; simp [ll, mul_comm]
  have kept : owned v1.val = ρ.leaves ++ [l.flatten] := by rw [hv1, ← h.kept.2.2, ← fl]; simp [owned, text]
  have ctx : (blockOf x).context = bytes x.context.val := rfl
  rw [h.request.tossed]
  split <;> rename_i t <;> simp only [t, if_true, if_false, Bool.false_eq_true, ctx, ← ho]
  · have room : (ρ.place + 1) * ρ.ask.entry ≤ ρ.size * ρ.ask.entry := Nat.mul_le_mul_right _ d.place
    have top : ρ.size * ρ.ask.entry ≤ 32 * 2 ^ 18 := Nat.mul_le_mul sz en.2
    have split : (ρ.place + 1) * ρ.ask.entry = ρ.ask.entry * ρ.place + ρ.ask.entry := by ring
    have inside : 48 * b.val + 48 ≤ ρ.ask.entry := by unfold Ask.entry; omega
    have lr : r.listed.roots.val.length = ρ.size * ρ.ask.entry := by rw [← roots t, ← h.heard.2.1, text, bytes_length]
    refine Runs.step (spec_mono (Requests.counts h.request).2.2.2.2.1 fun i hi => Runs.step (spec_mono (Usize.mul_spec (by rw [hi, h.numbers.2.1]; omega)) fun i1 h1 => ?_))
    rw [hi, h.numbers.2.1] at h1
    simp only [short_val]
    refine Runs.step (spec_mono (Usize.mul_spec (by simp; omega)) fun i2 h2 => Runs.step (spec_mono (Usize.add_spec (by simp at h2; omega)) fun pos h3 =>
      Runs.step (spec_mono (Usize.add_spec (by simp at h2 h3 ⊢; omega)) fun i3 h4 => ?_)))
    simp at h2 h3 h4
    refine Runs.step (spec_mono (MoulinUnaided.Wire.vec_range r.listed.roots (by omega) (by omega)) fun s3 hs3 => ?_)
    have e3 : bytes s3.val = ρ.entryOf ρ.roots ρ.place b.val := by
      rw [hs3, ← text, h.heard.2.1, Run.entryOf, show i3.val - pos.val = 48 by omega, show pos.val = ρ.ask.entry * ρ.place + 48 * b.val by omega]
    have l3' : s3.val.length = 48 := by have := congrArg List.length hs3; simp at this; omega
    refine Runs.step (spec_mono (Strings.Laws.shorts s3) fun v2 hv2 => ?_)
    have one : cut 48 (s3.length / 48) (bytes s3.val) = [bytes s3.val] := by
      simp [cut, Slice.length, l3', List.take_of_length_le]
    rw [one, e3] at hv2
    obtain ⟨root, e2, hroot⟩ : ∃ a, v2.val = [a] ∧ Short a (ρ.entryOf ρ.roots ρ.place b.val) := by
      generalize v2.val = z at hv2
      cases hv2 with | cons p q => cases q; exact ⟨_, rfl, p⟩
    rw [vec_at _ (by simp [e2]), bind_tc_ok, show v2.val[(0#usize).val]! = root by simp [e2]]
    have c := Relation.Leaves.coefficients r.listed.early x.context.to_slice (by simp)
    rw [h.heard.2.2.1, to_slice_val] at c
    refine Runs.bind c fun g γ _ hg => Runs.bind (Relation.Fixes.digest x root _ g.deref γ hroot (by simpa using hg)) fun a dg _ ha => Runs.some ?_
    refine spec_bind (Tossed.Laws.half x.context.to_slice a o (by simp)) fun half hh => ?_
    rw [to_slice_val, ← front, ← front, short_front ha] at hh
    have sh := short_of hh (GlazeJoined.short_length ..)
    refine spec_bind (head48 sh) fun s7 ⟨h7, l7⟩ => ?_
    step as ⟨v3, hv3⟩
    refine spec_bind (head48 sh) fun s9 ⟨h9, l9⟩ => spec_bind (Tossed.Laws.callSecret x.context.to_slice x.seed (by simp)) fun z hz => ?_
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice.index]
    refine spec_bind (Tossed.Laws.node x.context.to_slice s9 _ (by simp) (by simp [l9]) (by simp)) fun nd hnd => (spec_ok _).2 ?_
    rw [to_slice_val, h9, to_slice_val, hz, to_slice_val] at hnd
    exact ⟨short_of hnd (GlazeJoined.short_length ..), lf, by simpa using sh.2, { h with
      kept := ⟨h.kept.1, h.kept.2.1, kept⟩
      heard := ⟨h.heard.1, h.heard.2.1, h.heard.2.2.1, by rw [text, hv3, bytes_append, h7, ← h.heard.2.2.2]; rfl⟩ }⟩
  · refine Runs.bind (Relation.Proves.commit x) fun ⟨dg, cap⟩ ⟨y1, y2⟩ _ ⟨d1, d2⟩ => Runs.some ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ cap (by omega)) fun v2 hv2 => spec_bind (Strings.Laws.node x.context.to_slice dg o (by simp)) fun nd hnd => ?_
    rw [to_slice_val, short_front d1] at hnd
    exact (spec_ok _).2 ⟨hnd, lf, nofun, { h with kept := ⟨h.kept.1, by rw [hv2, ← h.kept.2.1]; simpa [owned, text] using d2, kept⟩ }⟩
theorem listing_runs (d : Drawn ρ) (roots : ρ.ask.tossed → ρ.roots.length = ρ.size * ρ.ask.entry)
    (fresh : ρ.leaves = [] ∧ ρ.halves = [] ∧ if ρ.ask.tossed then ρ.caps.length = ρ.ask.L.blocks else ρ.caps = []) :
    Runs (r.list K) (ρ.listing R (keyWith K ν)) fun x y => text x.1 = y.1 ∧ y.1.length = ρ.ask.entry ∧ Reads x.2 y.2 ∧
      ∃ leaves caps halves, y.2 = { ρ with leaves, caps, halves } ∧ leaves.length = ρ.ask.L.blocks ∧ (∀ v ∈ leaves, v.length = 48 * ρ.ask.L.per) ∧
        caps.length = ρ.ask.L.blocks ∧ (ρ.ask.tossed → caps = ρ.caps) ∧ halves.length = if ρ.ask.tossed then 48 * ρ.ask.L.blocks else 0 := by
  have big := usize_big
  have := h.request.fits.layout.blocks_le
  let on (t : List (Bytes × Bytes × Bytes)) : Run :=
    { ρ with leaves := t.map (·.2.2), caps := if ρ.ask.tossed then ρ.caps else t.map (·.2.1), halves := if ρ.ask.tossed then (t.map (·.2.1)).flatten else [] }
  let I (s : pool.Run × alloc.vec.Vec U8) (t : List (Bytes × Bytes × Bytes)) := Reads s.1 (on t) ∧ text s.2 = t.flatMap (·.1) ∧
    s.2.val.length = 48 * t.length ∧ (∀ y ∈ t, y.2.2.length = 48 * ρ.ask.L.per) ∧ (ρ.ask.tossed → (t.map (·.2.1)).flatten.length = 48 * t.length)
  have zero : on [] = ρ := by
    obtain ⟨a, b, c⟩ := fresh
    simp only [on, List.map_nil, List.flatten_nil, ite_self]
    rw [show (if ρ.ask.tossed then ρ.caps else []) = ρ.caps by split <;> simp_all]
    cases ρ; cases a; cases b; rfl
  unfold pool.Run.list Run.listing
  refine Runs.step (spec_mono (size_spec w h) fun i _ => ?_)
  simp only [pool.Run.blocks, bind_tc_ok]
  refine Runs.bind (Q := fun s t => I s t ∧ t.length = ρ.ask.L.blocks) ?_ ?_
  · unfold pool.Run.list_loop
    rw [List.range_eq_range']
    refine runs_each _ _ I _ 0#usize _ _ (by simp [h.request.layout.blocks]) _ ⟨zero ▸ h, rfl, rfl, nofun, fun _ => rfl⟩
      (fun b it it' ⟨s, v⟩ t hb ht e ⟨p1, p2, p3, p4, p5⟩ => ?_) fun it it' ⟨s, v⟩ t e ht p => ?_
    · simp only [pool.Run.list_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, short_val]
      have run := node_runs w p1 K ν hk (R := R) ⟨d.place, d.seeds, d.mu, d.e⟩ b (by simp at hb; simp only [on]; omega) roots
        ⟨by simp [on]; omega, by have := fresh.2.2; simp only [on]; split <;> simp_all <;> omega,
          by simp only [on]; split <;> [(rw [p5 ‹_›]; omega); simp]⟩
      rw [← bind_pure (Run.node _ _ _ _)]
      refine Runs.bind run fun ⟨a, s'⟩ y _ ⟨q1, q2, q3, q4⟩ => Runs.some ?_
      refine spec_bind (head48 q1) fun u ⟨hu, lu⟩ => ?_
      dsimp only at p2 p3
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, ?_, by rw [List.flatMap_append, ← p2, text, hv', bytes_append, hu]; simp [text], by simp [hv', p3, lu]; omega,
        fun z hz => (List.mem_append.1 hz).elim (p4 z) fun q => List.mem_singleton.1 q ▸ q2, fun c => ?_⟩
      · convert q4 using 1
        simp only [on]; split <;> simp
      · rw [List.map_append, List.flatten_append, List.length_append, p5 c]; simp [q3 c]; omega
    · simp only [pool.Run.list_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, p, ht⟩
  rintro ⟨s, v⟩ t - ⟨⟨p1, p2, p3, p4, p5⟩, lt⟩
  dsimp only at p1 p2 p3
  refine Runs.some ?_
  simp only [sid_eq p1, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
  refine spec_bind (party_spec w p1 d.place) fun j ⟨hj, _⟩ => ?_
  step as ⟨a, ha⟩
  have ea : bytes a.val = ρ.secrets.1 := by have := List.getElem_of_eq p1.secrets (i := 0) (by simp [strs]); simpa [strs, ha] using this
  refine spec_bind (Strings.Laws.tossCommit _ j a.to_slice (by simp)) fun c hc => ?_
  rw [sid_bytes p1, hj, to_slice_val, ea] at hc
  step as ⟨v', hv'⟩
  have e : text v' = t.flatMap (·.1) ++ Strings.tossCommit cshake ρ.sid ρ.party ρ.secrets.1 := by
    rw [text, hv', bytes_append, to_slice_val, hc, ← p2]; rfl
  refine ⟨e, by rw [← e, text, bytes_length, hv']; simp [p3, lt, Ask.entry], p1, _, _, _, rfl, by simp [lt], by simpa using fun a b c m => p4 _ m, ?_,
    fun c => if_pos c, ?_⟩
  · have := fresh.2.2; split <;> simp_all
  · split <;> [(rw [p5 ‹_›, lt]); rfl]
theorem rooting_runs (d : Drawn ρ) (fresh : ρ.caps = []) :
    Runs (r.roots K) (ρ.rooting R (keyWith K ν)) fun x y => text x.1 = y.1 ∧ y.1.length = ρ.ask.entry ∧ Reads x.2 y.2 ∧
      ∃ caps, y.2 = { ρ with caps } ∧ caps.length = ρ.ask.L.blocks := by
  have big := usize_big
  have := h.request.fits.layout.blocks_le
  let I (s : pool.Run × alloc.vec.Vec U8) (t : List (Bytes × Bytes)) := Reads s.1 { ρ with caps := t.map (·.2) } ∧ text s.2 = t.flatMap (·.1) ∧
    s.2.val.length = 48 * t.length
  unfold pool.Run.roots Run.rooting
  refine Runs.step (spec_mono (size_spec w h) fun i _ => ?_)
  simp only [pool.Run.blocks, bind_tc_ok]
  refine Runs.bind (Q := fun s t => I s t ∧ t.length = ρ.ask.L.blocks) ?_ ?_
  · unfold pool.Run.roots_loop
    rw [List.range_eq_range']
    refine runs_each _ _ I _ 0#usize _ _ (by simp [h.request.layout.blocks]) _ ⟨by simpa only [List.map_nil, ← fresh] using h, rfl, rfl⟩
      (fun b it it' ⟨s, v⟩ t hb ht e ⟨p1, p2, p3⟩ => ?_) fun it it' ⟨s, v⟩ t e ht p => ?_
    · simp only [pool.Run.roots_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, short_val, pool.Run.root, LawfulMonad.bind_assoc]
      dsimp only at p1 p2 p3
      refine Runs.step (spec_mono (block_spec w p1 d.place d.seeds K ν hk b (by simp at hb; dsimp only; omega)) fun x hx => ?_)
      rw [← bind_pure (R.root _), show ρ.block (keyWith K ν) b.val = blockOf x from hx.symm]
      refine Runs.bind (Relation.Fixes.root x) fun ⟨a, cap⟩ y _ ⟨q1, q2⟩ => Runs.some ?_
      have lc : s.listed.caps.val.length = t.length := by simpa [owned] using congrArg List.length p1.kept.2.1
      simp only [Std.uncurry_apply_pair, LawfulMonad.bind_assoc, bind_tc_ok]
      refine spec_bind (alloc.vec.Vec.push_spec _ cap (by omega)) fun c hc => ?_
      refine spec_bind (head48 q1) fun u ⟨hu, lu⟩ => ?_
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, { p1 with kept := ⟨p1.kept.1, by
          show owned c.val = (t ++ [y]).map (·.2)
          rw [hc, List.map_append, ← show owned s.listed.caps.val = t.map (·.2) from p1.kept.2.1]; simpa [owned, text] using q2, p1.kept.2.2⟩ },
        by rw [List.flatMap_append, ← p2, text, hv', bytes_append, hu]; simp [text], by simp [hv', p3, lu]; omega⟩
    · simp only [pool.Run.roots_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, p, ht⟩
  rintro ⟨s, v⟩ t - ⟨⟨p1, p2, p3⟩, lt⟩
  dsimp only at p1 p2 p3
  refine Runs.some ?_
  simp only [sid_eq p1, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
  refine spec_bind (party_spec w p1 d.place) fun j ⟨hj, _⟩ => ?_
  step as ⟨a, ha⟩
  have ea : bytes a.val = ρ.secrets.2 := by have := List.getElem_of_eq p1.secrets (i := 1) (by simp [strs]); simpa [strs, ha] using this
  refine spec_bind (Tossed.Laws.earlyCommit _ j a.to_slice (by simp)) fun c hc => ?_
  rw [sid_bytes p1, hj, to_slice_val, ea] at hc
  step as ⟨v', hv'⟩
  have e : text v' = t.flatMap (·.1) ++ Tossed.earlyCommit cshake ρ.sid ρ.party ρ.secrets.2 := by
    rw [text, hv', bytes_append, to_slice_val, hc, ← p2]; rfl
  exact ⟨e, by rw [← e, text, bytes_length, hv']; simp [p3, lt, Ask.entry], p1, _, rfl, by simp [lt]⟩
end Refine.GlazeLasting.Pool
