import Refine.GyreHelpedBatch.Statement.Levels
import Refine.GyreHelpedBatch.Proof.Dot
import Refine.GyreHelpedBatch.Proof.Stream
import Refine.GyreHelped.Proof.HandSend
import Refine.GyreHelped.Proof.Key
import GyreHelped.Engine.Proof.Deal.Batch
import GyreHelped.Engine.Proof.Deal.Maps
/-! # Seeds, streams, pads and masks of forms -/
noncomputable section
namespace Refine.GyreHelpedBatch.Forms
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)
open Refine.GyreHelped.Hand (nats_at nats_len strings_at)

section
variable {M s n : ℕ}
theorem cycle_eq (hM : 0 < M) : cycle M s n = (List.range n).map fun t => ⟨(s + t) % M, Nat.mod_lt _ hM⟩ := by
  rw [cycle, ← List.filterMap_eq_map]
  exact List.filterMap_congr fun t _ => dif_pos _
theorem cycle_length (hM : 0 < M) : (cycle M s n).length = n := by simp [cycle_eq hM]
theorem mem_cycle (hn : n ≤ M) (b : Fin M) : b ∈ cycle M s n ↔ b ∈ Deal.within M s n := by
  have hM : 0 < M := b.pos
  have hs : s % M < M := Nat.mod_lt _ hM
  rw [cycle_eq hM, Deal.mem_within, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht : t < n := List.mem_range.1 ht
    dsimp only
    rwa [← Nat.mod_add_mod, Deal.offset_of_add hs (by omega)]
  · intro h
    exact ⟨_, List.mem_range.2 h, Fin.ext (by dsimp only; rw [← Nat.mod_add_mod, Deal.add_of_offset hs b.2])⟩
theorem cycle_nodup (hM : 0 < M) (hn : n ≤ M) : (cycle M s n).Nodup := by
  have hs : s % M < M := Nat.mod_lt _ hM
  rw [cycle_eq hM]
  refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
  have ha : a < n := List.mem_range.1 ha
  have hb : b < n := List.mem_range.1 hb
  have e : (s + a) % M = (s + b) % M := congrArg Fin.val e
  rw [← Deal.offset_of_add hs (show a < M by omega), ← Deal.offset_of_add hs (show b < M by omega), Nat.mod_add_mod,
    Nat.mod_add_mod, e]
theorem cycle_toFinset (hn : n ≤ M) : (cycle M s n).toFinset = Deal.within M s n :=
  Finset.ext fun b => List.mem_toFinset.trans (mem_cycle hn b)
theorem nats_cycle (hM : 0 < M) {l : List Usize} (hl : l.length = n) (h : ∀ t < n, l[t]!.val = (s + t) % M) :
    nats l = (cycle M s n).map (·.val) := by
  rw [cycle_eq hM]
  refine List.ext_getElem (by simp [hl]) fun t a b => ?_
  have ht : t < n := by simpa using b
  have := h t ht
  rw [getElem!_pos _ t (by omega)] at this
  simpa [nats] using this
end
/-- The weight of the node a among the nodes c, at t. -/
def weight {ι : Type} [DecidableEq ι] (pt : ι → Fq) (c : List ι) (t : Fq) (a : ι) : Fq := ∏ b ∈ c.toFinset.erase a, (t - pt b) * (pt a - pt b)⁻¹
theorem weight_sum {ι : Type} [DecidableEq ι] (pt : ι → Fq) {c : List ι} (hc : c.Nodup) (t : Fq) (v : ι → Fq) :
    (c.map fun a => weight pt c t a * v a).sum = (Lagrange.interpolate c.toFinset pt v).eval t := by
  rw [← List.sum_toFinset _ hc]
  simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, weight,
    mul_comm]
theorem weight_helper {M : ℕ} (c : List (Fin M)) (t : Fq) (a : Fin M) : weight helperPt c t a = helperWeight c.toFinset a t := rfl
variable [Wide]
/-- The weights at any targets, for nodes that a list of places names. -/
theorem weights_at {ι : Type} [DecidableEq ι] {pt : ι → Fq} (inj : Function.Injective pt) {c : List ι} (hc : c.Nodup) (hs : Small c) {y}
    (nodes targets : Slice U32) (hn : Holds nodes.val (c.map pt)) (ht : Holds targets.val y) (hy : Small y) :
    pack.weights nodes targets ⦃ r => Rows r.val (y.map fun t => c.map (weight pt c t)) ⦄ := by
  refine spec_mono (weights_all nodes targets hn ht (hc.map inj) (by simpa [GyreHelped.Small] using hs) hy) fun r h => ?_
  convert h using 3 with t
  rw [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  rw [Function.comp, weight, ← prod_image (s := c.toFinset.erase a) (g := pt) (f := fun b => (t - b) * (pt a - b)⁻¹) inj.injOn,
    image_erase inj]
  congr 2
  ext b
  simp
/-- The one row of weights at one target. -/
theorem weights_one {ι : Type} [DecidableEq ι] {pt : ι → Fq} (inj : Function.Injective pt) {c : List ι} (hc : c.Nodup) (hs : Small c) {t} (a : U32)
    (nodes : alloc.vec.Vec U32) (hn : Holds nodes.val (c.map pt)) (ha : Is a t) :
    pack.weights nodes.deref (Array.make 1#usize [a]).to_slice ⦃ r => r.val.length = 1 ∧ Holds r.val[0]!.val (c.map (weight pt c t)) ⦄ :=
  spec_mono (weights_at inj hc hs (y := [t]) _ _ (by rwa [deref_val]) (show [a.val] = [t.val] by rw [ha]) (by simp [GyreHelped.Small]))
    fun _ h => ⟨h.length, h.get (i := 0) (by simp)⟩

theorem seeded_spec (m h a holder : Usize) (helps : Bool) (hm : m.val ≤ 128) (hh : h.val < m.val) (ha : a.val < 2 ^ 32)
    (hj : holder.val < 2 ^ 32) :
    levels.seeded m h a helps holder ⦃ r => nats r.val = (cycle m (if helps then a + 1 else holder) h).map (·.val) ⦄ := by
  have := Wide.max
  unfold levels.seeded levels.seeded_loop
  refine spec_mono (append_loop' _ (fun x => (helps, x)) id
    (fun t (v : Usize) => v.val = ((if helps then a.val + 1 else holder.val) + t) % m.val) _ _ ?_ ?_) ?_
  · intro i it it' x hi e hx
    rw [with_capacity_val] at hx
    simp only [levels.seeded_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    cases helps
    · simp only [Bool.false_eq_true, if_false]
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      step with alloc.vec.Vec.push_spec x c (by simp at hx; omega) as ⟨x', hx'⟩
      exact ⟨c, x', by rw [hc, hb], hx', rfl⟩
    · simp only [if_true]
      step as ⟨b, hb⟩
      step as ⟨b', hb'⟩
      step as ⟨c, hc⟩
      step with alloc.vec.Vec.push_spec x c (by simp at hx; omega) as ⟨x', hx'⟩
      exact ⟨c, x', by rw [hc, hb', hb], hx', rfl⟩
  · intro it it' x e
    simp [levels.seeded_loop.body, e]
  · rintro _ ⟨x, l, rfl, g1, g2, g3⟩
    rw [with_capacity_val, List.nil_append] at g1
    exact g1 ▸ nats_cycle (by omega) g2 g3
theorem mask_seeds_spec (n t a : Usize) (ht : t.val ≤ n.val) (h0 : 1 ≤ t.val) (hn : n.val ≤ 1024) (ha : a.val < 2 ^ 32) :
    levels.mask_seeds n t a ⦃ r => nats r.val = (cycle n a t).map (·.val) ⦄ := by
  have := Wide.max
  unfold levels.mask_seeds levels.mask_seeds_loop
  refine spec_mono (push_loop _ (fun j (v : Usize) => v.val = (a.val + j) % n.val) _ _ rfl ?_ ?_) fun r h => nats_cycle (by omega) h.1 h.2
  · intro i it it' x hi e hx
    simp only [levels.mask_seeds_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨x', hx'⟩
    exact ⟨c, x', by rw [hc, hb], hx', rfl⟩
  · intro it it' x e
    simp [levels.mask_seeds_loop.body, e]
omit [Wide] in
theorem is_seeded_spec {M : ℕ} {c : List (Fin M)} (s : Slice Usize) (hs : nats s.val = c.map (·.val)) (j : Fin M) (j' : Usize)
    (hj : j'.val = j) : levels.is_seeded s j' ⦃ b => b = true ↔ j ∈ c ⦄ := by
  have ls := nats_len hs
  unfold levels.is_seeded levels.is_seeded_loop
  refine index_loop _ (fun k (r : Bool) => r = true ↔ j ∈ c.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro t it it' r ht e hr
    have ht : t.val < c.length := by simpa [ls] using ht
    simp only [levels.is_seeded_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with slice_get s t (by omega) as ⟨x, hx⟩
    have hx : x.val = (c)[t.val].val := hx ▸ nats_at hs ht
    rw [List.take_add_one, List.getElem?_eq_getElem ht]
    split
    · rename_i d
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have : (c)[t.val] = j := Fin.ext (by rw [← hx, d, hj])
      simp [this]
    · rename_i d
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have : j ≠ (c)[t.val] := fun k => d (UScalar.eq_of_val_eq (by rw [hx, hj, k]))
      rw [hr, List.mem_append]
      exact ⟨.inl, fun k => k.resolve_right (by simpa using this)⟩
  · intro it it' r e hr
    simp only [levels.is_seeded_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, List.take_of_length_le (by simp [ls])]
theorem mask_tables_spec {N : ℕ} {c : List (Fin N)} (n : Usize) (hn : n.val = N) (hN : N ≤ 1024) (hc : c.Nodup) (s : Slice Usize)
    (hs : nats s.val = c.map (·.val)) : levels.mask_tables n s ⦃ z rows => Holds z.val (c.map fun b => helperWeight c.toFinset b 0) ∧
      Rows rows.val (ofFn fun j : Fin N => if j ∈ c then [] else c.map fun b => helperWeight c.toFinset b (helperPt j)) ⦄ := by
  have := Wide.max
  have ls := nats_len hs
  have lc : c.length ≤ N := by simpa using hc.length_le_card
  have sc : Small c := by unfold GyreHelped.Small; omega
  unfold levels.mask_tables
  have l0 (v : alloc.vec.Vec U32) (hv : v.val = []) : levels.mask_tables_loop0 ⟨0#usize, s.len⟩ s v ⦃ r => Holds r.val (c.map helperPt) ⦄ := by
    unfold levels.mask_tables_loop0
    refine spec_mono (push_loop _ (fun j r => ∀ h : j < c.length, Is r (helperPt (c)[j])) _ v hv ?_ ?_) fun r h =>
      holds_iff.2 ⟨by simpa [ls] using h.1, fun i hi => by
        have hi : i < c.length := by simpa using hi
        rw [List.getElem_map]; exact h.2 i (by simpa [ls] using hi) hi⟩
    · intro i it it' x hi e hx
      have hi : i.val < c.length := by simpa [ls] using hi
      simp only [levels.mask_tables_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with slice_get s i (by omega) as ⟨a, ha⟩
      have ha : a.val = (c)[i.val].val := ha ▸ nats_at hs hi
      step with point_spec a (by have := (c)[i.val].2; omega) as ⟨p, hp⟩
      step as ⟨x', hx'⟩
      exact ⟨p, x', fun _ => by rwa [ha] at hp, hx', rfl⟩
    · intro it it' x e
      simp [levels.mask_tables_loop0.body, e]
  step with l0 _ (with_capacity_val _) as ⟨nodes, hnodes⟩
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.index_slice_index]
  step with weights_one (Deal.helper_inj hN) hc sc 0#u32 nodes hnodes (show Is 0#u32 0 from rfl) as ⟨w, w1, w2⟩
  step with vec_get w 0#usize (by simp [w1]) as ⟨z, hz⟩
  rw [clone_vec _ fun _ => rfl]
  simp only [bind_tc_ok]
  have l1 (v : alloc.vec.Vec (alloc.vec.Vec U32)) (hv : v.val = []) : levels.mask_tables_loop1 ⟨0#usize, n⟩ s nodes v ⦃ r =>
      Rows r.val (ofFn fun j : Fin N => if j ∈ c then [] else c.map fun b => helperWeight c.toFinset b (helperPt j)) ⦄ := by
    unfold levels.mask_tables_loop1
    refine spec_mono (push_loop _ (fun j (r : alloc.vec.Vec U32) => ∀ h : j < N, Holds r.val (if (⟨j, h⟩ : Fin N) ∈ c then [] else
      c.map fun b => helperWeight c.toFinset b (helperPt (⟨j, h⟩ : Fin N)))) _ v hv ?_ ?_) fun r h =>
      rows_ofFn (h.1.trans hn) fun j => h.2 j (by omega) j.2
    · intro i it it' x hi e hx
      simp only [levels.mask_tables_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift, alloc.vec.Vec.index_slice_index]
      step with is_seeded_spec s hs ⟨i.val, by omega⟩ i rfl as ⟨b, hb⟩
      split
      · rename_i d
        step as ⟨x', hx'⟩
        exact ⟨_, x', fun _ => by rw [if_pos (hb.1 d)]; rfl, hx', rfl⟩
      · rename_i d
        step with point_spec i (by omega) as ⟨p, hp⟩
        step with weights_one (Deal.helper_inj hN) hc sc p nodes hnodes hp as ⟨u, u1, u2⟩
        step with vec_get u 0#usize (by simp [u1]) as ⟨y, hy⟩
        rw [clone_vec _ fun _ => rfl]
        simp only [bind_tc_ok]
        step as ⟨x', hx'⟩
        refine ⟨_, x', fun _ => ?_, hx', rfl⟩
        rw [if_neg fun k => d (hb.2 k), hy]
        simp only [← weight_helper]
        exact u2
    · intro it it' x e
      simp [levels.mask_tables_loop1.body, e]
  step with l1 _ (with_capacity_val _) as ⟨rows, hrows⟩
  exact ⟨by rw [hz]; simpa only [← weight_helper] using w2, hrows⟩
theorem masks : Masks := fun n t a h0 ht hn ha => by
  refine spec_mono (mask_seeds_spec n t a ht h0 hn ha) fun s hs => ⟨hs, fun j j' hj => ?_, ?_⟩
  · exact spec_mono (is_seeded_spec s.slice hs j j' hj) fun b hb => hb.trans (mem_cycle ht j)
  · refine spec_mono (mask_tables_spec n rfl hn (cycle_nodup (by omega) ht) s.slice hs) ?_
    rintro ⟨z, rows⟩ h
    simp only [cycle_toFinset ht, mem_cycle ht] at h
    exact h

/-! ## Streams -/
variable [X : Streams] {O : Oracles} (hX : Draws X O) (key : Array U8 32#usize) (run : Array U8 64#usize) (a b : Usize)
  (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32)
include hX ha hb
theorem stream_spec (what : levels.Use) (l : ℕ) : levels.stream key run what a b ⦃ s =>
    Yields X s fun i => formStream O (bytes key.val) (bytes run.val) a b (Deal.place (formUse l what) (i + 0)) ⦄ := by
  have ca : (UScalar.cast .U32 a).val = a := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt ha
  have cb : (UScalar.cast .U32 b).val = b := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hb
  have core (tag : U8) (n : Slice U8) (s : Slice (Slice U8)) (e2 : tag.val = useByte (formUse l what).tag) (el : bytes n.val = label "forms")
      (e : s.val = [key.to_slice, run.to_slice, (Array.make 1#usize [tag]).to_slice,
        (core.num.U32.to_le_bytes (UScalar.cast .U32 a)).to_slice, (core.num.U32.to_le_bytes (UScalar.cast .U32 b)).to_slice]) :
      hash.stream n s ⦃ s => Yields X s fun i =>
        formStream O (bytes key.val) (bytes run.val) a b (Deal.place (formUse l what) (i + 0)) ⦄ := by
    have ll : n.val.length = 17 := by have := congrArg List.length el; rw [bytes_length] at this; exact this
    refine spec_mono (hX.stream n s ⟨⟨fun c => by simp [c] at ll, by simp [GyreHelped.Small, ll]⟩, ?_⟩) fun r hr => ?_
    · simp only [e, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl | rfl) <;> simp [GyreHelped.Small]
    · simp only [formStream, Deal.place, Nat.unpair_pair, Nat.add_zero, ← e2]
      rw [e, el] at hr
      convert hr using 3
      have (x : U8) : Fin.ofNat 256 x.val = byte x := Fin.ext (Nat.mod_eq_of_lt (by scalar_tac))
      rw [← ca, ← cb, ← u32_to_le, ← u32_to_le]
      simp only [this]
      simp [parts, bytes]
  unfold levels.stream
  simp only [Std.lift, bind_tc_ok]
  refine core _ _ _ ?_ (by decide) rfl
  have lv : useByte (l + 7) = 1 := by unfold useByte; split <;> omega
  cases what <;> simp only [formUse, Deal.Use.tag, lv] <;>
    simp [read_discriminant, levels.Use.read_discriminant, IScalar.hcast_val_eq, useByte]
theorem pad_spec (what : levels.Use) (l : ℕ) (values : Slice U32) {v} (plus : Bool) (hv : Holds values.val v) :
    let st := formStream O (bytes key.val) (bytes run.val) a b
    levels.pad key run what (a, b) values plus ⦃ r => Holds r.val (v.mapIdx fun i y =>
      if plus then y + st (Deal.place (formUse l what) i) else y - st (Deal.place (formUse l what) i)) ⦄ := by
  intro st
  have lv := hv.length
  unfold levels.pad levels.pad_loop
  simp only [Std.uncurry_apply_pair]
  step with stream_spec hX key run a b ha hb what l as ⟨s, hs⟩
  refine index_loop _ (fun k (x : Slice U32 × hash.Stream) => (Yields X x.2 fun i => st (Deal.place (formUse l what) (i + k))) ∧
    x.1.val.length = v.length ∧ ∀ j (hj : j < v.length), Is x.1.val[j]! (if j < k then
      (if plus then v[j] + st (Deal.place (formUse l what) j) else v[j] - st (Deal.place (formUse l what) j)) else v[j]))
    _ _ _ _ (by simp) ⟨hs, lv, fun j hj => by simpa using hv.get hj⟩ ?_ ?_
  · rintro i it it' ⟨x, s⟩ hi e ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    have hi : i.val < v.length := by simpa [lv] using hi
    have old := g3 i.val hi
    rw [if_neg (lt_irrefl _)] at old
    simp only [levels.pad_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with Yields.next (f := fun i => st (Deal.place (formUse l what) i)) g1 as ⟨p, s', f1, f2⟩
    have one : (if plus = true then do let i2 ← Slice.index_usize x i; mldsa.ring.add i2 p
        else do let i2 ← Slice.index_usize x i; mldsa.ring.sub i2 p) ⦃ r => Is r (if plus then
          v[i.val] + st (Deal.place (formUse l what) i.val) else v[i.val] - st (Deal.place (formUse l what) i.val)) ⦄ := by
      split
      · step with slice_get x i (by omega) as ⟨y, hy⟩
        exact add_is (hy ▸ old) f1
      · step with slice_get x i (by omega) as ⟨y, hy⟩
        exact sub_is (hy ▸ old) f1
    step with one as ⟨y, hy⟩
    step as ⟨x', hx'⟩
    refine ⟨_, rfl, f2, by simp [hx', g2], fun j hj => ?_⟩
    dsimp only
    rw [hx', Slice.set_val_eq, get_set (by omega)]
    by_cases c : j = i.val
    · subst c; rwa [if_pos rfl, if_pos (Nat.lt_succ_self _)]
    · rw [if_neg c, if_congr (show j < i.val + 1 ↔ j < i.val by omega) rfl rfl]; exact g3 j hj
  · rintro it it' ⟨x, s⟩ e ⟨_, g2, g3⟩
    simp only [levels.pad_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, holds_iff.2 ⟨by simpa using g2, fun j hj => ?_⟩⟩
    have hj : j < v.length := by simpa using hj
    have := g3 j hj
    rw [if_pos (by simpa [lv] using hj)] at this
    rwa [List.getElem_mapIdx]
omit hX ha hb [Wide] X in
theorem inTurn_succ (l n : ℕ) (f) : inTurn l (n + 1) f = inTurn l n f ++ [f n .share] ++ [f n (.level l)] := by
  simp [inTurn, List.range_succ, Deal.forms]
omit hX ha hb [Wide] X in
theorem inTurn_length (l n : ℕ) (f) : (inTurn l n f).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [inTurn_succ]; simp [ih]; omega
theorem from_streams_spec (n : Usize) (l : ℕ) (hn : n.val < 2 ^ 30) : levels.from_streams key run (a, b) n ⦃ r =>
    Holds r.val (inTurn l n fun c f => formStream O (bytes key.val) (bytes run.val) a b (Deal.place f.use c)) ⦄ := by
  have := Wide.max
  unfold levels.from_streams levels.from_streams_loop
  simp only [Std.uncurry_apply_pair]
  step with stream_spec hX key run a b ha hb .Share l as ⟨s, hs⟩
  step with stream_spec hX key run a b ha hb .Level l as ⟨u, hu⟩
  step as ⟨k, hk⟩
  generalize formStream O (bytes key.val) (bytes run.val) a b = st at *
  refine index_loop _ (fun k (x : hash.Stream × hash.Stream × alloc.vec.Vec U32) => (Yields X x.1 fun i => st (Deal.place .share (i + k))) ∧
    (Yields X x.2.1 fun i => st (Deal.place (.level l) (i + k))) ∧ Holds x.2.2.val (inTurn l k fun c f => st (Deal.place f.use c)))
    _ _ _ _ (by simp) ⟨hs, hu, rfl⟩ ?_ ?_
  · rintro i it it' ⟨s, u, o⟩ hi e ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    have lo := g3.length
    rw [inTurn_length] at lo
    simp only [levels.from_streams_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with Yields.next (f := fun i => st (Deal.place .share i)) g1 as ⟨p, s', f1, f2⟩
    step as ⟨o1, h1⟩
    step with Yields.next (f := fun i => st (Deal.place (.level l) i)) g2 as ⟨p', u', f3, f4⟩
    step with alloc.vec.Vec.push_spec o1 p' (by rw [h1, List.length_append, List.length_singleton]; omega) as ⟨o2, h2⟩
    exact ⟨_, rfl, f2, f4, by dsimp only; rw [h2, h1, inTurn_succ]; exact (g3.push f1).push f3⟩
  · rintro it it' ⟨s, u, o⟩ e g
    simp only [levels.from_streams_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, g.2.2⟩
end Refine.GyreHelpedBatch.Forms
