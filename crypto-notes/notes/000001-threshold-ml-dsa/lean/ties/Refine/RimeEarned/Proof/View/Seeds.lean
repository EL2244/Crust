import Refine.RimeEarned.Proof.Bits
import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Frame
/-! # Low and High -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Seeds
open Basics
variable {T : Type}
theorem try_ok (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : Res T) = ok (.Continue v) := rfl
theorem try_err (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res T) = ok (.Break (.Err e)) := rfl
theorem passed_on (e : Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
theorem slice_part (s : Slice T) (a b : Usize) (n : ℕ) (h : b.val = a.val + n) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ y => y.val = part s.val a.val n ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ s (by show a.val ≤ b.val; omega) hb) fun _ e => by
    rw [e.1, List.slice, part]; simp [h]
theorem vec_part (s : alloc.vec.Vec T) (a b : Usize) (n : ℕ) (h : b.val = a.val + n) (hb : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ y => y.val = part s.val a.val n ⦄ :=
  slice_part s.slice a b n h hb
theorem vec_from (s : alloc.vec.Vec T) (a : Usize) (ha : a.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ y => y.val = s.val.drop a.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ s.slice ha) fun _ e => e.1
theorem part_length (l : List T) (a n : ℕ) (h : a + n ≤ l.length) : (part l a n).length = n := by simp [part]; omega
theorem head_spec (b : Slice U8) (h : 64 ≤ b.val.length) : view.head b ⦃ a => a.val = b.val.take 64 ⦄ := by
  unfold view.head
  step as ⟨s, back, hs, hback⟩
  step as ⟨s1, h1, h1'⟩
  have l0 : s.val.length = 64 := by rw [hs]; simp
  have l1 : s1.val.length = 64 := by rw [h1, List.slice]; simp; omega
  step as ⟨s2, h2⟩
  step as ⟨r, hr⟩
  rw [hr, hback, h2, Array.from_slice_val _ _ l1, h1, List.slice]
  simp
theorem nats_part {ty} (l : List (UScalar ty)) (a n : ℕ) : nats (part l a n) = part (nats l) a n := by
  simp [part, nats, List.map_take, List.map_drop]
theorem merged_spec (zero rest : Slice U8) (k n : Usize) (hk : k.val ≤ 129) (hn : n.val ≤ 1792) (h0 : zero.val.length = 256 * k.val)
    (h1 : rest.val.length = n.val * k.val) : view.merged zero rest k n ⦃ r => nats r.val =
      (List.range k.val).flatMap fun j => part (nats zero.val) (256 * j) 256 ++ part (nats rest.val) (n.val * j) n.val ⦄ := by
  have := @usize_big
  unfold view.merged
  step as ⟨i0, h'⟩
  have : i0.val * k.val ≤ 2048 * 129 := Nat.mul_le_mul (by omega) hk
  step as ⟨i1, h⟩
  step as ⟨out, eo⟩
  unfold view.merged_loop
  refine index_loop _ (fun m (o : alloc.vec.Vec U8) => o.val.length ≤ 2048 * m ∧ nats o.val =
    (List.range m).flatMap fun j => part (nats zero.val) (256 * j) 256 ++ part (nats rest.val) (n.val * j) n.val) _ _ _ _ (by simp)
    ⟨by rw [eo]; simp, by rw [eo]; simp [nats]⟩ ?_ ?_
  · rintro j it it' o hj e ⟨lo, eo⟩
    have hj : j.val < k.val := hj
    have b1 : n.val * (j.val + 1) ≤ n.val * k.val := Nat.mul_le_mul_left _ hj
    have b2 : n.val * k.val ≤ 1792 * 129 := Nat.mul_le_mul hn hk
    have b3 : n.val * (j.val + 1) = n.val * j.val + n.val := Nat.mul_succ ..
    simp only [view.merged_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    refine spec_bind (slice_part zero i i2 256 (by omega) (by omega)) fun s es => ?_
    have ls : s.val.length = 256 := by rw [es]; exact part_length _ _ _ (by omega)
    refine spec_bind (extend_spec o s (by omega)) fun v ev => ?_
    step as ⟨i5, h5⟩
    step as ⟨i8, h8⟩
    have b4 : n.val * i8.val = n.val * j.val + n.val := by rw [h8, b3]
    step as ⟨i9, h9⟩
    refine spec_bind (slice_part rest i5 i9 n.val (by omega) (by omega)) fun s1 es1 => ?_
    have ls1 : s1.val.length = n.val := by rw [es1]; exact part_length _ _ _ (by omega)
    have lv : v.val.length = o.val.length + 256 := by rw [ev, List.length_append, ls]
    refine spec_bind (extend_spec v s1 (by omega)) fun v1 ev1 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [ev1, List.length_append]; omega
    · rw [ev1, ev, nats_append, nats_append, eo, es, es1, nats_part, nats_part, hi, h5, List.range_succ, List.flatMap_append,
        List.flatMap_singleton, List.append_assoc]
  · rintro it it' o e ⟨-, eo⟩
    simp only [view.merged_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, eo⟩
/-- Blocks of n values, each below the bound of its place. -/
theorem blocks {B : ℕ → ℕ} (n : ℕ) (f : ℕ → List ℕ) (K : ℕ) (hf : ∀ j < K, (f j).length = n ∧ ∀ i < n, (f j)[i]! < B i) :
    ((List.range K).flatMap f).length = n * K ∧ ∀ p < n * K, ((List.range K).flatMap f)[p]! < B (p % n) := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨l, b⟩ := ih fun j hj => hf j (by omega)
    obtain ⟨l', b'⟩ := hf K (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Nat.mul_succ]
    refine ⟨by rw [List.length_append, l, l'], fun p hp => ?_⟩
    rw [List.getElem!_eq_getElem?_getD]
    by_cases c : p < n * K
    · rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; exact b p c
    · have e : p % n = p - n * K := by
        rw [← Nat.mod_eq_of_lt (show p - n * K < n by omega), ← Nat.add_mul_mod_self_left (p - n * K) n K]; congr 1; omega
      rw [List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD, l, e]
      exact b' _ (by omega)
end Seeds
open Seeds Basics

theorem Seeds.low_spec (C : Laws φ) (h : IsGroup gx g) (l : U16) (sd : Slice U8) (hs : sd.length = 48) : view.low gx l sd
    ⦃ r => Gives (fun u z => bytes u.cm.val = z.1 ∧ nats u.pads.val = z.2) r (must .nobody (g.low φ l.val (bytes sd.val))) ⦄ := by
  have z := h.row.sizes
  have zK := z.K; have zL := z.L; have zL0 := z.L0; have eK := h.row.k; have eL := h.row.l; have eL0 := h.row.l0
  have zP := z.nP; have zk := z.k
  have := @usize_big
  unfold view.low
  refine spec_bind (scored_spec h.row) fun i0 hi0 => ?_
  step as ⟨i1, hi1⟩
  have hi1 : i1.val = g.ρ.nP - 256 := by omega
  step as ⟨n0, hn0⟩
  have bn : i1.val * gx.row.k.val ≤ 1792 * 129 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨n, hn⟩
  have bn' : n.val ≤ 1792 * 129 := hn ▸ bn
  rw [hi1, eK] at hn
  rw [eK] at hn0
  refine spec_bind (room_spec _ n0 (by omega) (by omega)) fun i2 ⟨q1, q2⟩ => ?_
  step as ⟨at', hat⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "low" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by rw [l2, l1, l0, hs]; simp; omega)) fun f3 ⟨h3, _⟩ => ?_
  refine spec_bind (room_spec _ n (by omega) (by omega)) fun i3 ⟨r1, r2⟩ => ?_
  step as ⟨i4, hi4⟩
  refine spec_bind (stream_spec C h3 i4) fun b ⟨eb, lb⟩ => ?_
  have lb : b.val.length = i4.val := lb
  refine spec_bind (vec_part b _ at' i2.val (by simpa using hat) (by omega)) fun s2 e2 => ?_
  refine spec_bind (digits_spec s2 _ n0 (by omega) (by omega)) fun o eo => ?_
  refine spec_bind (vec_from b _ (by omega)) fun s3 e3 => ?_
  refine spec_bind (digits_spec s3 _ n (by omega) (by omega)) fun o1 eo1 => ?_
  rw [eL0, hn0] at q1
  rw [eL, hn] at r1
  have eH : φ.H "low" [g.gid, le 2 l.val, bytes sd.val] (64 + room g.ρ.L0 (256 * g.ρ.K) + room g.ρ.L ((g.ρ.nP - 256) * g.ρ.K)) =
      bytes b.val := by
    rw [eb, hi4, hat, q1, r1, ← h.names.2.1]; simp [Head.hash]
  rw [e2, bytes_part, hn0, eL0, q1, show (64#usize).val = 64 from rfl] at eo
  rw [e3, bytes_drop, hn, eL, hat, q1] at eo1
  unfold Group.low
  dsimp only
  rw [eH, ← eo, ← eo1]
  cases o with
  | none => exact (spec_ok _).2 rfl
  | some zero =>
    cases o1 with
    | none => exact (spec_ok _).2 rfl
    | some rest =>
      have a0 := (digits_range (by omega) eo.symm).1
      have a1 := (digits_range (by omega) eo1.symm).1
      rw [nats_length] at a0 a1
      refine spec_bind (head_spec _ (by simp; omega)) fun a ha => ?_
      refine spec_bind (merged_spec _ _ _ _ (by omega) (by omega) (by rw [deref_val, eK]; exact a0)
        (by rw [deref_val, eK, hi1]; exact a1)) fun w hw => (spec_ok _).2 ⟨?_, ?_⟩
      · show bytes a.val = _
        rw [ha, bytes_take, deref_val]
      · show nats w.val = _
        rw [hw, deref_val, deref_val, eK, hi1]
theorem Seeds.low_range {l sd z} (hρ : g.ρ ∈ rows) (h : g.low φ l sd = some z) :
    z.1.length = 64 ∧ z.2.length = g.ρ.nP * g.ρ.K ∧ ∀ p < g.ρ.nP * g.ρ.K, z.2[p]! < g.ρ.steps (p % g.ρ.nP) := by
  have := (rows_sizes _ hρ).L
  have := (rows_sizes _ hρ).L0
  have := (rows_sizes _ hρ).nP
  obtain ⟨zero, h0, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rest, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain rfl := Option.some.inj h
  obtain ⟨l0, b0⟩ := digits_range (by omega) h0
  obtain ⟨l1, b1⟩ := digits_range (by omega) h1
  refine ⟨by simp [Fns.H, Nat.add_assoc], blocks _ _ _ fun j hj => ?_⟩
  have p0 := part_length zero (256 * j) 256 (by omega)
  have p1 := part_length rest ((g.ρ.nP - 256) * j) (g.ρ.nP - 256) (by rw [l1, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj)
  refine ⟨by rw [List.length_append, p0, p1]; omega, fun i hi => ?_⟩
  rw [Row.steps_eq, List.getElem!_eq_getElem?_getD]
  split_ifs with c
  · rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
    exact b0 _ (List.mem_of_mem_drop (List.mem_of_mem_take (get_mem (l := part _ _ _) (by omega))))
  · rw [List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD]
    exact b1 _ (List.mem_of_mem_drop (List.mem_of_mem_take (get_mem (l := part _ _ _) (by omega))))
theorem Seeds.high_spec (C : Laws φ) (h : IsGroup gx g) (l : U16) (sd : Slice U8) (hs : sd.length = 48) : view.high gx l sd ⦃ r =>
    Gives (fun u z => bytes u.cm.val = z.1 ∧ u.top.length = g.ρ.nP / 2 * g.ρ.K ∧ unpacked 4 (bytes u.top.val) = z.2.1 ∧
      nats u.fine.val = z.2.2) r (must .nobody (g.high φ l.val (bytes sd.val))) ⦄ := by
  have z := h.row.sizes
  have zK := z.K; have zL := z.L''; have zP := z.nP; have zR := z.nR; have eK := h.row.k; have eL := h.row.fine
  have := @usize_big
  unfold view.high
  refine spec_bind (row_places_spec h.row) fun i0 hi0 => ?_
  step as ⟨i1, hi1⟩
  have bt : i1.val * gx.row.k.val ≤ 1024 * 129 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨tops, ht⟩
  have bt' : tops.val ≤ 1024 * 129 := ht ▸ bt
  refine spec_bind (row_refined_spec h.row) fun i2 hi2 => ?_
  have bn : i2.val * gx.row.k.val ≤ 287 * 129 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨n, hn⟩
  rw [hi1, hi0, eK] at ht
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "high" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by rw [l2, l1, l0, hs]; simp; omega)) fun f3 ⟨h3, _⟩ => ?_
  step as ⟨i3, hi3⟩
  refine spec_bind (room_spec _ n (by omega) (by omega)) fun i4 ⟨r1, r2⟩ => ?_
  step as ⟨i5, hi5⟩
  refine spec_bind (stream_spec C h3 i5) fun b ⟨eb, lb⟩ => ?_
  have lb : b.val.length = i5.val := lb
  step as ⟨top, etop⟩
  step as ⟨i6, hi6⟩
  refine spec_bind (vec_part b _ i6 tops.val (by simpa using hi6) (by omega)) fun s2 e2 => ?_
  have l2 : s2.val.length = tops.val := by rw [e2]; exact part_length _ _ _ (by simp; omega)
  refine spec_bind (extend_spec top s2 (by rw [etop]; simp)) fun v1 e1 => ?_
  step as ⟨i7, hi7⟩
  refine spec_bind (vec_from b _ (by omega)) fun s3 e3 => ?_
  refine spec_bind (digits_spec s3 _ n (by omega) (by omega)) fun o eo => ?_
  have en : n.val = g.ρ.nR * g.ρ.K := by rw [hn, hi2, eK]
  have eH : φ.H "high" [g.gid, le 2 l.val, bytes sd.val] (64 + g.ρ.nP / 2 * g.ρ.K + room g.ρ.L'' (g.ρ.nR * g.ρ.K)) = bytes b.val := by
    rw [eb, hi5, hi3, r1, en, ht, eL, ← h.names.2.1]; simp [Head.hash]
  rw [e3, bytes_drop, en, eL, hi7, ht] at eo
  unfold Group.high
  dsimp only
  rw [eH, ← eo]
  rw [etop, with_capacity_val, List.nil_append] at e1
  cases o with
  | none => exact (spec_ok _).2 rfl
  | some pads =>
    refine spec_bind (head_spec _ (by simp; omega)) fun a ha => (spec_ok _).2 ⟨?_, ?_, ?_, rfl⟩
    · show bytes a.val = _
      rw [ha, bytes_take, deref_val]
    · show v1.val.length = _
      rw [e1, l2, ht]
    · show unpacked 4 (bytes v1.val) = _
      rw [e1, e2, bytes_part, ht]; rfl
theorem Seeds.high_range {l sd z} (hρ : g.ρ ∈ rows) (h : g.high φ l sd = some z) :
    z.1.length = 64 ∧ z.2.2.length = g.ρ.nR * g.ρ.K ∧ ∀ e ∈ z.2.2, e < g.ρ.L'' := by
  have := (rows_sizes _ hρ).L''
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨by simp [Fns.H, Nat.add_assoc], digits_range (by omega) hv⟩
end Refine.RimeEarned
