import Refine.PingoHelped.Proof.Keys.Setup
/-! # The sums and the record of round 5 -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (Crypto Obeys xor enrolled didOf context tagOf Reading Doing formed)
open pingo (Keys)
open ControlFlow
namespace Kg
open Refine.Pingo Refine.Pingo.Kg
variable {k : keygen.KeyGen} {s : Run}
open Refine.Pingo.Sto (cell cell_set vget vmut sget aget grid_spec)

theorem add_rows (t u : Slice Mldsa.Poly) {g g'} (ht : Has t.val 6 g) (hu : Has u.val 6 g') :
    keygen.add_rows t u ⦃ r => Has r.val 6 fun c => g c + g' c ⦄ := by
  unfold keygen.add_rows keygen.add_rows_loop
  simp only [k_eq, bind_tc_ok]
  refine index_loop _ (fun l (v : Slice Mldsa.Poly) => Has v.val 6 fun c => if c / 256 < l then g c + g' c else g c)
    _ _ _ _ (by simp) (ht.congr fun _ _ => (if_neg (Nat.not_lt_zero _)).symm) ?_ ?_
  · rintro l it it' v hl e q
    have hl : l.val < 6 := hl
    simp only [keygen.add_rows_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (smut v l (by rw [q.1]; exact hl)) ?_
    rintro ⟨a, back⟩ ⟨rfl, hb⟩
    simp only [uncurry_apply_pair]
    refine spec_bind (sget u l (by rw [hu.1]; exact hl)) ?_
    rintro _ rfl
    exact spec_bind (Mldsa.add_assign_spec _ _ (q.red hl) (hu.red hl)) fun r ⟨u1, u2⟩ =>
      (spec_ok _).2 ⟨_, rfl, hb r ▸ q.row (· + ·) _ hl _ r (fun i hi => (hu.at hl hi).2) u1 u2⟩
  · rintro it it' v e q
    simp only [keygen.add_rows_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, Has.rows (op := (· + ·)) q⟩
theorem sub_rows (t u : alloc.vec.Vec Mldsa.Poly) {g g'} (ht : Has t.val 6 g) (hu : Has u.val 6 g') :
    keygen.KeyGen.summed_loop0_loop0 ⟨0#usize, 6#usize⟩ t u ⦃ r => Has r.val 6 fun c => g c - g' c ⦄ :=
  rows_loop (· - ·) _ Mldsa.sub_assign_spec _ u t ht hu (fun _ _ _ _ e => by simp only [keygen.KeyGen.summed_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair])
    fun _ _ _ e => by simp only [keygen.KeyGen.summed_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
def Steps (n : ℕ) (v : List U32) (F : ℕ → ℕ) : Prop := v.length = n ∧ ∀ c < n, (v[c]!).val = F c ∧ F c < 1024
theorem steps_loop (v p : Slice U32) {N F G} (hv : Steps N v.val F) (hp : Steps N p.val G) :
    keygen.add_steps v p ⦃ y => Steps N y.val fun c => (F c + G c) % 1024 ⦄ := by
  unfold keygen.add_steps keygen.add_steps_loop
  refine index_loop _ (fun n (v : Slice U32) => Steps N v.val fun c => if c < n then (F c + G c) % 1024 else F c) _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
  · rintro c it it' v hc e q
    have hc : c.val < N := by rw [← hv.1]; simpa using hc
    simp only [keygen.add_steps_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, step_spec.1]
    refine spec_bind (sget v c (by rw [q.1]; exact hc)) fun x ex => spec_bind (sget p c (by rw [hp.1]; exact hc)) fun y ey => ?_
    have h1 := q.2 _ hc; have h2 := hp.2 _ hc
    dsimp only at h1
    rw [if_neg (lt_irrefl _), ← ex] at h1
    rw [← ey] at h2
    step as ⟨z, hz⟩
    step as ⟨m, hm⟩
    have lv := q.1
    step as ⟨w, hb⟩
    refine ⟨_, rfl, by simp [hb, q.1], fun d hd => ?_⟩
    rw [hb, Slice.set_val_eq, Sto.bang_set _ _ _ _ (by rw [q.1]; exact hc)]
    dsimp only
    split
    · rename_i g
      rw [g, if_pos (Nat.lt_succ_self _), UScalar.val_and, show m.val = 2 ^ 10 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]; omega
    · have := q.2 d hd; dsimp only at this; rwa [if_congr (show d < c.val ↔ d < c.val + 1 by omega) rfl rfl] at this
  · rintro it it' v e q
    simp only [keygen.add_steps_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q.1, fun c hc => by have := q.2 c hc; dsimp only at this; rwa [if_pos (by rw [← hv.1] at hc; simpa using hc)] at this⟩
theorem record_spec (hw : Words64) (a b c d : Digest) (rho : Std.Array U8 32#usize) (v : Slice U32) {N F} (hN : N ≤ 2816) (hv : Steps N v.val F) (t : Slice Mldsa.Poly) {g} (ht : Has t.val 6 g)
    (l : List ℕ) (hl : ∀ i < 1536, l[i]! = (g i).val) : pingo.key.record (Array.make 4#usize [a, b, c, d]) rho v t ⦃ r => bytes r.val =
      recordText ⟨bytes a.val, bytes b.val, bytes c.val, bytes d.val, bytes rho.val, (range N).map F, l⟩ ⦄ := by
  have := hw.max
  unfold pingo.key.record pingo.key.rest_of_record pingo.key.rest_of_record_loop
  simp only [fraction_eq, image_eq, k_eq, bind_tc_ok, lift]
  step as ⟨n1, _⟩
  step as ⟨n2, _⟩
  step as ⟨x0, e0⟩
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o0 h0 => ?_
  step as ⟨x1, e1⟩
  refine spec_bind (extend_spec _ _ (by simp [h0]; omega)) fun o1 h1 => ?_
  step as ⟨x2, e2⟩
  refine spec_bind (extend_spec _ _ (by simp [h1, h0]; omega)) fun o2 h2 => ?_
  step as ⟨x3, e3⟩
  refine spec_bind (extend_spec _ _ (by simp [h2, h1, h0]; omega)) fun o3 h3 => ?_
  refine spec_bind (extend_spec _ _ (by simp [h3, h2, h1, h0]; omega)) fun o4 h4 => ?_
  have G : pingo.ramp.GRID.val = 10 := by simp [pingo.ramp.GRID]
  have l4 : o4.val.length = 288 := by simp [h4, h3, h2, h1, h0]
  refine spec_bind (pack_spec hw pingo.ramp.GRID (by omega) v o4 (fun u c => ?_) (by simp [l4, hv.1]; omega)) fun o5 h5 => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem c
    have := hv.2 i (hv.1 ▸ hi)
    rw [← getElem!_pos v.val i hi, G]; omega
  have ev : nats v.val = (range N).map F := List.ext_getElem (by rw [nats, List.length_map, List.length_map, List.length_range, hv.1]) fun i i1 _ => by
    rw [nats, List.length_map] at i1
    simp only [nats, List.getElem_map, List.getElem_range]
    rw [← getElem!_pos v.val i i1, (hv.2 i (hv.1 ▸ i1)).1]
  rw [ev, G, show v.length = N from hv.1] at h5
  have l5 : (bytes o5.val).length ≤ 2 ^ 20 := by rw [h5, List.length_append, bytes_length, l4, putBits_length, List.sum_replicate, smul_eq_mul]; omega
  refine index_loop _ (fun n (y : alloc.vec.Vec U8) => bytes y.val = bytes o5.val ++ le (736 * n) (An.packed (fun c => (g c).val) (256 * n))) _ _ _ _ (by simp) (by simp [le]) ?_ ?_
  · rintro j it it' y hj e q
    simp only [pingo.key.rest_of_record_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (sget t j (by rw [ht.1]; exact hj)) ?_
    rintro _ rfl
    exact spec_bind (pack_row hw ht _ hj _ l5 _ q) fun o ho => (spec_ok _).2 ⟨_, rfl, ho⟩
  · rintro it it' y e q
    simp only [pingo.key.rest_of_record_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, q.trans ?_⟩
    rw [show 736 * (6#usize).val = 736 * 6 from rfl, show 256 * (6#usize).val = 256 * 6 from rfl, packed_all g l hl, h5, h4, h3, h2, h1, h0, e0, e1, e2, e3, recordText]
    simp only [bytes_append, to_slice_val, List.length_map, List.length_range]; rfl

def inner (n : ℕ) (w1 w2 : List ℕ) : P (List ℕ × List ℕ) := do
  pure (← orElse .Malformed (getBits w1 (← take n)), ← (do
    let t ← orElse .Malformed (getBits w2 (← take 4416)); need (∀ v ∈ t, v < Common.q) .Malformed; pure t : P _))
def opened (s : Run) (j : ℕ) : P (List ℕ × List ℕ) := do
  let sd ← take 64
  need (read (s.sealing j sd) 0 64 = (slice s.listed (64 + s.k.x.part) j).take 64) .Test
  within (xor ((slice s.listed (64 + s.k.x.part) j).drop 64) (read (s.sealing j sd) 64 s.k.x.part))
    (inner (s.k.x.steps * 10 / 8) (.replicate s.k.x.steps 10) (.replicate 1536 23))
def recordOf (s : Run) (y : List (List ℕ × List ℕ)) : Record :=
  let steps := (range s.k.x.steps).map fun c => (y.map (·.1[c]!)).sum % 1024
  let less := Run.imageOf s.k.x s.rho (fun c => (steps[c.val]! : ℕ), fun c => (steps[1280 + c.val]! : ℕ))
  ⟨s.did, s.k.sid, hashed "pingo/key-list" (s.k.sid ++ s.listed) 64, s.k.salt, s.rho, steps, ofFn fun c => (((y.map (·.2[c.val]!)).sum : ℕ) - less c).val⟩
theorem within_run (n : ℕ) (b m : Bytes) (hb : b.length = n + 4416) (w1 w2 : List ℕ) : (within b (inner n w1 w2) m).run =
    some ((getBits w1 (b.take n)).elim (.error .Malformed) fun u => (getBits w2 ((b.drop n).take 4416)).elim (.error .Malformed) fun t =>
      if ∀ v ∈ t, v < Common.q then .ok ((u, t), m) else .error .Malformed) := by
  rw [Refine.Pingo.run_within, inner, run_bind, run_take, if_pos (by simp [hb]), Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [run_bind, run_orElse]
  cases getBits w1 (b.take n) with
  | none => rfl
  | some u =>
    simp only [Option.elim, Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_bind, run_take, if_pos (by simp [hb])]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_orElse]
    cases getBits w2 ((b.drop n).take 4416) with
    | none => rfl
    | some t =>
      simp only [Option.elim, Option.bind_eq_bind, Option.bind_some, run_bind, run_need]
      split_ifs
      · simp [run_pure, hb]
      · rfl
theorem entry_cut' (l : List U8) (E j a b c : ℕ) (hE : 64 ≤ E) (ha : a = E * j) (hb : b = a + 64) (hc : c = a + E) :
    bytes (l.slice a b) = (slice (bytes l) E j).take 64 ∧ bytes (l.slice b c) = (slice (bytes l) E j).drop 64 := by
  subst hb hc
  refine ⟨?_, ?_⟩
  · simp [List.slice, slice, bytes_take, bytes_drop, ha, List.take_take, hE]
  · simp only [List.slice, slice, bytes_take, bytes_drop, ← ha, List.drop_take, List.drop_drop]
    congr 1; omega
theorem unpadded_spec (h : Fixed k s) (ll : bytes k.listed.val = s.listed ∧ s.listed.length = (64 + s.k.x.part) * s.N ∧ bytes k.sid.val = s.k.sid)
    (j : Usize) (hj : j.val < s.N) (sd : Slice U8) : keygen.KeyGen.unpadded k j sd ⦃ r => let f := s.sealing j.val (bytes sd.val)
      if read f 0 64 = (slice s.listed (64 + s.k.x.part) j.val).take 64 then
        ∃ o, r = .Ok o ∧ bytes o.val = xor ((slice s.listed (64 + s.k.x.part) j.val).drop 64) (read f 64 s.k.x.part) ∧ o.val.length = s.k.x.part
      else r = .Err .Test ⦄ := by
  have n := h.n
  have l : k.listed.val.length = (64 + s.k.x.part) * s.N := by rw [← bytes_length, ll.1, ll.2.1]
  have l1 : (64 + s.k.x.part) * (j.val + 1) ≤ (64 + s.k.x.part) * s.N := Nat.mul_le_mul_left _ hj
  have l2 : (64 + s.k.x.part) * s.N ≤ 8000 * 25 := Nat.mul_le_mul (by have := part_le s.k.x; omega) n.2
  rw [Nat.mul_add_one] at l1
  unfold keygen.KeyGen.unpadded
  simp only [bind_tc_ok, lift, Array.to_slice_mut, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (sealing_spec k.sid j sd) fun p hp => ?_
  rw [ll.2.2] at hp
  step with part_spec h.setup.1 as ⟨pt, hpt, _⟩
  step as ⟨E, hE⟩
  rw [hpt] at hE
  step as ⟨b, hb⟩
  rw [hE] at hb
  refine spec_bind (Mldsa.squeeze_spec p (Array.repeat 64#usize 0#u8).to_slice hp) ?_
  rintro ⟨p1, u⟩ ⟨u1, u2, g1⟩
  simp only [uncurry_apply_pair]
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at u1 u2 g1
  step as ⟨c, hc⟩
  step as ⟨t, ht, _⟩
  obtain ⟨e1, e2⟩ := entry_cut' k.listed.val (64 + s.k.x.part) j.val b.val (b.val + 64) (b.val + (64 + s.k.x.part)) (by omega) hb rfl rfl
  rw [Array.Insts.CoreCmpPartialEqSlice.ne, same_list, Refine.Glaze.back_val _ _ u1, u2, ht, hc, e1, ll.1]
  unfold Run.sealing
  by_cases q : read (cshake "pingo/key-commit" (s.k.sid ++ two j.val ++ bytes sd.val)) 0 64 = (slice s.listed (64 + s.k.x.part) j.val).take 64
  swap
  · rw [decide_eq_false q]; simp only [map_eq_pure_bind, bind_tc_ok, pure_bind, Bool.not_false, if_true]
    exact (spec_ok _).2 ((if_neg q).mpr rfl)
  rw [decide_eq_true q]
  simp only [map_eq_pure_bind, bind_tc_ok, pure_bind, Bool.not_true, Bool.false_eq_true, if_false]
  step as ⟨c2, hc2⟩
  step as ⟨c3, hc3⟩
  step as ⟨w, hw, lw⟩
  step as ⟨v, hv⟩
  step with cover_spec p1 _ _ g1 v.slice as ⟨_, y, ew⟩
  have lv : v.val.length = s.k.x.part := by rw [hv]; simp at lw; omega
  rw [hE] at hc3
  rw [show v.slice.val = v.val from rfl, lv, hv, hw, hc2, hc3, e2, ll.1] at ew
  refine (if_pos q).mpr ⟨_, rfl, ew, ?_⟩
  have := congrArg List.length ew
  rw [bytes_length] at this
  refine this.trans ?_
  have : ((slice s.listed (64 + s.k.x.part) j.val).drop 64).length = s.k.x.part := by rw [← ll.1, ← e2, bytes_length, ← hc2, ← hc3, ← hw, ← hv, lv]
  rw [Refine.Pingo.xor, List.length_zipWith, Mldsa.read, List.length_ofFn, this, min_self]

end Kg

end Refine.PingoHelped
