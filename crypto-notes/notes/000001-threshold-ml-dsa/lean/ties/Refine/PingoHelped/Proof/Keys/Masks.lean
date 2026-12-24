import Refine.PingoHelped.Proof.Keys.Image
import Refine.PingoHelped.Proof.Keys.Setup
/-! # The contribution, and the tests on coins and roots -/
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
open Refine.Pingo.Kg
open Refine.Pingo.Sto (cell cell_set vget vmut sget aget grid_spec)
variable {k : keygen.KeyGen} {s : Run}

def flowOf (s : Run) (l : String) (j : ℕ) : Flow := cshake l (s.k.salt ++ le 8 (s.pair j) ++ s.k.root (s.pair j))
def signOf (s : Run) (j : ℕ) : ℤ := if s.k.i < j then 1 else -1
set_option maxRecDepth 20000 in
theorem masks_runs (h : Fixed k s) (hs : bytes k.sid.val = s.k.sid) (ht : bytes k.salt.val = s.k.salt) (others : alloc.vec.Vec Usize)
    (e1 : nats others.val = s.others) (e3 : ∀ j ∈ others.val, j.val < s.N ∧ j.val ≠ s.k.i) (N : ℕ) (a b) (F G) (ha : Words N a.val.val F) (hb : Has b.val.val 6 G) (m : Bytes) :
    Runs (keygen.KeyGen.contribute_loop2 ⟨0#usize, others.len⟩ k.s.plan k.s.n k.s.did k.s.keys k.s.seeds k.s.counts k.i k.round k.lasting k.run k.held k.dealers k.seeds k.sent k.own k.listed k.sid k.salt k.rho
      k.part k.sd a b others) (s.others.mapM (fun j => ends (Refine.Pingo.Run.below (flowOf s "pingo/key-mask" j))) m).run fun r y => ∃ ms, y = .ok (ms, m) ∧
        Words N r.1.val.val (fun c => F c + (s.others.map fun j => signOf s j * number (read (flowOf s "pingo/key-fraction" j) (2 * c) 2)).sum) ∧
        Has r.2.val.val 6 fun c => G c + ((s.others.zip ms).map fun y => (signOf s y.1 : Fq) * (y.2[c]! : ℕ)).sum := by
  have l : others.val.length = s.others.length := by simpa [nats] using congrArg List.length e1
  have := h.n; have := h.i
  unfold keygen.KeyGen.contribute_loop2
  rw [mapM_range, ← l]
  refine Refine.Pingo.mapM_loop _ _ (fun ms m' (x : zeroize.Zeroizing (alloc.vec.Vec U32) × zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)) => m' = m ∧
    Words N x.1.val.val (fun c => F c + ((s.others.take ms.length).map fun j => signOf s j * number (read (flowOf s "pingo/key-fraction" j) (2 * c) 2)).sum) ∧
    Has x.2.val.val 6 fun c => G c + ((s.others.zip ms).map fun y => (signOf s y.1 : Fq) * (y.2[c]! : ℕ)).sum) _ others.len _ _
    ⟨rfl, ha.congr (by simp), hb.congr (by simp)⟩ ?_ ?_
  · rintro n it it' ⟨a, b⟩ ms _ hn e lm ⟨rfl, q1, q2⟩
    have hn : n.val < others.val.length := by simpa using hn
    simp only [keygen.KeyGen.contribute_loop2.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Refine.Pingo.Nm.full_index, mask_same]
    refine Runs.step ?_; step as ⟨j, hj⟩
    refine Runs.step ?_; step as ⟨j', hj'⟩
    obtain rfl : j = j' := hj.trans hj'.symm
    have jn := e3 j (hj ▸ List.getElem_mem _)
    have ej := nats_get e1 _ hn
    rw [← ej, ← hj]
    refine Runs.step ?_; step with h.pair_root hs j jn.1 as ⟨root, hr⟩
    refine Runs.step ?_; step with Refine.Pingo.Sto.one_shl k.i (by omega) as ⟨x, hx⟩
    refine Runs.step ?_; step with Refine.Pingo.Sto.one_shl j (by omega) as ⟨y, hy⟩
    have ef {l u} (hu : Hx u l (List.map (bytes ·.val) (Array.make 3#usize [k.salt.to_slice, (core.num.U64.to_le_bytes (x ||| y)).to_slice, root.val.to_slice]).to_slice.val).flatten) :
        mldsa.keccak.Xof.finish u ⦃ p => Gives p (flowOf s l j.val) 0 ⦄ := by
      simpa [flowOf, ht, u64_le, h.pair j x y hx hy, hr, -UScalar.val_or] using finish_spec hu
    refine Runs.step (spec_mono (hash_spec "pingo/key-mask" _ (by decide +kernel) (by decide) (by decide) _) fun u hu => ?_)
    refine Runs.step (spec_mono (ef hu) fun p hp => ?_)
    rw [Refine.Pingo.run_ends]
    refine Runs.map (mask_loop k.i j b _ q2 p _ hp) fun b' ys _ hb' => ?_
    refine spec_bind (hash_spec "pingo/key-fraction" _ (by decide +kernel) (by decide) (by decide) _) fun u hu => ?_
    step with ef hu as ⟨p', hp'⟩
    have la : a.val.len.val = N := by simpa using q1.1
    step with frac_loop k.i j a.val.len a _ (la ▸ q1) p' _ hp' as ⟨a', ha'⟩
    rw [la] at ha'
    have tk : s.others.take (ms.length + 1) = s.others.take ms.length ++ [j.val] := by
      rw [List.take_add_one, lm, List.getElem?_eq_getElem (by omega), hj, ej, getElem!_pos s.others n.val (by omega)]; rfl
    have zp : s.others.zip (ms ++ [ys]) = s.others.zip ms ++ [(j.val, ys)] := by
      rw [zip_snoc _ _ _ (by omega), lm, hj, ej, getElem!_pos s.others n.val (by omega)]
    refine ⟨(a', b'), rfl, ha'.congr fun c _ => ?_, hb'.congr fun c _ => ?_⟩
    · simp only [List.length_append, List.length_singleton, tk, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_assoc, signOf, h.i.1]
    · simp only [zp, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_assoc, signOf, h.i.1]
  · rintro it it' ⟨a, b⟩ ms _ e lm ⟨rfl, q1, q2⟩
    simp only [keygen.KeyGen.contribute_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ms, rfl, by rwa [List.take_of_length_le (by simp at lm; omega)] at q1, q2⟩
def partOf (s : Run) (y : Common.Pair) (masks : List (List ℕ)) : Bytes :=
  putBits (.replicate s.k.x.steps 10) (((Refine.Pingo.Run.coeffs y).take s.k.x.steps).mapIdx fun c v =>
    ((v + (s.others.map fun j => signOf s j * number (read (flowOf s "pingo/key-fraction" j) (2 * c) 2)).sum) % 1024).toNat) ++
  putBits (.replicate 1536 23) (ofFn fun c =>
    (Run.imageOf s.k.x s.rho y c + ((s.others.zip masks).map fun y => (signOf s y.1 : Fq) * (y.2[c.val]! : ℕ)).sum).val)
set_option maxRecDepth 20000 in
theorem contribute_runs (hw : Words64) (h : Fixed k s) (hs : bytes k.sid.val = s.k.sid) (ht : bytes k.salt.val = s.k.salt) (hr : bytes k.rho.val = s.rho)
    (ho : k.part.val.val = []) (x : Slice I64) (y : Common.Pair) (hx : ints x.val = Refine.Pingo.Run.coeffs y) (hb : ∀ c ∈ x.val, |c.val| < 2 ^ 49) (m : Bytes) :
    Runs (keygen.KeyGen.contribute k x) (s.others.mapM (fun j => ends (Refine.Pingo.Run.below (flowOf s "pingo/key-mask" j))) m).run fun r q =>
      ∃ ms z, q = .ok (ms, m) ∧ r = { k with part := z } ∧ bytes z.val.val = partOf s y ms ∧ z.val.val.length = s.k.x.part := by
  have := hw.max
  have stock : k.s.plan.row.stock = s.k.x.line.stock := h.setup.1.plan.1.1.2.2.1
  have sl : s.k.x.steps ≤ 2816 := by unfold Plan.steps; split <;> omega
  unfold keygen.KeyGen.contribute
  simp only [step_spec.1, size_eq, k_eq, l_eq, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, rows.Plan.impl.row, pack_same]
  refine Runs.step (spec_mono (P₀ := fun r : Bool × U32 => r.1 = s.k.x.line.stock ∧ r.2.val < Common.q ∧
    (r.2.val : Fq) = if s.k.x.line.stock then 1 else (1024 : Fq)⁻¹) ?_ ?_)
  · rw [stock]
    split
    · rename_i c; exact (spec_ok _).2 ⟨c.symm, by decide, by simp⟩
    · rename_i c; exact spec_bind step_spec.2 fun y hy => (spec_ok _).2 ⟨by simpa using c, hy⟩
  rintro ⟨_, st⟩ ⟨rfl, hst⟩
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (P₀ := fun r : Usize => r.val = s.k.x.steps) (by unfold Plan.steps; split <;> exact (spec_ok _).2 rfl) fun N hN => ?_)
  refine Runs.step ?_; step as ⟨v, hv, _⟩
  refine Runs.step ?_; step as ⟨n, hn⟩
  refine Runs.step (spec_mono (grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 n) fun g ⟨g1, g2⟩ => ?_)
  have n11 : n.val = 11 := by simpa using hn
  refine Runs.step (spec_mono (lift_loop x _ hx (coeffs_length y) hb st _ hst ⟨g⟩
    ⟨g1.trans n11, fun c hc => by rw [g2 _ (by omega) _ (by omega)]; exact ⟨by decide, rfl⟩⟩) fun b hb' => ?_)
  have lv : v.len.val = s.k.x.steps := by simp [hv, hN]
  refine Runs.step (spec_mono (cast_loop x _ hx v.len (by rw [coeffs_length]; omega) ⟨v⟩ ⟨by simp, fun c hc => by
    rw [hv, getElem!_pos _ c (by rw [List.length_replicate]; omega), List.getElem_replicate]; rfl⟩) fun a ha => ?_)
  rw [lv] at ha
  refine Runs.step (spec_mono (image_spec k.rho b.val.deref y _ (by rw [deref_val]; exact hb')) fun im him => ?_)
  refine Runs.step (spec_mono h.others fun others ⟨o1, _, _, o4⟩ => ?_)
  rw [← Option.map_id' (x := ExceptT.run _)]
  refine Runs.map (masks_runs h hs ht others o1 (fun j c => o4 j c) _ a ⟨im⟩ _ _ ha him m) ?_
  rintro ⟨a2, b2⟩ _ - ⟨ms, rfl, q1, q2⟩
  simp only [uncurry_apply_pair]
  have l2 : a2.val.len.val = s.k.x.steps := by simpa using q1.1
  step with cut_loop a2.val.len a2 _ (l2 ▸ q1) as ⟨a3, l3, e3⟩
  rw [l2] at l3 e3
  have G : pingo.ramp.GRID.val = 10 := by simp [pingo.ramp.GRID]
  refine spec_bind (Refine.Pingo.pack_spec hw pingo.ramp.GRID (by omega) a3.val.deref k.part.val (fun u c => ?_) (by simp [ho, l3]; omega)) fun o1 h1 => ?_
  · rw [deref_val] at c
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem c
    rw [← getElem!_pos a3.val.val i hi, e3 i (by omega), G]; omega
  have e1 : nats a3.val.deref.val = ((Refine.Pingo.Run.coeffs y).take s.k.x.steps).mapIdx fun c v =>
      ((v + (s.others.map fun j => signOf s j * number (read (flowOf s "pingo/key-fraction" j) (2 * c) 2)).sum) % 1024).toNat := by
    refine List.ext_getElem (by rw [List.length_mapIdx, List.length_take, coeffs_length, deref_val, nats, List.length_map, l3]; omega) fun i i1 i2 => ?_
    rw [List.length_mapIdx, List.length_take, coeffs_length] at i2
    simp only [nats, deref_val, List.getElem_map, List.getElem_mapIdx, List.getElem_take]
    rw [← getElem!_pos a3.val.val i, e3 i (by omega), getElem!_pos _ i (by rw [coeffs_length]; omega)]
  rw [ho, e1, G, show a3.val.deref.length = s.k.x.steps by rw [Slice.length, deref_val, l3]] at h1
  have l1 : o1.val.length = s.k.x.steps * 10 / 8 := by
    rw [← bytes_length, h1, List.length_append, Refine.Pingo.putBits_length, List.sum_replicate, smul_eq_mul]
    unfold Plan.steps; split <;> rfl
  refine spec_bind (pack_loop hw ⟨o1⟩ (by rw [l1]; omega) b2 _ q2 (ofFn fun c => (Run.imageOf s.k.x s.rho y c +
    ((s.others.zip ms).map fun y => (signOf s y.1 : Fq) * (y.2[c.val]! : ℕ)).sum).val) fun i hi => ?_) fun z hz => ?_
  · rw [getElem!_pos _ i (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn, spread, dif_pos hi, hr, Run.imageOf]
  have l2 : z.val.val.length = s.k.x.part := by
    rw [← bytes_length, hz, List.length_append, bytes_length, l1, Refine.Pingo.putBits_length, List.sum_replicate, smul_eq_mul, Plan.part]
  refine (spec_ok _).2 ⟨ms, _, rfl, rfl, ?_, l2⟩
  rw [hz, h1]; rfl
theorem opened_spec (h : Fixed k s) (ll : bytes k.listed.val = s.listed ∧ s.listed.length = 64 * s.N) (coins : Slice U8) (lc : coins.val.length = 64 * s.N) :
    keygen.KeyGen.opened k coins ⦃ b => (b = true ↔ ∀ j < s.N, hashed "pingo/key-coin" (s.did ++ two j ++ slice (bytes coins.val) 64 j) 64 = slice s.listed 64 j) ⦄ := by
  have n := h.n
  have l : k.listed.val.length = 64 * s.N := by rw [← bytes_length, ll.1, ll.2]
  unfold keygen.KeyGen.opened keygen.KeyGen.opened_loop
  refine span_scan stepsSize _ (fun n => ∀ j < n, hashed "pingo/key-coin" (s.did ++ two j ++ slice (bytes coins.val) 64 j) 64 = slice s.listed 64 j) _ _ _ (by simp) ?_ ?_
  · rintro j it it' - hj e p
    rw [n.1] at hj
    simp only [keygen.KeyGen.opened_loop.body, e, bind_tc_ok, uncurry_apply_pair, keygen.KeyGen.coin_of, lift, bind_assoc]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨t, ht, _⟩
    step with number_spec j as ⟨w, ew⟩
    refine spec_bind (hash_spec "pingo/key-coin" _ (by decide +kernel) (by decide) (by decide) _) fun x hx => ?_
    step with digest64_spec hx as ⟨d, hd⟩
    step as ⟨a', ha'⟩
    step as ⟨b', hb'⟩
    step as ⟨c', hc'⟩
    step as ⟨u, hu, _⟩
    have ed : bytes d.val = hashed "pingo/key-coin" (s.did ++ two j.val ++ slice (bytes coins.val) 64 j.val) 64 := by
      rw [hd, ← cut_slice _ 64 j.val _ _ ha (by omega : c.val = _), ← ht]; simp [h.setup.1.did, ew]
    rw [Array.Insts.CoreCmpPartialEqSlice.ne, same_list, ed, hu, cut_slice _ 64 j.val _ _ ha' (by omega), ll.1]
    by_cases q : hashed "pingo/key-coin" (s.did ++ two j.val ++ slice (bytes coins.val) 64 j.val) 64 = slice s.listed 64 j.val
    · rw [decide_eq_true q]; simp only [map_eq_pure_bind, bind_tc_ok, pure_bind, Bool.not_true, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 (.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨p, q⟩⟩)
    · rw [decide_eq_false q]; simp only [map_eq_pure_bind, bind_tc_ok, pure_bind, Bool.not_false, if_true]
      exact (spec_ok _).2 (.inr ⟨_, rfl, iff_of_false Bool.false_ne_true fun c => q (c _ hj)⟩)
  · rintro it it' e p
    simp only [keygen.KeyGen.opened_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [n.1] using p⟩
theorem agreed_spec (h : Fixed k s) (hs : bytes k.sid.val = s.k.sid) (hl : links k.sent.val = s.sent ∧ s.sent.length = s.others.length) (others : Slice Usize)
    (e1 : nats others.val = s.others) (e2 : s.others.length ≤ 25) (e3 : ∀ j ∈ others.val, j.val < s.N ∧ j.val ≠ s.k.i) (x : Slice U8) (lx : x.val.length = 32 * s.others.length) :
    keygen.KeyGen.agreed k others x ⦃ b => (b = true ↔ bytes x.val = (s.others.zip s.sent).flatMap fun y => s.same y.1 s.k.i y.1 y.2) ⦄ := by
  have l : others.val.length = s.others.length := by simpa [nats] using congrArg List.length e1
  have l2 : k.sent.val.length = s.others.length := by rw [← hl.2, ← hl.1]; simp [links]
  rw [flat_slice _ (fun y : ℕ × Bytes × Bytes => s.same y.1 s.k.i y.1 y.2) (fun _ => hashed_length ..) _ (by simp [lx, hl.2])]
  unfold keygen.KeyGen.agreed keygen.KeyGen.agreed_loop
  refine span_scan stepsSize _ (fun n => ∀ a (h : a < (s.others.zip s.sent).length), a < n → s.same (s.others.zip s.sent)[a].1 s.k.i (s.others.zip s.sent)[a].1
    (s.others.zip s.sent)[a].2 = slice (bytes x.val) 32 a) _ _ _ (by simp) ?_ ?_
  · rintro n it it' - hn e p
    have hn : n.val < others.val.length := by simpa using hn
    simp only [keygen.KeyGen.agreed_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Refine.Pingo.Nm.full_index]
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    step as ⟨y, hy⟩
    obtain rfl : j = j' := hj.trans hj'.symm
    step with h.same_of hs j k.i j (e3 j (hj ▸ List.getElem_mem _)).1 y as ⟨u, hu⟩
    step with secret_spec hu 32#usize as ⟨z, hz⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨t, ht, lt⟩
    step with same_spec z.val.to_slice t (by simp [lt]; omega) as ⟨r, hr⟩
    have zl : n.val < (s.others.zip s.sent).length := by simp [hl.2]; omega
    have ez : (s.others.zip s.sent)[n.val] = (j.val, bytes y.1.val, bytes y.2.val.val) := by simp [← e1, ← hl.1, links, nats, hj, hy]
    rw [to_slice_val, hz, ht, cut_slice _ 32 n.val _ _ ha (by omega), h.i.1] at hr
    by_cases q : r = true
    · rw [if_pos q]
      refine (spec_ok _).2 (.inl ⟨rfl, fun a ha hl => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with g | rfl
      · exact p a ha g
      · rw [ez]; exact hr.1 q
    · rw [if_neg q]
      exact (spec_ok _).2 (.inr ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff]; exact fun c => q (hr.2 (by have := c _ zl; rwa [ez] at this))⟩)
  · rintro it it' e p
    simp only [keygen.KeyGen.agreed_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simp only [true_iff]; exact fun a ha => p a ha (by simp [hl.2] at ha ⊢; omega)⟩

end Kg

end Refine.PingoHelped
