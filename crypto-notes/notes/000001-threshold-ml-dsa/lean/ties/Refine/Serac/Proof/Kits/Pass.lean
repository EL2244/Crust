import Refine.Serac.Statement.Kits
import Refine.Serac.Proof.Turns
import Refine.Serac.Proof.Profile.Facts
import Refine.SeedEngine.Proof.Prime
import Refine.SeedEngine.Proof.Keys
/-! # The kits at a pass -/
noncomputable section
namespace Refine.Serac.Proof.Kits
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (Ring node shown step lanesOf)
open Refine.NunatakCores (deg Serves)
open Turn Refine.Serac.Kits
variable {r : run.Run} {l : kits.Slot}

theorem point_spec (W : Words64) (v : Slice U64) (m k : Usize) {n : ℕ} (hm : Degree m.val) (hl : v.val.length = m.val * ((n + 63) / 64))
    (hn : n < 2 ^ 32) (hk : k.val < n) : kits.point v m k ⦃ x => IsE m.val x (lanesOf m.val m.val n v.val)[k.val]! ⦄ := by
  have M := NunatakCores.Proof.Sim.max_eq W
  have := hm.bounds
  unfold kits.point kits.point_loop
  refine index_loop _ (fun c (x : U8) => ∀ j, x.val.testBit j = (decide (j < c) && bit v.val (64 * (j * ((n + 63) / 64)) + k.val))) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro c it it' x hc en hx
    obtain ⟨w, hw⟩ : ∃ w, w = (n + 63) / 64 := ⟨_, rfl⟩
    rw [← hw] at hl hx ⊢
    have b1 : c.val * w + w ≤ m.val * w := by nlinarith
    have b2 : c.val * (m.val * w) ≤ 8 * (8 * w) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    simp only [kits.point_loop.body, en, bind_tc_ok]
    have b3 : c.val * v.len.val ≤ Usize.max := by rw [Slice.len_val, Slice.length, hl]; omega
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have eb : b.val = c.val * w := by
      rw [hb, ha, Slice.len_val, Slice.length, hl, mul_left_comm, Nat.mul_div_cancel_left _ (by omega)]
    step as ⟨d, hd⟩
    step as ⟨e, he⟩
    step as ⟨g, hg⟩
    step as ⟨i, hi⟩
    step as ⟨t, ht⟩
    step as ⟨u, hu⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨o, ho⟩
    have eu : u.val = (bit v.val (64 * (c.val * w) + k.val)).toNat := by
      rw [hu, UScalar.val_and, ht, SeedEngine.Proof.bit_eq, show (64 * (c.val * w) + k.val) / 64 = e.val by omega,
        show (64 * (c.val * w) + k.val) % 64 = i.val by omega, getElem!_pos v.val _ (by omega), ← hg, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
      exact Nat.and_one_is_mod _
    have ey : y.val = u.val := by
      rw [hy, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by rw [eu]; cases bit _ _ <;> simp [UScalarTy.numBits])
    refine ⟨_, rfl, fun j => ?_⟩
    rw [ho, UScalar.val_or, Nat.testBit_or, hx, hz, ey, eu, U8.size, U8.numBits, show UScalarTy.U8.numBits = 8 from rfl, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft]
    rcases lt_trichotomy j c.val with lt | rfl | gt
    · simp [lt, Nat.lt_succ_of_lt lt, show ¬ c.val ≤ j by omega]
    · cases bit v.val (64 * (c.val * w) + k.val) <;> simp; omega
    · obtain ⟨s, hs⟩ : ∃ s, j - c.val = s + 1 := ⟨j - c.val - 1, by omega⟩
      rw [hs]
      cases bit v.val (64 * (c.val * w) + k.val) <;> simp [Nat.testBit_succ, show ¬ j < c.val by omega, show ¬ j < c.val + 1 by omega]
  · intro it it' x en hx
    simp only [kits.point_loop.body, en, bind_tc_ok]
    have e : x.val = Nat.ofBits fun c : Fin m.val => bit v.val (64 * (c * ((n + 63) / 64)) + k.val) := Nat.eq_of_testBit_eq fun j => by
      rw [hx, Nat.testBit_ofBits]; split <;> simp [*]
    refine .ret ⟨_, rfl, e ▸ Nat.ofBits_lt_two_pow _, ?_⟩
    rw [e, ← Batch.Proof.sum_inE m.val m.val fun c => bit v.val (64 * (c * ((n + 63) / 64)) + k.val)]
    simp [lanesOf, hk]
theorem products_spec (W : Words64) (m k : Usize) {n : ℕ} {ys : List (List K)} (hm : Degree m.val) (h64 : l.products.val.length = 64)
    (e : List.Forall₂ (fun w y => (point w >>= planes m.val) r = some (.ok y, r)) l.products.val.tail ys) (hn : ∀ y ∈ ys, y.length = n)
    (hk : k.val < n) : kits.products r l m k (Array.repeat 64#usize 1#u8)
      ⦃ x => List.Forall₂ (IsE m.val) x.val (1 :: ys.map (·[k.val]!)) ∧ (nats x.val)[0]! = 1 ⦄ := by
  have ly : ys.length = 63 := by simpa [h64] using e.length_eq.symm
  unfold kits.products kits.products_loop
  refine spec_mono (fill_loop _ (fun a (x : U8) => IsE m.val x (ys[a - 1]!)[k.val]!) _ _ _ (by simp) (by simp) ?_ ?_) fun x ⟨x1, x2⟩ => ?_
  · intro a it it' x h1 h2 en _ _
    have h1 : 1 ≤ a.val := by simpa using h1
    have h2 : a.val < 64 := by simpa using h2
    have := e.get (i := a.val - 1) (by simp; omega) (by omega)
    simp only [List.get_eq_getElem, List.getElem_tail, Nat.sub_add_cancel h1] at this
    obtain ⟨d, p1, p2⟩ := (reads_point _).bind this
    obtain ⟨v, a1, a2, big, ev⟩ := planes_some p2
    have en' : d.2 = n := by simpa [ev, lanesOf] using hn _ (List.getElem_mem (show a.val - 1 < ys.length by omega))
    simp only [kits.products_loop.body, en, bind_tc_ok, pair_eq, cell_eq (List.getElem?_eq_getElem (show a.val < l.products.val.length by omega)),
      bits_eq p1 a1]
    step with point_spec W v.deref m k hm (by rw [deref_val, a2]) big (en' ▸ hk) as ⟨y, hy⟩
    step as ⟨z, hz⟩
    exact ⟨y, by rwa [getElem!_pos ys _ (by omega), ev, ← deref_val v], by rw [hz]⟩
  · intro it it' x en
    simp [kits.products_loop.body, en]
  · have zero : x.val[0]! = 1#u8 := by rw [x2 0 (.inl (by simp))]; rfl
    have lx : x.val.length = 64 := x.property
    refine ⟨List.forall₂_iff_get.2 ⟨by simp [ly], fun i h1 h2 => ?_⟩, by
      rw [getElem!_pos x.val _ (by omega)] at zero
      rw [getElem!_pos _ _ (by simp [nats])]; simp [nats, zero]⟩
    cases i with
    | zero =>
      rw [getElem!_pos x.val _ h1] at zero
      have := hm.bounds
      simp only [List.get_eq_getElem, zero, List.getElem_cons_zero]
      exact ⟨Nat.one_lt_two_pow (by omega), by simp [inE]⟩
    | succ i =>
      have := x1 (i + 1) (by simp) (by simpa [lx] using h1)
      rw [getElem!_pos x.val _ h1, getElem!_pos ys _ (by omega)] at this
      simpa using this
theorem reads_pairs (n x) : Reads (pairs n x) := (reads_point _).then fun _ => (reads_primes _).then fun _ => (reads_point _).then fun _ =>
  (reads_overK _).then fun _ => (reads_need _).then fun _ => reads_pure _
theorem pair_spec (W : Words64) {n x y} (e : pairs n x r = some (.ok y, r)) : y.length = n ∧ ∀ i : Usize, i.val < n →
    kits.pair r x i ⦃ z => IsTwin z y[i.val]! ⦄ := by
  unfold pairs at e
  obtain ⟨a, p1, e⟩ := (reads_point _).bind e
  obtain ⟨u, p2, e⟩ := (reads_primes _).bind e
  obtain ⟨b, p3, e⟩ := (reads_point _).bind e
  obtain ⟨w, p4, e⟩ := (reads_overK _).bind e
  obtain ⟨⟨l1, l2⟩, e⟩ := need_bind e
  cases pure_some e
  refine ⟨by simp, fun i hi => ?_⟩
  obtain ⟨v, a1, a2, -, big, red, rfl⟩ := primes_some p2
  obtain ⟨z, b1, -, -, rfl⟩ := overK_some p4
  have M := NunatakCores.Proof.Sim.max_eq W
  have lv : v.val.length = 6 * n := by simpa using l1
  have lz : z.val.length = n := by simpa [elsK] using l2
  unfold kits.pair
  simp only [pair_eq, wide_eq p1 a1, k_eq p3 b1, bind_tc_ok]
  step as ⟨j, hj⟩
  step as ⟨s, hs⟩
  · simp; omega
  simp only [deref_val, hj] at hs
  step with ofSix' (v := s) (by rw [hs]; simp; omega) as ⟨t, ht⟩
  step as ⟨c, hc⟩
  · simp; omega
  have rt : RedP t.val := fun a ha => red a (List.mem_of_mem_drop (hs ▸ List.mem_of_mem_take (ht ▸ ha)))
  refine ⟨rt, ?_⟩
  simp only [twin, hi, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, Option.map_some, Option.getD_some, hc, deref_val]
  refine Prod.ext ?_ (by simp [elsK, lz, hi])
  dsimp only
  rw [SeedEngine.Proof.elSix_eq, sixFrom, sixFrom]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha := Finset.mem_range.1 ha
  have h6 : 6 * i.val + a < v.val.length := by omega
  simp [nats, ht, hs, ha, h6, resP, ZMod.val_cast_of_lt (red _ (List.getElem_mem h6))]
/-- The kits differ in screens and factors alone. -/
def Alike (x κ : items.Kit) : Prop := x.signers = κ.signers ∧ x.preparers = κ.preparers ∧ x.slot = κ.slot ∧ x.mask = κ.mask ∧ x.products = κ.products
theorem screen_spec (W : Words64) (first : Slice (Wire × Wire)) (t y : Usize) (κ : items.Kit) {n : ℕ} {a b} (h3 : first.val.length = 3)
    (e1 : pairs n first.val[1]! r = some (.ok a, r)) (e2 : pairs (n * t.val) first.val[2]! r = some (.ok b, r)) (hy : y.val < n) (hn : n ≤ 1024)
    (h0 : 0 < t.val) (ht : t.val ≤ 32) (hf : κ.factors.val = []) : kits.screen r first t y κ ⦃ x => Alike x κ ∧
      IsTwin x.screens a[y.val]! ∧ List.Forall₂ IsTwin x.factors.val ((b.drop (t.val * y.val)).take t.val) ⦄ := by
  have M := NunatakCores.Proof.Sim.max_eq W
  obtain ⟨-, s1⟩ := pair_spec W e1
  obtain ⟨lb, s2⟩ := pair_spec W e2
  have top : t.val * y.val + t.val ≤ n * t.val := by nlinarith
  have big : n * t.val ≤ 1024 * 32 := Nat.mul_le_mul hn ht
  have g1 : Slice.index_usize first 1#usize = ok first.val[1]! := slice_get (by simp [h3])
  have g2 : Slice.index_usize first 2#usize = ok first.val[2]! := slice_get (by simp [h3])
  clear e1 e2
  unfold kits.screen kits.screen_loop
  refine index_loop _ (fun k (x : items.Kit) => Alike x κ ∧ (0 < k → IsTwin x.screens a[y.val]!) ∧
    List.Forall₂ IsTwin x.factors.val ((b.drop (t.val * y.val)).take k)) _ _ _ _ (by simp) ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, by simp, by simp [hf]⟩ ?_ ?_
  · rintro i it it' x hi en ⟨x1, -, x3⟩
    have lx : x.factors.val.length ≤ i.val := x3.length_eq.trans_le (List.length_take_le ..)
    simp only [kits.screen_loop.body, en, bind_tc_ok, pair_eq, g1, g2]
    have b1 : t.val * y.val ≤ Usize.max := by omega
    step with s1 y hy as ⟨u, hu⟩
    step as ⟨c, hc⟩
    have b2 : c.val + i.val ≤ Usize.max := by omega
    step as ⟨d, hd⟩
    step with s2 d (by omega) as ⟨w, hw⟩
    have b3 : x.factors.val.length < Usize.max := by omega
    step as ⟨v, hv⟩
    refine ⟨_, rfl, x1, fun _ => hu, ?_⟩
    rw [hv, List.take_succ_eq_append_getElem (by simp; omega)]
    refine List.rel_append x3 (.cons ?_ .nil)
    rwa [List.getElem_drop, ← getElem!_pos b _ (by omega), ← hc, ← hd]
  · rintro it it' x en ⟨x1, x2, x3⟩
    simp only [kits.screen_loop.body, en, bind_tc_ok]
    exact .ret ⟨_, rfl, x1, x2 h0, x3⟩

/-- What made reads in one slot. -/
def Slotted (r : run.Run) (p : profile.Profile) (n : ℕ) (x : kits.Slot × ℕ) (y : List Fp × List (List K)) : Prop :=
  (point x.1.mask.1 >>= primes) r = some (.ok y.1, r) ∧ y.1.length = inSlot p n x.2 ∧ (∀ v ∈ y.2, v.length = inSlot p n x.2) ∧
    List.Forall₂ (fun w v => (point w >>= planes (deg p.cores)) r = some (.ok v, r)) x.1.products.val.tail y.2
def kitAt (p : profile.Profile) (L : kits.Layout) (all : List (List Fp × List (List K))) (more : List (List Twin)) (y : ℕ) : Kit :=
  let (s, i) := seat p y
  ⟨L.sets.1.val, L.sets.2.val, s, all[s]!.1[i]!, 1 :: all[s]!.2.map (·[i]!), (more[1]!)[y]?.getD 0, (more[2]!.drop (T p * y)).take (T p)⟩
theorem made_parts {p L z} (e : made p L r = some z) : Valid r.plan.terms ∧ Serves r.plan.terms p.cores ∧
    ∃ all more, List.Forall₂ (Slotted r p L.count.val) L.slots.val.zipIdx all ∧
      List.Forall₂ (fun x y => pairs x.2 x.1 r = some (.ok y, r)) (L.first.val.zip [1, L.count.val, L.count.val * T p]) more ∧
      z.1 = .ok ((List.range L.count.val).map (kitAt p L all more), (more[0]!)[0]?.getD 0) := by
  unfold made at e
  obtain ⟨⟨v, s⟩, e⟩ := need_bind (plan_bind e)
  have inner (x : kits.Slot × ℕ) := fun w (_ : w ∈ x.1.products.val.tail) => (reads_point w).then (reads_planes (deg p.cores))
  have each := fun (x : kits.Slot × ℕ) (_ : x ∈ L.slots.val.zipIdx) => (reads_point x.1.mask.1).then fun a => (reads_primes a).then fun u =>
    (Reads.mapM (inner x)).then fun w => (reads_need (u.length = inSlot p L.count.val x.2 ∧ ∀ y ∈ w, y.length = inSlot p L.count.val x.2)).then
      fun _ => reads_pure (u, w)
  obtain ⟨all, f, e⟩ := (Reads.mapM each).bind e
  obtain ⟨more, g, e⟩ := (Reads.mapM fun x _ => reads_pairs x.2 x.1).bind e
  refine ⟨v, s, all, more, (mapM_reads each f).imp fun x y g => ?_, mapM_reads (fun x _ => reads_pairs x.2 x.1) g, congrArg (·.1) (pure_some e)⟩
  obtain ⟨a, p0, g⟩ := (reads_point _).bind g
  obtain ⟨u, p1, g⟩ := (reads_primes _).bind g
  obtain ⟨w, p2, g⟩ := (Reads.mapM (inner x)).bind g
  obtain ⟨⟨l1, l2⟩, g⟩ := need_bind g
  cases pure_some g
  exact ⟨by rw [turn_bind, p0]; exact p1, l1, l2, mapM_reads (inner x) p2⟩
theorem zero_twin : IsTwin (Array.repeat 6#usize 0#u64, seed_engine.k.K.ZERO) 0 :=
  ⟨SeedEngine.Proof.isSix_zero.1, Prod.ext SeedEngine.Proof.isSix_zero.2 SeedEngine.Proof.elK_zero⟩
theorem made_spec (W : Words64) {p} {b : kits.Batch} {z} (hp : Row p) (hb : Shaped p b.layout) (e : made p b.layout b.run = some z) (t : Usize)
    (ht : t.val = tagging p) : ∃ y, z.1 = .ok y ∧ kits.Batch.blinds b t ⦃ x => IsTwin x y.2 ⦄ ∧
      kits.Batch.made b t ⦃ v => List.Forall₂ (IsKit (deg p.cores)) v.val y.1 ∧ ∀ x ∈ v.val, FitKit p x ⦄ := by
  obtain ⟨valid, serves, all, more, each, pairs', ez⟩ := made_parts e
  have := hp.sizes
  have few := hb.sets.2.2.1
  have lf := hb.sets.2.2.2
  have first (k : p.kind = .First) : ∃ x0 x1 x2 y0 y1 y2, b.layout.first.val = [x0, x1, x2] ∧ more = [y0, y1, y2] ∧
      pairs 1 x0 b.run = some (.ok y0, b.run) ∧ pairs b.layout.count.val x1 b.run = some (.ok y1, b.run) ∧
      pairs (b.layout.count.val * T p) x2 b.run = some (.ok y2, b.run) := by
    rw [if_pos k] at lf
    obtain ⟨x0, x1, x2, e⟩ := List.length_eq_three.1 lf
    rw [e] at pairs'
    obtain ⟨y0, _, a0, h0, rfl⟩ := List.forall₂_cons_left_iff.1 pairs'
    obtain ⟨y1, _, a1, h1, rfl⟩ := List.forall₂_cons_left_iff.1 h0
    obtain ⟨y2, _, a2, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h1
    cases h2
    exact ⟨_, _, _, _, _, _, e, rfl, a0, a1, a2⟩
  have second (k : ¬ p.kind = .First) : more = [] := by
    rw [if_neg k] at lf
    rw [List.length_eq_zero_iff.1 lf] at pairs'
    cases pairs'; rfl
  refine ⟨_, ez, ?_, ?_⟩
  · unfold kits.Batch.blinds
    by_cases k : p.kind = .First
    · obtain ⟨x0, x1, x2, y0, y1, y2, e, rfl, a0, -⟩ := first k
      obtain ⟨l0, s0⟩ := pair_spec W a0
      rw [if_neg (by simp [tagging, k] at ht; scalar_tac), cell_eq (d := x0) (by simp [e]), bind_tc_ok]
      step with s0 0#usize (by simp) as ⟨u, w, hu⟩
      obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 l0
      exact .ret hu
    · rw [if_pos (by simp [tagging, k] at ht; scalar_tac), second k]
      simp only [items.Blinds.Insts.CoreDefaultDefault.default, SeedEngine.Proof.defaultSix_eq, bind_tc_ok]
      step as ⟨x, hx⟩
      subst hx
      exact .ret zero_twin
  have es : b.run.plan.terms.slots.val = slots p := congrArg _ serves.2.2
  have ed : degreeOf b.run.plan.terms = deg p.cores := by rw [degreeOf, deg, serves.1, serves.2.2]
  have ls : b.layout.slots.val.length = min (slots p) b.layout.count.val := by rw [hb.slots.1]; simp [filled]
  have la : all.length = b.layout.slots.val.length := by simpa using each.length_eq.symm
  have at' (s) (h : s < b.layout.slots.val.length) : Slotted b.run p b.layout.count.val (b.layout.slots.val[s], s) all[s]! := by
    have := each.get (i := s) (by simpa using h) (by omega)
    rw [getElem!_pos all s (by omega)]
    simpa using this
  have sc (y : Usize) (κ : items.Kit) (hy : y.val < b.layout.count.val) (h1 : κ.factors.val = []) (h2 : IsTwin κ.screens 0) :
      kits.screen b.run b.layout.first.deref t y κ ⦃ x => Alike x κ ∧
      IsTwin x.screens ((more[1]!)[y.val]?.getD 0) ∧ List.Forall₂ IsTwin x.factors.val ((more[2]!.drop (T p * y.val)).take (T p)) ∧
      x.factors.val.length = tagging p ⦄ := by
    by_cases kind : p.kind = .First
    · obtain ⟨x0, x1, x2, y0, y1, y2, e, rfl, -, a1, a2⟩ := first kind
      have et : t.val = T p := by simpa [tagging, kind] using ht
      refine spec_mono (screen_spec W _ t y κ (a := y1) (b := y2) (by simp [e]) (by simpa [e] using a1) (by simpa [e, et] using a2) hy few
        (by omega) (by omega) h1) fun x ⟨c1, c2, c3⟩ => ?_
      have := (pair_spec W a2).1
      have top : T p * y.val + T p ≤ b.layout.count.val * T p := by nlinarith
      have l1 := (pair_spec W a1).1
      refine ⟨c1, by simpa [l1, hy] using c2, by simpa [et] using c3, ?_⟩
      rw [c3.length_eq, ← ht, et]; simp; omega
    · obtain rfl : t = 0#usize := by simp [tagging, kind] at ht; scalar_tac
      unfold kits.screen kits.screen_loop
      refine index_loop _ (fun _ x => x = κ) _ _ _ _ (by simp) rfl (by simp) ?_
      rintro it it' _ en rfl
      simp only [kits.screen_loop.body, en, bind_tc_ok]
      refine .ret ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩ <;> simp [second kind, h1, h2, tagging, kind, show (default : List Twin) = [] from rfl]
  clear first second pairs' each ez lf
  unfold kits.Batch.made
  simp only [run.Run.impl.plan, Plan.impl.terms, bind_tc_ok, pair_eq]
  step with SeedEngine.Proof.small_spec _ valid as ⟨sm, hsm⟩
  have em : sm.m.val = deg p.cores := hsm.2.1.trans ed
  unfold kits.Batch.made_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec items.Kit) => List.Forall₂ (IsKit (deg p.cores)) v.val ((List.range k).map (kitAt p b.layout all more)) ∧
    ∀ x ∈ v.val, FitKit p x) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro y it it' v hy en ⟨v1, v2⟩
    obtain ⟨k1, k2⟩ := seat_lt (κ := slots p) (by omega) hy
    have lv : v.val.length = y.val := by simpa using v1.length_eq
    simp only [kits.Batch.made_loop.body, en, bind_tc_ok, pair_eq, SeedEngine.Proof.defaultSix_eq]
    step as ⟨s, hs'⟩
    step as ⟨k, hk⟩
    rw [es] at hs' hk
    have hs : s.val < b.layout.slots.val.length := by omega
    obtain ⟨p0, l1, l2, l3⟩ := at' s hs
    rw [← hs', ← hk] at k1
    obtain ⟨a, p1, p2⟩ := (reads_point _).bind p0
    obtain ⟨u, a1, -, -, -, red, eu⟩ := primes_some p2
    have lu : k.val < u.val.length := by rw [eu, List.length_map] at l1; exact l1 ▸ k1
    step as ⟨sl, hsl⟩
    subst hsl
    rw [wide_eq p1 a1, bind_tc_ok]
    step as ⟨mask, hmask⟩
    · simpa using lu
    step as ⟨v', hv⟩
    step as ⟨sl, hsl⟩
    subst hsl
    step as ⟨κ, back, hκ, hback⟩
    simp only [hv, ← lv, List.getElem_concat_length] at hκ
    subst hκ
    step with products_spec W sm.m k (em ▸ hp.cores.degree.1) (hb.slots.2 _ (List.getElem_mem hs)).2.2 (em ▸ l3) l2 k1 as ⟨pr, pr1, pr2⟩
    step as ⟨κ, back', hκ, hback'⟩
    · simp [hback, hv, lv]
    simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem_set_self] at hκ
    step with sc y κ hy (by simp [hκ, alloc.vec.Vec.with_capacity]) (by rw [hκ]; exact zero_twin) as ⟨x, c1, c2, c3, c4⟩
    rw [hκ] at c1
    obtain ⟨d1, d2, d3, d4, d5⟩ := c1
    dsimp only at d1 d2 d3 d4 d5
    have ev : (back' x).val = v.val ++ [x] := by simp [hback', hback, hv, ← lv]
    have em' : IsP mask (all[s.val]!.1)[k.val]! := by
      rw [eu, getElem!_pos _ _ (by simpa using lu)]
      exact ⟨red _ (by simp [hmask]), by simp [hmask]⟩
    rw [em] at pr1
    refine ⟨_, rfl, ?_, fun a ha => ?_⟩
    · rw [ev, List.range_succ, List.map_append]
      refine List.rel_append v1 (.cons ?_ .nil)
      exact ⟨congrArg _ d1, congrArg _ d2, d3 ▸ hs', by simpa [kitAt, seat, hs', hk, d4] using em', by simpa [kitAt, seat, hs', hk, d5] using pr1,
        c2, c3⟩
    · rcases List.mem_append.1 (ev ▸ ha) with h | h
      · exact v2 a h
      · obtain rfl := List.mem_singleton.1 h
        refine ⟨⟨d1 ▸ hb.sets.1, d2 ▸ hb.sets.2.1⟩, by rw [d3]; omega, d4 ▸ em'.1, fun x hx => ?_, d5 ▸ pr2, c2.1, c4, fun x hx => ?_⟩
        · rw [d5] at hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          exact (pr1.get hi (pr1.length_eq ▸ hi)).1
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          exact (c3.get hi (c3.length_eq ▸ hi)).1
  · rintro it it' v en h
    simp only [kits.Batch.made_loop.body, en, bind_tc_ok, pair_eq]
    exact .ret ⟨_, rfl, h⟩

end Refine.Serac.Proof.Kits
