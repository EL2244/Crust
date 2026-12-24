import Refine.FrazilRobust.Proof.Batch.Describe
/-! # The given wires of a dead batch -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open frazil.batch (Lift Kits Builder)
open frazil_robust.batch (Layout Opening Row Replies)
open seed_engine.program (Plan Program Wire Public)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof
open seed_engine.firm.dispute (Read)
variable {R : Type} {I : Replies R} {x : R} {n : ℕ} {h : Heard} {s : items.Source} {L : Layout}

theorem line_even (θ e w : U64) (b : Bool) (he : e.val = b.toNat) : seed_engine.lifts.line θ e w ⦃ f t =>
    let x := evenRoot 64 ((θ.val - θ.val % 2 : ℕ) : Zn 64)
    (f.val : Zn 64) = Ring.inverse (-1 - 2 * x) * (1 - 2 * b.toNat) * w.val ∧ (t.val : Zn 64) = b.toNat * w.val - f.val * x ⦄ := by
  have v : (θ &&& ~~~1#u64).val = θ.val - θ.val % 2 := by
    have : (~~~1#u64 : U64).val = (2 ^ 63 - 1) <<< 1 := by decide
    rw [UScalar.val_and, this, show θ.val - θ.val % 2 = θ.val / 2 * 2 by omega]
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, ← pow_one 2, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
    rcases j with _ | j
    · simp
    by_cases c : j < 63
    · simp [c]
    · have : θ.val < 2 ^ (j + 1) := θ.hBounds.trans_le (Nat.pow_le_pow_right two_pos (by simp [UScalarTy.numBits]; omega))
      simp [c, Nat.testBit_lt_two_pow this]
  have e1 : seed_engine.lifts.line θ e w = seed_engine.lifts.line (θ &&& ~~~1#u64) e w := by
    have : θ &&& ~~~1#u64 &&& ~~~1#u64 = θ &&& ~~~1#u64 := UScalar.eq_of_val_eq (by simp only [UScalar.val_and, Nat.and_assoc, Nat.and_self])
    simp only [seed_engine.lifts.line, lift, bind_tc_ok, this]
  rw [e1]
  refine spec_mono (SeedEngine.Proof.Gr.line_spec (n := 64) (by norm_num) le_rfl _ e w b he) fun ⟨f, t⟩ k => ?_
  have := k (by rw [v, Nat.even_iff]; omega)
  rwa [v] at this
theorem kept_spec (hh : Hears I x n h) (l : Lift) (k : Usize) {count : ℕ} (hl : Lifted n h count l) (hk : k.val < count) :
    dead.kept I l x k ⦃ r => r.val = (l.kept.any fun v => bit (h.bits v.val) k.val).toNat ⦄ := by
  unfold dead.kept
  rcases e : l.kept with _ | u
  · simp
  · obtain ⟨u1, u2⟩ := hl.2 u e
    dsimp only
    step with (hh u u1).2 as ⟨w, hw⟩
    step as ⟨a, ha⟩
    have la : a.val < w.val.length := by rw [hw]; omega
    rw [sat w a la, bind_tc_ok]
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    rw [Option.any_some, SeedEngine.Proof.bit_eq, ← SeedEngine.Proof.Gr.bit_val, ← hw, ← ha, ← hb, getElem!_pos w.val _ la, ← hc]
    simp
/-- A pair of words modulo 2^64. -/
def pairZ (z : U64 × U64) : Zn 64 × Zn 64 := (z.1.val, z.2.val)
theorem weighed_spec (l : Kits) (i : Usize) (h1 : l.circle.val.length = 22) (h2 : l.low.val.length = 15) (hi : i.val < 37) :
    batch.weighed l i ⦃ a w => (weighedLifts l)[i.val]? = some (a, (w.val : Zn 64)) ⦄ := by
  unfold batch.weighed weighedLifts
  have C := CIRCLE_val
  split
  · have c : i.val < 22 := by scalar_tac
    rw [vix, vat _ i (by omega), bind_tc_ok]
    step as ⟨w, hw⟩
    have : 2 ^ i.val < 2 ^ 22 := Nat.pow_lt_pow_right (by norm_num) c
    rw [List.getElem?_append_left (by simp; omega), hw, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)]
    simp [h1, c]
  · have c : 22 ≤ i.val := by scalar_tac
    step as ⟨j, hj⟩
    rw [vat _ j (by omega), bind_tc_ok]
    step as ⟨j', hj'⟩
    step as ⟨w, hw⟩
    step as ⟨u, hu⟩
    have : 2 ^ j'.val < 2 ^ 22 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)] at hw
    have e : (u.val : Zn 64) = -2 ^ j.val := by
      rw [hu, ZMod.natCast_mod, Nat.cast_sub (by omega), ZMod.natCast_self, hw, show j'.val = j.val by omega]; simp
    rw [List.getElem?_append_right (by simp; omega), e, List.length_mapIdx, h1, show i.val - 22 = j.val by omega]
    simp [show j.val < l.low.val.length by omega]
theorem line_spec' (hh : Hears I x n h) (l : Kits) (i : Usize) (h1 : l.circle.val.length = 22) (h2 : l.low.val.length = 15) (hi : i.val < 37)
    {count : ℕ} (hs : l.shown.val < n ∧ (h.wide l.shown.val).length = count) (hl : ∀ a ∈ l.circle.val ++ l.low.val, Lifted n h count a) :
    dead.line I l i x ⦃ y => ∃ a ∈ (weighedLifts l)[i.val]?,
      (y.1, y.2.val.map pairZ) = (a.1.drawn, (List.range (h.wide l.shown.val).length).map (lineAt h a)) ⦄ := by
  unfold dead.line
  refine spec_bind (weighed_spec l i h1 h2 hi) fun ⟨a, w⟩ ha => ?_
  have la : Lifted n h count a := by
    refine hl a ?_
    have := List.mem_map_of_mem (f := Prod.fst) (List.mem_of_getElem? ha)
    simpa [weighedLifts, List.mapIdx_eq_zipIdx_map, Function.comp_def] using this
  simp only [uncurry_apply_pair]
  step with (hh _ hs.1).1 as ⟨v, hv⟩
  refine spec_bind (zeros_spec _ (w, 0#u64) rfl v.len) fun o ho => ?_
  have lo : o.val.length = count := by simp [ho, hv, hs.2]
  rcases e : a.square with _ | u
  · refine (spec_ok _).2 ⟨_, ha, ?_⟩
    rw [show lineAt h (a, w.val) = fun _ => ((w.val : Zn 64), 0) from funext fun _ => by simp only [lineAt, e, Option.elim_none]]
    simp [ho, hv, pairZ]
  · obtain ⟨u1, u2⟩ := la.1 u e
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair, dead.on_square, dead.on_square_loop, bind_assoc_eq]
    step with (hh _ u1).1 as ⟨z, hz⟩
    refine spec_bind (SeedEngine.Proof.Gr.each_loop _ (fun k (p : U64 × U64) => pairZ p = lineAt h (a, w.val) k) _ _ (by
      show z.val.length ≤ o.val.length; rw [hz]; omega) ?_ ?_) fun r ⟨r1, r2, _⟩ => ?_
    · rintro k it it' y hk e' ly -
      have hk : k.val < count := by simpa [hz, u2] using hk
      simp only [dead.on_square_loop.body, e', bind_tc_ok, uncurry_apply_pair]
      step with (hh _ u1).1 as ⟨z', hz'⟩
      have lz : k.val < z'.val.length := by rw [hz']; omega
      rw [sat z' k lz, bind_tc_ok]
      step with kept_spec hh a k la hk as ⟨b, hb⟩
      refine spec_bind (line_even _ b w _ hb) fun ⟨f, t⟩ ⟨f1, f2⟩ => ?_
      have : k.val < y.val.length := by rw [ly]; show _ < o.val.length; omega
      step as ⟨y', hy'⟩
      refine ⟨_, ?_, by rw [hy']⟩
      simp only [pairZ, lineAt, e, Option.elim_some, ← hz', nats_at lz, f2, f1]
    · intro it it' y e'
      simp only [dead.on_square_loop.body, e', bind_tc_ok, uncurry_apply_pair, spec_ok]
    · refine (spec_ok _).2 ⟨_, ha, rfl, ?_⟩
      rw [hs.2]
      exact map_of_get (r1.trans lo) fun j hj => r2 j (by simpa [hz, u2] using hj)
theorem lines_spec' (hh : Hears I x n h) (l : Kits) (h1 : l.circle.val.length = 22) (h2 : l.low.val.length = 15)
    {count : ℕ} (hs : l.shown.val < n ∧ (h.wide l.shown.val).length = count) (hl : ∀ a ∈ l.circle.val ++ l.low.val, Lifted n h count a) :
    dead.lines I l x ⦃ r => r.val.map (fun y => (y.1, y.2.val.map pairZ)) =
      (weighedLifts l).map fun a => (a.1.drawn, (List.range (h.wide l.shown.val).length).map (lineAt h a)) ⦄ := by
  have lw : (weighedLifts l).length = 37 := by simp [weighedLifts, h1, h2]
  unfold dead.lines dead.lines_loop
  step as ⟨b, hb⟩
  have hb : b.val = 37 := by scalar_tac
  refine spec_mono (list_loop _ (fun y => (y.1, y.2.val.map pairZ)) (fun i => (weighedLifts l)[i]?.elim default fun a =>
    (a.1.drawn, (List.range (h.wide l.shown.val).length).map (lineAt h a))) (fun _ => True) b _ rfl ?_ ?_) fun r ⟨e, _⟩ => ?_
  · rintro i it it' y hi e ly
    simp only [dead.lines_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (line_spec' hh l i h1 h2 (by omega) hs hl) fun p ⟨a, a1, a2⟩ => ?_
    step as ⟨y', hy'⟩
    exact ⟨_, _, rfl, hy', by rw [a2, Option.mem_def.1 a1]; rfl⟩
  · intro it it' y e'
    simp only [dead.lines_loop.body, e', bind_tc_ok, uncurry_apply_pair, spec_ok]
  · rw [e, hb, ← lw]
    exact map_range _ _ _ fun i hi => by simp [hi]
theorem aid_spec (hh : Hears I x n h) (sh : Shaped s L) (rp : Replied s L n h) : dead.Aid.new I L s.slots x ⦃ IsAid h s L ⦄ := by
  unfold dead.Aid.new dead.Aid.new_loop
  refine spec_bind (list_loop _ (fun x => (x.1, x.2.val.map fun y => (y.1, y.2.val.map pairZ))) (fun i => L.kits.val[i]?.elim default fun l =>
    (l.covered, (weighedLifts l).map fun a => (a.1.drawn, (List.range (h.wide l.shown.val).length).map (lineAt h a)))) (fun _ => True) _ _ rfl ?_ ?_)
    fun r ⟨e, _⟩ => ?_
  · rintro i it it' y hi e ly
    have hi : i.val < L.kits.val.length := by simpa using hi
    obtain ⟨k1, k2, -⟩ := sh.kits _ (List.getElem_mem hi)
    obtain ⟨r1, r2, -⟩ := rp.kits (L.kits.val[i.val], i.val) (by simp [List.mem_zipIdx_iff_getElem?])
    simp only [dead.Aid.new_loop.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ i hi]
    refine spec_bind (lines_spec' hh _ k1 k2 r1 r2) fun p hp => ?_
    have := L.kits.property
    step as ⟨y', hy'⟩
    exact ⟨_, _, rfl, hy', by simp [hp, hi]⟩
  · intro it it' y e'
    simp only [dead.Aid.new_loop.body, e', bind_tc_ok, uncurry_apply_pair, spec_ok]
  · refine (spec_ok _).2 ⟨rfl, e.trans ?_⟩
    rw [alloc.vec.Vec.len_val]
    exact map_range _ _ _ fun i hi => by simp [hi]
theorem describes : Describes := fun W _ _ _ _ _ _ _ hh hp hs y =>
  have z := source_sizes hp hs
  ⟨fun _ sh => ⟨fun hy => ⟨reads_spec W sh y z.1 hy z.2.2.2.1, fun rp => describe_spec W hh sh rp y z.1 hy z.2.2.2.1⟩,
    fun hy rp => told_spec W hh sh rp y z.1 hy, aid_spec hh sh⟩, fun O hy hr => shown_spec W hh O y z.1 hy hr⟩

/-! ## What the search reads -/
/-- The reads with their factors as numbers. -/
def readsIn (r : alloc.vec.Vec (Read × U32)) : List (Read × ℕ) := r.val.map fun a => (a.1, a.2.val)
theorem read_spec (W : Words64) (l : Slice (Wire × alloc.vec.Vec (U64 × U64))) (i : Usize) (t : U64) (out) (hl : ∀ y ∈ l.val, i.val < y.2.val.length)
    (ho : out.val.length + l.val.length < 2 ^ 40) : dead.read l i t out ⦃ t' r =>
      readsIn r = readsIn out ++ l.val.map (fun y => (.Lane y.1 i, (y.2.val[i.val]!).1.val % 2 ^ 32)) ∧
      t'.val ≡ t.val + (l.val.map fun y => (y.2.val[i.val]!).2.val).sum [MOD 2 ^ 64] ⦄ := by
  have := huge W
  unfold dead.read dead.read_loop
  refine index_loop _ (fun k (z : U64 × alloc.vec.Vec (Read × U32)) =>
    readsIn z.2 = readsIn out ++ (l.val.take k).map (fun y => (.Lane y.1 i, (y.2.val[i.val]!).1.val % 2 ^ 32)) ∧
      z.1.val ≡ t.val + ((l.val.take k).map fun y => (y.2.val[i.val]!).2.val).sum [MOD 2 ^ 64]) _ _ _ _ (by simp) ⟨by simp, by simp; rfl⟩ ?_ ?_
  · rintro k it it' ⟨u, o⟩ hk e ⟨z1, z2⟩
    have hk : k.val < l.val.length := by simpa using hk
    have li := hl _ (List.getElem_mem hk)
    have lo := congrArg List.length z1
    simp only [readsIn, List.length_map, List.length_append, List.length_take] at lo
    simp only [dead.read_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat l k hk, vix, lift]
    rcases ey : l.val[k.val] with ⟨w, v⟩
    rw [ey] at li
    dsimp only at li z1 z2
    simp only [uncurry_apply_pair, vat v i li, bind_tc_ok]
    rcases ez : v.val[i.val] with ⟨f, g⟩
    simp only [uncurry_apply_pair]
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [List.take_succ_eq_append_getElem hk, List.map_append, ← List.append_assoc, ← z1, ey]
      simp [readsIn, ho', li, ez, UScalar.cast_val_eq]
    · rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, ← add_assoc, ey]
      simp only [core.num.U64.wrapping_add_val_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, getElem!_pos v.val i.val li, ez, add_zero, Scalar.size_eq]
      exact (Nat.mod_modEq ..).trans (z2.add_right _)
  · rintro it it' ⟨u, o⟩ e z
    simp only [dead.read_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using z⟩
theorem aid_reads (W : Words64) (A : dead.Aid) (w i : Usize) (h1 : A.slots.val < 2 ^ 16) (h2 : i.val < 2 ^ 32) (h3 : A.covered.val.length < 2 ^ 16)
    (h4 : ∀ x ∈ A.covered.val, x.2.val.length < 2 ^ 16 ∧ (x.1 = w → ∀ y ∈ x.2.val, i.val < y.2.val.length)) :
    dead.Aid.Insts.Seed_engineFirmDisputeOuter.reads A w i ⦃ r t => (readsIn r, t.val) = cutOf A w i ⦄ := by
  have := huge W
  let here (k : ℕ) := (A.covered.val.zipIdx.take k).filter fun x => x.1.1 = w ∧ x.1.2.val ≠ []
  unfold dead.Aid.Insts.Seed_engineFirmDisputeOuter.reads dead.Aid.Insts.Seed_engineFirmDisputeOuter.reads_loop
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec (Read × U32) × U64) => z.1.val.length ≤ 2 ^ 16 * k ∧
    readsIn z.1 = (here k).flatMap (fun x => x.1.2.val.map (fun y => (.Lane y.1 i, (y.2.val[i.val]!).1.val % 2 ^ 32)) ++
      [(.Carried (word (A.slots.val * i.val + x.2)), 2 ^ 32 - 1)]) ∧
      z.2.val ≡ ((here k).flatMap fun x => x.1.2.val.map fun y => (y.2.val[i.val]!).2.val).sum [MOD 2 ^ 64])
    (fun z => (readsIn z.1, z.2.val % 2 ^ 32) = cutOf A w i) _ _ _ (by simp) ⟨by simp, by simp [here, readsIn], by simp [here]; rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨o, t⟩ hk e ⟨z0, z1, z2⟩
    have hk : k.val < A.covered.val.length := by simpa using hk
    obtain ⟨x1, x2⟩ := h4 _ (List.getElem_mem hk)
    have nx : here (k.val + 1) = here k.val ++ if A.covered.val[k.val].1 = w ∧ A.covered.val[k.val].2.val ≠ [] then [(A.covered.val[k.val], k.val)] else [] := by
      simp only [here]
      rw [List.take_succ_eq_append_getElem (by simpa using hk), List.filter_append, List.getElem_zipIdx, List.filter_singleton]
      simp
    dsimp only at z0 z1 z2
    simp only [dead.Aid.Insts.Seed_engineFirmDisputeOuter.reads_loop.body, e, bind_tc_ok, uncurry_apply_pair, dead.Aid.slot, vix, vat _ k hk, nx]
    rcases ey : A.covered.val[k.val] with ⟨w', v⟩
    rw [ey] at x1 x2
    simp only [uncurry_apply_pair, ne_of_eq seed_engine.program.Wire.Insts.CoreCmpPartialEqWire (a := w') (b := w) rfl, bind_tc_ok,
      alloc.vec.Vec.is_empty]
    by_cases c : w' = w
    swap
    · simp only [c, decide_false, Bool.not_false, if_true, bind_tc_ok, uncurry_apply_pair, spec_ok, false_and, if_false, List.append_nil]
      exact ⟨_, rfl, by dsimp only; omega, z1, z2⟩
    by_cases d : v.val = []
    · simp only [c, d, decide_true, Bool.not_true, List.isEmpty_nil, if_true, bind_tc_ok, uncurry_apply_pair, spec_ok, ne_eq, not_true, and_false, if_false,
        List.append_nil, Bool.false_eq_true]
      exact ⟨_, rfl, by dsimp only; omega, z1, z2⟩
    have : 2 ^ 16 * k.val ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul_left _ (by omega)
    simp only [c, d, decide_true, Bool.not_true, List.isEmpty_iff, ne_eq, not_false_eq_true, and_self, if_false, if_true, Bool.false_eq_true, bind_assoc_eq]
    refine spec_bind (read_spec W v.deref i t o (by simpa using x2 c) (by simp at x1 ⊢; omega)) fun ⟨t', o'⟩ ⟨r1, r2⟩ => ?_
    have lo := congrArg List.length r1
    simp only [readsIn, List.length_map, List.length_append, deref_val] at lo x1
    have : A.slots.val * i.val ≤ 2 ^ 16 * 2 ^ 32 := Nat.mul_le_mul h1.le h2.le
    simp only [uncurry_apply_pair, bind_assoc_eq]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨o'', ho⟩
    refine ⟨_, rfl, by simp [ho]; omega, ?_, ?_⟩
    · rw [List.flatMap_append, ← z1, ← ha, List.flatMap_singleton, ← hb]
      simp only [readsIn, ho, List.map_append] at r1 ⊢
      simp [r1, core.num.U32.MAX, U32.rMax]
    · rw [List.flatMap_append, List.sum_append]
      exact r2.trans (by simpa using z2.add_right _)
  · rintro it it' ⟨o, t⟩ e ⟨-, z1, z2⟩
    simp only [dead.Aid.Insts.Seed_engineFirmDisputeOuter.reads_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    simp only [here, alloc.vec.Vec.len_val, List.take_of_length_le (List.length_zipIdx (l := A.covered.val)).le] at z1 z2
    exact ⟨_, rfl, Prod.ext z1 (z2.of_dvd (by norm_num))⟩
  · rintro ⟨o, t⟩ e
    simp only [uncurry_apply_pair, lift, bind_tc_ok, spec_ok, UScalar.cast_val_eq]
    exact e
theorem carried_spec (O : dead.Own) (i : Usize) : dead.Own.Insts.Seed_engineFirmDisputeHeld.carried_wide O i ⦃ r =>
    r.map (nats ·.val) = O.kits.val.val[i.val]?.map fun k => (nats k.scaled.val).map (· % 2 ^ 22) ⦄ := by
  unfold dead.Own.Insts.Seed_engineFirmDisputeHeld.carried_wide
  step as ⟨v, hv⟩
  subst hv
  split
  · simp only [spec_ok]; rw [List.getElem?_eq_none (by scalar_tac)]; rfl
  have hi : i.val < O.kits.val.val.length := by scalar_tac
  unfold dead.Own.Insts.Seed_engineFirmDisputeHeld.carried_wide_loop
  refine spec_bind (fill_loop _ (fun c (u : U64) => u.val = (nats O.kits.val.val[i.val].scaled.val)[c]! % 2 ^ 22) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r ⟨r1, _⟩ => ?_
  · rintro c it it' y - hc e - -
    simp only [dead.Own.Insts.Seed_engineFirmDisputeHeld.carried_wide_loop.body, e, bind_tc_ok, uncurry_apply_pair,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, vix, vat _ i hi, SeedEngine.Proof.Gr.aget _ c hc, lift]
    step with SeedEngine.Proof.Gr.mask_spec frazil.profile.CIRCLE (by simp) as ⟨m, hm⟩
    step as ⟨y', hy'⟩
    refine ⟨_, ?_, by rw [hy']⟩
    rw [Scalar.and_low hm, CIRCLE_val, nats_get]; simp
  · intro it it' y e
    simp only [dead.Own.Insts.Seed_engineFirmDisputeHeld.carried_wide_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
  · rw [spec_ok, List.getElem?_eq_getElem hi, Option.map_some, Option.map_some, nats,
      map_of_get (n := 8) r.property fun j hj => r1 j (by simp) (by simpa using hj)]
    have l8 : (nats O.kits.val.val[i.val].scaled.val).length = 8 := by simp
    exact congrArg _ ((congrArg (fun n => (List.range n).map _) l8.symm).trans (map_range _ _ _ fun j hj => by rw [getElem!_pos _ j hj]))
theorem cuts : Cuts := fun W A w i h1 h2 h3 h4 =>
  ⟨aid_reads W A w i h1 h2 h3 h4, fun kits => ⟨aid_reads W A w i h1 h2 h3 h4, (spec_ok _).2 rfl, carried_spec ⟨A, kits⟩ i⟩⟩

end Refine.FrazilRobust.Proof.Parts
