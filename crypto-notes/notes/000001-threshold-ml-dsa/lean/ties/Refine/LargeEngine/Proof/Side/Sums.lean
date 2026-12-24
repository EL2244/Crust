import Refine.LargeEngine.Proof.Rows.Values
/-! # The test of form in a ring with no row -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

theorem sums_val : SUMS.val = 32 := by simp [SUMS]
/-- The bits of byte i among 32 bytes, each as a power of z. -/
theorem byte_digits {ρ : Ring} (q : ρ ≠ .Q) (b : ℕ → ℕ) {i : ℕ} (hi : i < 32) (hb : b i < 256) :
    ∑ k ∈ range 256, (if i = k / 8 ∧ (b (k / 8)).testBit (k % 8) then zed ρ ^ (k % 8) else 0) = digits (zed ρ) (b i) := by
  rw [show 256 = 32 * 8 from rfl, sum_blocks, sum_eq_single_of_mem i (mem_range.2 hi), ← elem_digits q hb, elem, coords_eq q]
  · refine sum_congr rfl fun c hc => ?_
    rw [block_div _ (mem_range.1 hc), block_mod _ (mem_range.1 hc)]
    cases (b i).testBit c <;> simp
  · exact fun a _ ne => sum_eq_zero fun c hc => if_neg fun e => ne ((block_div a (mem_range.1 hc)).symm.trans e.1.symm)

variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [K : HeldLaws H ρ]
/-- Planes for the powers of z up to 14 hold the 32 sums f. -/
def Long (ρ : Ring) (x : Planes Self (UScalar ty)) (f : ℕ → Pt ρ) : Prop :=
  ∃ G, Holds ρ x G ∧ G.planes = 15 ∧ G.count = 32 ∧ ∀ k < 32, ∑ j ∈ range 15, (G.val j k : Pt ρ) * zed ρ ^ j = f k
theorem Long.congr {x : Planes Self (UScalar ty)} {f f' : ℕ → Pt ρ} (h : Long ρ x f) (e : ∀ k < 32, f k = f' k) : Long ρ x f' :=
  let ⟨G, a, b, c, d⟩ := h; ⟨G, a, b, c, fun k hk => (d k hk).trans (e k hk)⟩
include K

section
variable (q : ρ ≠ .Q) (long x : Planes Self (UScalar ty)) (g : Grid) {f : ℕ → Pt ρ} (hl : Long ρ long f) (hx : Holds ρ x g) (hp : g.planes = 8)
include q hl hx hp
theorem add_turned_spec (k c t : Usize) (hk : k.val < 32) (hc : c.val < 8) (ht : t.val < g.count) :
    check.add_turned H long (k, c) x t ⦃ r => Long ρ r fun i => f i + if i = k.val then zed ρ ^ c.val * g.point ρ 0 t.val else 0 ⦄ := by
  have W := words64 H.BaseInst
  have cap := hx.caps.2
  unfold check.add_turned check.add_turned_loop
  refine index_loop _ (fun m r => Long ρ r fun i => f i + if i = k.val then ∑ d ∈ range m, (g.val d t.val : Pt ρ) * zed ρ ^ (d + c.val) else 0)
    _ _ _ _ (by simp) (by simpa using hl) ?_ ?_
  · rintro d it it' o hd nx ⟨G, h1, h2, h3, h4⟩
    have d8 : d.val < 8 := hd
    simp only [check.add_turned_loop.body, nx, bind_tc_ok]
    step with add64 d c (by omega) as ⟨j, hj⟩
    step with Calls.Planes.plane_mut_spec H.BaseInst o G h1 j (by omega) as ⟨s, back, hs, hb⟩
    step with Calls.Planes.plane_spec H.BaseInst x g hx d (by omega) as ⟨s1, hs1⟩
    have r1 := hs.room
    have r2 := hs1.room
    step with Calls.Base.add_lanes_spec H.BaseInst s s1 k t 1#usize (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) hs.reduced
      hs1.reduced as ⟨s2, hs2⟩
    have := hs.add (g := fun i => G.val j.val i + if i = k.val then g.val d.val t.val else 0) hs2 (fun i _ => by
      by_cases e : i = k.val
      · simp [e, hs1.inside _ ht]
      · rw [if_neg (by simp; omega), if_neg e]; simp) fun i hi _ => if_neg (by simp; omega)
    refine ⟨_, rfl, _, hb s2 _ this, h2, h3, fun i hi => ?_⟩
    have each : ∀ a, ((G.setPlane j.val fun i => G.val j.val i + if i = k.val then g.val d.val t.val else 0).val a i : Pt ρ) * zed ρ ^ a =
        G.val a i * zed ρ ^ a + if a = j.val then if i = k.val then (g.val d.val t.val : Pt ρ) * zed ρ ^ j.val else 0 else 0 := fun a => by
      rw [setPlane_val]
      split
      · subst a; by_cases e : i = k.val <;> simp [e, add_mul]
      · simp
    simp only [each, sum_add_distrib, h4 i hi, sum_ite_eq', mem_range, if_pos (show j.val < 15 by omega)]
    rw [sum_range_succ, hj]
    split <;> simp [add_assoc]
  · rintro it it' o nx h
    simp only [check.add_turned_loop.body, nx, bind_tc_ok]
    refine ⟨_, rfl, h.congr fun i _ => ?_⟩
    simp only [point_zero, elem, coords_eq q, mul_sum, pow_add]
    exact congrArg _ (if_congr Iff.rfl (sum_congr rfl fun d _ => by ring) rfl)
theorem add_bytes_spec (b : Array U8 32#usize) (t : Usize) (ht : t.val < g.count) :
    check.add_weighed H long b x t ⦃ r => Long ρ r fun i => f i + digits (zed ρ) (b.val[i]!).val * g.point ρ 0 t.val ⦄ := by
  have W := words64 H.BaseInst
  unfold check.add_weighed check.add_weighed_loop
  step with mul64 8#usize SUMS (by simp [sums_val]) as ⟨n, hn⟩
  rw [sums_val] at hn
  refine index_loop _ (fun m r => Long ρ r fun i => f i + (∑ k ∈ range m,
    if i = k / 8 ∧ (b.val[k / 8]!).val.testBit (k % 8) then zed ρ ^ (k % 8) else 0) * g.point ρ 0 t.val) _ _ _ _ (by simp) (by simpa using hl) ?_ ?_
  · rintro k it it' o hk nx h
    simp only [check.add_weighed_loop.body, nx, bind_tc_ok]
    step as ⟨i, hi⟩
    step with Turns.array_at b i (by simp; omega) as ⟨u, hu⟩
    step as ⟨c, hc⟩
    step with U8.ShiftRight_spec u c (by omega) as ⟨v, hv, _⟩
    step as ⟨w, hw⟩
    have bit : w = 1#u8 ↔ (b.val[k.val / 8]!).val.testBit (k.val % 8) := by
      rw [← hi, ← hu, ← hc, Nat.testBit, ← hv, UScalar.eq_equiv, hw, UScalar.val_and, Nat.and_comm]
      simp [Nat.one_and_eq_mod_two]
    split
    · step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step with add_turned_spec H q o x g h hx hp i5 i6 t (by omega) (by omega) ht as ⟨o', ho'⟩
      refine ⟨_, rfl, ho'.congr fun j _ => ?_⟩
      simp only [sum_range_succ, add_mul, add_assoc, bit.1 ‹_›, hi5, hi6, ite_mul, zero_mul, and_true]
    · refine (spec_ok _).2 ⟨_, rfl, h.congr fun j _ => ?_⟩
      rw [sum_range_succ, if_neg fun e => ‹¬ _› (bit.2 e.2), add_zero]
  · rintro it it' o nx h
    simp only [check.add_weighed_loop.body, nx, bind_tc_ok]
    exact ⟨_, rfl, h.congr fun i hi => by rw [hn, byte_digits q (fun a => (b.val[a]!).val) hi (by scalar_tac)]⟩
theorem add_wires_spec (st : mldsa.keccak.Stream) (T : Tape) (a : ℕ) (hs : From st (T, 32 * a)) (count : Usize) (hc : count.val = g.count) :
    check.add_wires H long st x count ⦃ r st' => From st' (T, 32 * (a + g.count)) ∧
      Long ρ r fun i => f i + ∑ t ∈ range g.count, digits (zed ρ) (T (32 * (a + t) + i)).val * g.point ρ 0 t ⦄ := by
  unfold check.add_wires check.add_wires_loop
  refine index_loop _ (fun m (y : _ × _ × Array U8 32#usize) => From y.2.1 (T, 32 * (a + m)) ∧
    Long ρ y.1 fun i => f i + ∑ t ∈ range m, digits (zed ρ) (T (32 * (a + t) + i)).val * g.point ρ 0 t) _ _ _ _ (by simp) ⟨hs, by simpa using hl⟩ ?_ ?_
  · rintro t it it' ⟨o, st, b⟩ ht nx ⟨hs, h⟩
    simp only [check.add_wires_loop.body, nx, bind_tc_ok, lift, Array.to_slice_mut, Std.uncurry_apply_pair]
    step with SeedEngine.Proof.squeeze_array st b hs as ⟨st', y, hy, hst'⟩
    step with add_bytes_spec H q o x g h hx hp (b.from_slice y) t (hc ▸ ht) as ⟨o', ho'⟩
    refine ⟨_, rfl, hst', ho'.congr fun i hi => ?_⟩
    have l : (b.from_slice y).val.length = 32 := (b.from_slice y).property
    rw [sum_range_succ, add_assoc, bang (by omega), ← bytes_getD, hy, Refine.Mldsa.read, List.getD_eq_getElem _ _ (by simpa using hi),
      List.getElem_ofFn]
  · rintro it it' ⟨o, st, b⟩ nx p
    simp only [check.add_wires_loop.body, nx, bind_tc_ok]
    exact ⟨_, rfl, hc ▸ p⟩
end

omit K in
/-- The points of the tested vectors among the first m. -/
def testedTo (P : Plan) (pts : List Vector) (ρ : Ring) (blind : Wire) (m : ℕ) : List (Pt ρ) :=
  ((List.range m).filter (Tested P ρ blind)).flatMap fun i => (List.range (gridAt pts i).count).map ((gridAt pts i).point ρ 0)
variable (q : ρ ≠ .Q) {P : Plan} {d : Slice base.Data} {pts : List Vector} (hd : AreData d.val pts) (hs : Stands P pts)
include q hd hs
theorem seen_at (w : Usize) (hw : w.val < P.nodes.val.length) (hr : (nodeAt P w.val).ring = ρ) :
    (do let e ← Slice.index_usize d w; base.seen H e) ⦃ r =>
      Holds ρ r (gridAt pts w.val) ∧ (gridAt pts w.val).planes = 8 ∧ (gridAt pts w.val).count = countAt P w ⦄ := by
  step with data_spec hd hs w hw as ⟨e, e1, e2, e3⟩
  rw [hr] at e1 e2
  exact spec_mono (Calls.seen_spec H e _ e1) fun r p => ⟨p.1, e2.trans (coords_eq q), e3⟩
theorem sums_loop_spec (blind : Wire) (long : Planes Self (UScalar ty)) (st : mldsa.keccak.Stream) (T : Tape) (hl : Long ρ long fun _ => 0)
    (hst : From st (T, 0)) : check.sums_loop H ⟨0#usize, P.nodes.len⟩ P.terms P.nodes P.steps P.pools P.last P.tests P.groups P.values d blind long st
      ⦃ r => Long ρ r fun k => ∑ j ∈ range (testedTo P pts ρ blind P.nodes.val.length).length,
        digits (zed ρ) (T (32 * j + k)).val * (testedTo P pts ρ blind P.nodes.val.length).getD j 0 ⦄ := by
  unfold check.sums_loop
  refine index_loop _ (fun m (y : _ × _) => From y.2 (T, 32 * (testedTo P pts ρ blind m).length) ∧ Long ρ y.1 fun k =>
    ∑ j ∈ range (testedTo P pts ρ blind m).length, digits (zed ρ) (T (32 * j + k)).val * (testedTo P pts ρ blind m).getD j 0) _ _ _ _ (by simp)
    ⟨hst, hl⟩ ?_ fun it it' ⟨o, st⟩ nx p => ?_
  · rintro i it it' ⟨o, st⟩ hi nx ⟨hst, h⟩
    simp only [check.sums_loop.body, nx, bind_tc_ok]
    step as ⟨σ, hσ⟩
    subst σ
    step with tested_spec P ρ blind i hi as ⟨b, hb⟩
    split
    · have yes := hb.1 ‹_›
      have next : testedTo P pts ρ blind (i.val + 1) =
          testedTo P pts ρ blind i.val ++ (List.range (gridAt pts i.val).count).map ((gridAt pts i.val).point ρ 0) := by
        simp [testedTo, List.range_succ, List.filter_append, yes]
      rw [← bind_assoc]
      refine spec_bind (seen_at H q hd hs i hi yes.1) fun p ⟨p1, p2, p3⟩ => ?_
      step with node_spec P i hi as ⟨n, hn⟩
      step with add_wires_spec H q o p _ h p1 p2 st T _ hst n.count (hn ▸ p3.symm) as ⟨o', st', hst', ho'⟩
      refine ⟨_, rfl, by simpa [next] using hst', ho'.congr fun k _ => ?_⟩
      rw [next, List.length_append, List.length_map, List.length_range, sum_range_add]
      refine congrArg₂ _ (sum_congr rfl fun j hj => by rw [List.getD_append _ _ _ _ (mem_range.1 hj)]) (sum_congr rfl fun j hj => ?_)
      rw [List.getD_append_right _ _ _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa using hj)]
      simp
    · have no : ¬ Tested P ρ blind i.val := fun e => ‹¬ _› (hb.2 e)
      have next : testedTo P pts ρ blind (i.val + 1) = testedTo P pts ρ blind i.val := by
        simp [testedTo, List.range_succ, List.filter_append, no]
      exact (spec_ok _).2 ⟨_, rfl, next ▸ hst, next ▸ h⟩
  · simp only [check.sums_loop.body, nx, bind_tc_ok]
    exact ⟨_, rfl, p.2⟩
theorem sums_spec (test : Usize) (ht : test.val < P.tests.val.length) (hb : Within P (testAt P test.val).form ρ 32) (g : Array U8 64#usize) :
    check.sums H P d test g ⦃ r => IsData r (some (ρ, sumsOf P pts ρ test.val (bytes g.val))) ⦄ := by
  have W := words64 H.BaseInst
  have eight := coords_eq q
  unfold check.sums
  step as ⟨t, et⟩
  obtain rfl : t = testAt P test.val := et.trans (List.getD_eq_getElem _ _ ht).symm
  step with Calls.Planes.new_spec H.BaseInst 15#usize SUMS (by simp) (by simp [sums_val]) as ⟨long, hl⟩
  rw [K.ring]
  simp only [bind_tc_ok, lift]
  refine spec_bind (SeedEngine.Proof.oracle_spec "large-engine/sums" _ (by unfold Label; decide +kernel)) fun st p => ?_
  have hst : From st (coinsOf ρ "large-engine/sums" (bytes g.val)) := by
    refine (congrArg (Refine.Mldsa.Gives st · 0) (congrArg (oracle _) ?_)).mp p
    cases ρ <;> simp [joined, parts, numberOf, read_discriminant, base.Ring.read_discriminant, bytes, le, Array.make] <;>
      (apply Fin.ext; rcases System.Platform.numBits_eq with e | e <;> simp [byte, IScalar.hcast_val_eq, IScalar.val, e] <;> rw [e] <;> rfl)
  step with sums_loop_spec H q hd hs (testAt P test.val).form long st _ ⟨_, hl, rfl, sums_val, fun _ _ => by simp⟩ hst as ⟨long1, h⟩
  obtain ⟨G, h1, h2, h3, h4⟩ := h
  step with Calls.points.lower_spec H.BaseInst long1 G h1 (by omega) as ⟨out, ho⟩
  rw [← bind_assoc]
  refine spec_bind (seen_at H q hd hs _ hb.1 hb.2.1) fun p ⟨p1, p2, p3⟩ => ?_
  step with Calls.Planes.add_scaled_spec H.BaseInst out _ ho p _ p1 1#u64 1 (scalar_one ρ) (p3.trans (hb.2.2.trans h3.symm)) (by simp [lower, eight, p2])
    as ⟨out1, ho1⟩
  refine spec_mono (Calls.Held.hold_spec H out1) fun r hr => (hr.2 _).2 (ho1.congr_int rfl h3.symm fun c _ i hi => ?_)
  simp only [sumsOf, lower, addScaled_val, ofPoints_val, eight, h4 i (h3 ▸ hi)]
  rfl
omit K q hd hs

theorem sums_of_spec [Fact Words64] {P : Plan} {d : Slice base.Data} {pts : List Vector} (hP : Formed P) (hd : AreData d.val pts)
    (hs : Stands P pts) (test : Usize) (ht : test.val < P.tests.val.length) (hr : (testAt P test.val).rows = none) (g : Array U8 64#usize) :
    check.sums_of P d test g ⦃ r => IsData r (some ((testAt P test.val).ring, sumsOf P pts (testAt P test.val).ring test.val (bytes g.val))) ⦄ := by
  have e : testAt P test.val = P.tests.val[test.val] := List.getD_eq_getElem _ _ ht
  have ok := hP.tests _ (e ▸ List.getElem_mem ht)
  simp only [TestOk, hr] at ok
  have within := within_of ok.1.1
  unfold check.sums_of
  simp only [Build.idx _ _ ht, ← e, bind_tc_ok, Calls.Ring.eq_eq, decide_eq_true_eq]
  rcases ok.2 with r | ⟨r, -⟩ <;> simp only [r, reduceCtorEq, if_true, if_false] at within ⊢
  · exact sums_spec onHuge (ρ := .Huge) nofun hd hs test ht within g
  · exact sums_spec onWide (ρ := .Wide) nofun hd hs test ht within g

end Refine.LargeEngine.Sides
