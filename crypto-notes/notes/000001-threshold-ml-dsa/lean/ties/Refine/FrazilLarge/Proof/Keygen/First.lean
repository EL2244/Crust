import Refine.FrazilLarge.Proof.Keygen.Tests
/-! # The pass of the first batch -/
noncomputable section
namespace Refine.FrazilLarge.Generation.Small
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open Script (branch_ok branch_err residual_err Shows)
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open frazil_large.keygen (Keygen Host First Stage)
open large_engine.base (Ring Data Planes)
open large_engine.points (Terms)
open large_engine.program (Program Plan Wire)
open large_engine.keys (Keys Request Salt)
open large_engine.run (Run)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (ml65 real expandA)
open Refine.Mldsa (used matrixOf read Gives AllRed)
open Refine.LargeEngine.Proof Refine.LargeEngine.Calls Refine.FrazilLarge.Calls
open Refine.LargeEngine.Build (idx sidx umax)
open Finset
open Refine.LargeEngine.Proof.Gauss (vget vput)

variable [W : Fact Words64]
omit W in
theorem shows_at {Self ty} (H : large_engine.base.Held Self (UScalar ty)) {ρ} [HeldLaws H ρ] {r u a n g} (h : Shows ρ r [u] 0 a n g) :
    ∃ y, batch.points H r u = ok (.Ok y) ∧ Holds ρ y g := by
  obtain ⟨_, y, e, p, k, -⟩ := Shows.read H (w := alloc.slice.Slice.into_vec (Array.make 1#usize [u]).to_slice) 0#usize h
  have := e.symm.trans (Build.idx' (x := u) rfl)
  obtain rfl : _ = u := by simpa using this
  exact ⟨y, p, k⟩

theorem put_bit_spec (r : Run) (u : Wire) (i : Usize) (bits y : Planes large_engine.base.Bit U64) {G g : Grid} (hG : Holds .Bit bits G)
    (s : sizes G = (8, 128)) (hi : i.val < 128) (e : batch.points onBit r u = ok (.Ok y)) (hy : Holds .Bit y g) (s' : g.planes = 8 ∧ g.count = 1) :
    keygen.put_bit r u i bits ⦃ x z => x = .Ok () ∧ Holds .Bit z ⟨8, 128, fun c j => G.val c j + if j = i.val then g.val c 0 else 0⟩ ⦄ := by
  obtain ⟨s1, s2⟩ := Prod.mk.inj s
  unfold keygen.put_bit keygen.put_bit_loop
  simp only [e, branch_ok, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k z => Holds .Bit z ⟨8, 128, fun c j => G.val c j + if c < k ∧ j = i.val then g.val c 0 else 0⟩)
    (fun z => Holds .Bit z ⟨8, 128, fun c j => G.val c j + if j = i.val then g.val c 0 else 0⟩) _ _ _ (by simp)
    (hG.congr_int s1.symm s2.symm (by simp)) ?_ ?_) fun z hz => (spec_ok _).2 ⟨rfl, hz⟩
  · intro c it it' z hc n hz
    have hc : c.val < 8 := by simpa using hc
    simp only [keygen.put_bit_loop.body, n, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (LargeEngine.Calls.Planes.plane_mut_spec _ z _ hz c hc) ?_
    rintro ⟨s, back⟩ ⟨p1, p2⟩
    refine spec_bind (LargeEngine.Calls.Planes.plane_spec _ y g hy c (by omega)) fun v hv => ?_
    have lv : v.val.length = 1 := by rw [hv.length, s'.2]; rfl
    rw [sidx v 0#usize (by simp [lv]), bind_tc_ok]
    refine spec_bind (put_spec large_engine.base.Bit.Insts.Large_engineBaseBaseU64 s i _ (y := g.val c.val 0) p1 hi (by simp) ?_) fun s2 h2 => (spec_ok _).2 ⟨_, rfl, (p2 s2 _ h2).congr_int rfl rfl fun a _ j _ => ?_⟩
    · rw [← hv.inside 0 (by omega), see, LargeEngine.lane, nats_getD_of_lt (by omega), Nat.toNat_testBit]
      simp only [Nat.zero_div, Nat.zero_mod, pow_zero, Nat.div_one]
      exact (ZMod.natCast_mod _ 2).symm
    · rw [setPlane_val]
      by_cases k : a = c.val
      · subst k; simp
      · simp only [if_neg k, show a < c.val + 1 ↔ a < c.val by omega]
  · intro it it' z n hz
    simp only [keygen.put_bit_loop.body, n, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hz.congr_int rfl rfl fun a ha j _ => by simp [show a < 8 from ha]⟩

theorem bits_spec (r : Run) (w : alloc.vec.Vec Wire) (bits : Planes large_engine.base.Bit U64) {bit : ℕ → Grid} (h0 : Holds .Bit bits (.zero 8 128))
    (h : ∀ i < 64, Shows .Bit r w.val i 8 1 (bit i)) : keygen.Keygen.keep_loop1 ⟨0#usize, 128#usize⟩ r w bits (.Ok ()) ⦃ z x =>
      x = .Ok () ∧ Holds .Bit z ⟨8, 128, fun c i => (bit (place i)).val c 0⟩ ⦄ := by
  unfold keygen.Keygen.keep_loop1
  refine index_loop _ (fun k (x : Planes large_engine.base.Bit U64 × core.result.Result Unit Abort) => x.2 = .Ok () ∧
    Holds .Bit x.1 ⟨8, 128, fun c i => if i < k then (bit (place i)).val c 0 else 0⟩) _ _ _ _ (by simp) ⟨rfl, h0.congr_int rfl rfl (by simp)⟩ ?_ ?_
  · rintro i it it' ⟨z, _⟩ hi n ⟨rfl, hz⟩
    have hi : i.val < 128 := by simpa using hi
    simp only [keygen.Keygen.keep_loop1.body, n, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true]
    refine spec_bind (place_spec i hi) fun j hj => ?_
    have s := h j.val (hj ▸ (place_lt _ hi).1)
    obtain ⟨u, y, e1, e2, hy, -⟩ := s.read onBit j
    rw [e1, bind_tc_ok]
    refine spec_bind (put_bit_spec r u i z y hz rfl hi e2 hy ⟨s.1, s.2.1⟩) ?_
    rintro ⟨_, z'⟩ ⟨rfl, h'⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, h'.congr_int rfl rfl fun c _ k _ => ?_⟩
    by_cases e : k = i.val
    · simp [e, hj]
    · simp only [if_neg e, add_zero, show k < i.val + 1 ↔ k < i.val by omega]
  · rintro it it' ⟨z, _⟩ n ⟨rfl, hz⟩
    simp only [keygen.Keygen.keep_loop1.body, n, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hz.congr_int rfl rfl fun c _ k hk => if_pos hk⟩

theorem masks_spec (r : Run) (w : alloc.vec.Vec Wire) (v : alloc.vec.Vec (Planes large_engine.base.Q U32)) {m : List Grid} (hv : v.val = [])
    (len : m.length = 5) (h : ∀ i < 5, ∀ g ∈ m[i]?, Shows .Q r w.val (2 + i) 1 g.count g) :
    keygen.Keygen.keep_loop2 ⟨2#usize, 7#usize⟩ r w v (.Ok ()) ⦃ z x => x = .Ok () ∧ List.Forall₂ (Holds .Q) z.val m ⦄ := by
  have := umax
  unfold keygen.Keygen.keep_loop2
  refine index_loop _ (fun k (x : alloc.vec.Vec (Planes large_engine.base.Q U32) × core.result.Result Unit Abort) => 2 ≤ k ∧ x.2 = .Ok () ∧
    List.Forall₂ (Holds .Q) x.1.val (m.take (k - 2))) _ _ _ _ (by simp) ⟨by simp, rfl, by simp [hv]⟩ ?_ ?_
  · rintro i it it' ⟨z, _⟩ hi n ⟨lo, rfl, hz⟩
    have hi : i.val < 7 := by simpa using hi
    have lt : i.val - 2 < m.length := by omega
    have s := h _ (by omega) _ (List.getElem?_eq_getElem lt)
    rw [show 2 + (i.val - 2) = i.val by omega] at s
    obtain ⟨u, y, e1, e2, hy, -⟩ := s.read onQ i
    have := hz.length_eq
    simp only [keygen.Keygen.keep_loop2.body, n, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true, e1, keygen.put_mask, e2, branch_ok,
      bind_assoc]
    refine spec_bind (alloc.vec.Vec.push_spec z y (by simp at this; omega)) fun z' ez => (spec_ok _).2 ⟨_, rfl, by omega, rfl, ?_⟩
    rw [ez, show i.val + 1 - 2 = i.val - 2 + 1 by omega, List.take_succ_eq_append_getElem lt]
    exact List.rel_append hz (.cons hy .nil)
  · rintro it it' ⟨z, _⟩ n ⟨-, rfl, hz⟩
    simp only [keygen.Keygen.keep_loop2.body, n, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [len])] at hz⟩

theorem masked_spec (x a b : Planes large_engine.base.Wide U64) {g ga gb : Grid} (hx : Holds .Wide x g) (ha : Holds .Wide a ga) (hb : Holds .Wide b gb)
    (s : sizes g = (8, 1)) (sa : sizes ga = (8, 1)) (sb : sizes gb = (8, 1)) :
    keygen.Keygen.keep_loop0 ⟨0#usize, 2#usize⟩ x (Array.make 2#usize [a, b]) ⦃ z => Holds .Wide z (.ofPoints .Wide 1 fun _ =>
      g.point .Wide 0 0 + laneIn .Wide 0 * ga.point .Wide 0 0 + laneIn .Wide 1 * gb.point .Wide 0 0) ⦄ := by
  unfold keygen.Keygen.keep_loop0
  refine index_loop _ (fun k z => ∃ G, Holds .Wide z G ∧ sizes G = (8, 1) ∧ G.point .Wide 0 0 = g.point .Wide 0 0 +
    ∑ i ∈ range k, laneIn .Wide i * ([ga, gb].getD i g).point .Wide 0 0) _ _ _ _ (by simp) ⟨g, hx, s, by simp⟩ ?_ ?_
  · rintro i it it' z hi n ⟨G, h1, h2, h3⟩
    have hi : i.val < 2 := by simpa using hi
    obtain ⟨y, ey, hy, sy⟩ : ∃ y, Array.index_usize (Array.make 2#usize [a, b]) i = ok y ∧ Holds .Wide y ([ga, gb].getD i.val g) ∧
        sizes ([ga, gb].getD i.val g) = (8, 1) := by
      rcases (show i = 0#usize ∨ i = 1#usize by scalar_tac) with rfl | rfl
      exacts [⟨a, rfl, ha, sa⟩, ⟨b, rfl, hb, sb⟩]
    simp only [keygen.Keygen.keep_loop0.body, n, bind_tc_ok, uncurry_apply_pair, lift, ey]
    refine spec_bind (points.lane_in_spec _ (by simp) i (by omega)) fun e he =>
      spec_bind (points.expand_spec _ (by simp) _ 1#usize [laneIn .Wide i.val] (.cons he .nil) (by simp) (by simp) (by simp) (by simp)) fun m ⟨hm, _⟩ => ?_
    obtain ⟨y1, y2⟩ := Prod.mk.inj sy
    obtain ⟨g1, g2⟩ := Prod.mk.inj h2
    refine spec_bind (Matrix.apply_spec _ m _ hm y z _ G hy h1 y1 (g1.trans (by simp [LargeEngine.coords])) (g2.trans y2.symm)) fun z' hz => (spec_ok _).2 ⟨_, rfl, _, hz, h2, ?_⟩
    have := expand_times [laneIn .Wide i.val] 1 ([ga, gb].getD i.val g) 0 0
    rw [sum_range_one] at this
    rw [sum_range_succ, ← add_assoc, ← h3]
    simp only [Grid.point, Mat.apply, addScaled_val, one_mul] at this ⊢
    rw [elem_add]
    exact congrArg _ this
  · rintro it it' z n ⟨G, h1, h2, h3⟩
    simp only [keygen.Keygen.keep_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨g1, g2⟩ := Prod.mk.inj h2
    refine (spec_ok _).2 ⟨_, rfl, h1.congr g1.symm g2.symm fun c hc i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    have : g.point .Wide 0 0 + laneIn .Wide 0 * ga.point .Wide 0 0 + laneIn .Wide 1 * gb.point .Wide 0 0 = G.point .Wide 0 0 := by
      rw [h3, show (2#usize).val = 2 from rfl, sum_range_succ, sum_range_one, add_assoc]; rfl
    rw [ofPoints_val, this, Grid.point, coord_elem_mod _ (show c < coords .Wide from hc.trans_eq g1), Nat.zero_mul, Nat.zero_add]

theorem keep_spec (K : Keygen) (r : Run) (w : First) {y own g} (hp : Listed K.profile) (h : Passed₁ K.profile r w y own) (e : Run.digest r = ok (.Ok g)) :
    Keygen.keep K r w ⦃ x K' => x = .Ok () ∧ K' = { K with kept := K'.kept, view := K'.view, own := K'.own } ∧ (∃ x ∈ K'.kept, IsKept x y) ∧
      bytes K'.view.val = named (bytes g.val) 0 [] ∧ AreData K'.own.val own ∧ Sizes K.profile False y ∧ Shape 1 own (partsOf K.profile 1) ⦄ := by
  obtain ⟨packed, spread, ρ, mask, bit, sz, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl⟩ := h
  have := hp.sizes
  obtain ⟨x1, e1, k1⟩ := shows_at onWide h1
  obtain ⟨x2, e2, k2⟩ := shows_at onWide h2
  obtain ⟨x3, e3, k3⟩ := shows_at onWide h3
  obtain ⟨_, x4, i4, e4, k4, -⟩ := h4.read onWide 0#usize
  obtain ⟨x6, e6, k6⟩ := shows_at onWide h6
  obtain ⟨x7, e7, k7⟩ := shows_at onWide h7
  obtain ⟨x8, e8, k8⟩ := shows_at onWide h8
  obtain ⟨_, x9, i9, e9, k9, -⟩ := h9.read onWide 1#usize
  obtain ⟨x10, e10, k10⟩ := shows_at onBit h10
  have late := sz.2.2
  simp only [if_false, List.map_cons, List.map_nil, List.cons.injEq, sizes, Prod.mk.injEq] at late
  unfold Keygen.keep
  simp only [e1, e2, e3, e4, i4, e6, e7, e8, e9, i9, e10, e, branch_ok, bind_tc_ok, lift]
  refine spec_bind (LargeEngine.Calls.Planes.add_scaled_spec _ x1 _ k1 x4 _ k4 1#u64 1 (scalar_one _) (h4.2.1.trans h1.2.1.symm) (by rw [h1.1, h4.1]))
    fun opened ho => spec_bind (LargeEngine.Calls.Planes.part_spec _ x3 _ k3 0#usize 1#usize (by rw [h3.2.1]; simp; omega)) fun m hm =>
    spec_bind (LargeEngine.Calls.Planes.part_spec _ x8 _ k8 0#usize 1#usize (by rw [h8.2.1]; simp)) fun a ha => ?_
  refine spec_bind (masked_spec m a x2 hm ha k2 (Prod.ext h3.1 rfl) (Prod.ext h8.1 rfl) (Prod.ext h2.1 h2.2.1)) fun masked hmasked => ?_
  refine spec_bind (LargeEngine.Calls.Planes.new_spec _ 8#usize 128#usize (by simp) (by simp)) fun b0 hb0 => spec_bind (bits_spec r w.bits b0 hb0 h5) ?_
  rintro ⟨bits, _⟩ ⟨rfl, hbits⟩
  refine spec_bind (masks_spec r w.masks _ rfl (by simpa using congrArg List.length sz.2.1) h11) ?_
  rintro ⟨masks, _⟩ ⟨rfl, hmasks⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (LargeEngine.Calls.Planes.new_spec _ 1#usize 0#usize (by simp) (by simp)) fun key hk =>
    spec_bind (LargeEngine.Calls.Planes.new_spec _ 1#usize 0#usize (by simp) (by simp)) fun turns ht =>
    spec_bind (after_spec g 0#usize _ (v := []) .nil ⟨by simp, by simp⟩) fun ν hν => (spec_ok _).2 ⟨rfl, rfl, ⟨_, rfl, k6, k7, k8, h12 ▸ hbits, hmasks, k9, k10,
      hk.congr late.1.1 late.1.2 (by simp), ht.congr late.2.1.1 late.2.1.2 (by simp)⟩, hν, .cons ho (.cons hmasked .nil), sz,
      (shape_one hp).2 ⟨_, _, rfl, Prod.ext h1.1 h1.2.1, rfl⟩⟩

end Refine.FrazilLarge.Generation.Small
