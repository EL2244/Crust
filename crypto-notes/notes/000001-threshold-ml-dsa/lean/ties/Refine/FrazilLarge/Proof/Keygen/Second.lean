import Refine.FrazilLarge.Proof.Keygen.Given
/-! # The pass of the second batch -/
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

theorem wide_sum (w : alloc.vec.Vec U32) (s : Slice U64) {f : ℕ → ℤ} (lw : w.val.length = 2816) (hs : Plane .Wide 2816 s.val f) :
    keygen.Keygen.tests_loop0_loop0_loop0 ⟨0#usize, profile.BOTH⟩ w s 0#u64 ⦃ r =>
      (r.val : ZMod (LargeEngine.size .Wide)) = (∑ i ∈ range 2816, f i * ((nats w.val).getD i 0 : ℕ) : ℤ) ⦄ := by
  unfold keygen.Keygen.tests_loop0_loop0_loop0
  refine index_loop _ (fun k (r : U64) => (r.val : ZMod (2 ^ 64)) = (∑ i ∈ range k, f i * ((nats w.val).getD i 0 : ℕ) : ℤ)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi n h
    rw [BOTH_val] at hi
    obtain ⟨a1, -, a2⟩ := plane_at (by simp) hs hi
    simp only [keygen.Keygen.tests_loop0_loop0_loop0.body, n, bind_tc_ok, uncurry_apply_pair, lift, sidx s i a1, vget w i (by omega), ← bang a1]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [core.num.U64.wrapping_add_val_eq, Numbers.size64, ZMod.natCast_mod, Nat.cast_add, Numbers.cast_mul, h, sum_range_succ, nats_getD!,
      show (UScalar.cast .U64 w.val[i.val]!).val = w.val[i.val]!.val by scalar_tac, show (s.val[i.val]!.val : ZMod (2 ^ 64)) = f i.val from a2]
    push_cast; rfl
  · intro it it' r n h
    simp only [keygen.Keygen.tests_loop0_loop0_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, BOTH_val ▸ h⟩
theorem long_sum (x : Planes large_engine.base.Q U32) (w : alloc.vec.Vec U32) {g : Grid} (hx : Holds .Q x g) (s : sizes g = (1, 2816))
    (lw : w.val.length = 2816) (hw : ∀ v ∈ nats w.val, v < q) : keygen.Keygen.tests_loop0_loop1 ⟨0#usize, profile.BOTH⟩ x w 0#u64 ⦃ x' r =>
      x' = x ∧ (r.val : Fq) = (∑ i ∈ range 2816, (g.val 0 i + 4) * ((nats w.val).getD i 0 : ℕ) : ℤ) ⦄ := by
  obtain ⟨s1, s2⟩ := Prod.mk.inj s
  have lx : x.data.val.length = 2816 := by rw [hx.length, wordsFor_of_ne (by simp), s1, s2]
  unfold keygen.Keygen.tests_loop0_loop1
  refine index_loop _ (fun k (r : U64) => r.val ≤ k * 2 ^ 47 ∧ (r.val : Fq) = (∑ i ∈ range k, (g.val 0 i + 4) * ((nats w.val).getD i 0 : ℕ) : ℤ))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi n ⟨h1, h2⟩
    rw [BOTH_val] at hi
    have v := word_of (by simp) hx (c := 0) (i := i.val) (by omega) (by omega)
    rw [Nat.zero_mul, Nat.zero_add] at v
    have l1 : x.data.val[i.val]!.val < 8380417 := bang (l := x.data.val) (k := i.val) (by omega) ▸ reduced_q.1 hx.reduced _ (List.getElem_mem _)
    have l2 : w.val[i.val]!.val < 8380417 := bang (l := w.val) (k := i.val) (by omega) ▸ hw _ (List.mem_map_of_mem (List.getElem_mem _))
    simp only [keygen.Keygen.tests_loop0_loop1.body, n, bind_tc_ok, uncurry_apply_pair, lift, vget x.data i (by omega), vget w i (by omega)]
    have c1 : (UScalar.cast .U64 x.data.val[i.val]!).val = x.data.val[i.val]!.val := by scalar_tac
    have c2 : (UScalar.cast .U64 w.val[i.val]!).val = w.val[i.val]!.val := by scalar_tac
    refine spec_bind (U64.add_spec (by rw [c1]; scalar_tac)) fun a ea => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [c1, show (4#u64).val = 4 from rfl] at ea
    have m : a.val * w.val[i.val]!.val ≤ 2 ^ 24 * 2 ^ 23 := Nat.mul_le_mul (by omega) (by omega)
    rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, Numbers.size64, c2, Nat.mod_eq_of_lt (a := a.val * _) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_add, h2, sum_range_succ, ea, nats_getD!, Nat.cast_mul, Nat.cast_add, show (x.data.val[i.val]!.val : Fq) = g.val 0 i.val from v]
    push_cast; rfl
  · rintro it it' r n ⟨-, h⟩
    simp only [keygen.Keygen.tests_loop0_loop1.body, n, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, BOTH_val ▸ h⟩

variable [W : Fact Words64]
theorem wide_put (x z : Planes large_engine.base.Wide U64) (w : alloc.vec.Vec U32) (k : Usize) {g G : Grid} (hx : Holds .Wide x g) (s : sizes g = (8, 2816))
    (hz : Holds .Wide z G) (s' : sizes G = (8, 12)) (hk : k.val < 12) (lw : w.val.length = 2816) :
    keygen.Keygen.tests_loop0_loop0 ⟨0#usize, 8#usize⟩ x w z k ⦃ r => Holds .Wide r ⟨8, 12, fun c j => G.val c j +
      if j = k.val then ∑ i ∈ range 2816, g.val c i * ((nats w.val).getD i 0 : ℕ) else 0⟩ ⦄ := by
  obtain ⟨s1, s2⟩ := Prod.mk.inj s
  obtain ⟨s3, s4⟩ := Prod.mk.inj s'
  unfold keygen.Keygen.tests_loop0_loop0
  refine index_loop _ (fun e r => Holds .Wide r ⟨8, 12, fun c j => G.val c j +
    if c < e ∧ j = k.val then ∑ i ∈ range 2816, g.val c i * ((nats w.val).getD i 0 : ℕ) else 0⟩) _ _ _ _ (by simp) (hz.congr_int s3.symm s4.symm (by simp)) ?_ ?_
  · intro c it it' r hc n h
    have hc : c.val < 8 := by simpa using hc
    simp only [keygen.Keygen.tests_loop0_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (LargeEngine.Calls.Planes.plane_spec _ x g hx c (by omega)) fun u hu => spec_bind (wide_sum w u lw (s2 ▸ hu)) fun v hv =>
      spec_bind (LargeEngine.Calls.Planes.plane_mut_spec _ r _ h c hc) ?_
    rintro ⟨y, back⟩ ⟨p1, p2⟩
    refine spec_bind (put_spec large_engine.base.Wide.Insts.Large_engineBaseBaseU64 y k v p1 hk (by simp) hv) fun y' h2 =>
      (spec_ok _).2 ⟨_, rfl, (p2 y' _ h2).congr_int rfl rfl fun a _ j _ => ?_⟩
    rw [setPlane_val]
    by_cases e : a = c.val
    · subst e; simp only [if_true, lt_irrefl, false_and, if_false, add_zero, Nat.lt_succ_self, true_and]
    · simp only [if_neg e, show a < c.val + 1 ↔ a < c.val by omega]
  · intro it it' r n h
    simp only [keygen.Keygen.tests_loop0_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h.congr_int rfl rfl fun a ha j _ => by simp only [show a < (8#usize).val from ha, true_and]⟩

theorem sums_spec (x z : Planes large_engine.base.Wide U64) (key long : Planes large_engine.base.Q U32) (w : alloc.vec.Vec U32) (st : mldsa.keccak.Stream)
    {g G h H : Grid} {t c} (hx : Holds .Wide x g) (s : sizes g = (8, 2816)) (hz : Holds .Wide z G) (s' : sizes G = (8, 12)) (hk : Holds .Q key h)
    (sk : sizes h = (1, 2816)) (hl : Holds .Q long H) (sl : sizes H = (1, 12)) (lw : w.val.length = 2816) (hs : Gives st t 0)
    (e : manyBelowQ t (12 * 2816) 0 = some c) : keygen.Keygen.tests_loop0 ⟨0#usize, keygen.TESTS⟩ x key w st z long ⦃ key' a b => key' = key ∧
      Holds .Wide a { G with val := fun e k => G.val e k + ∑ i ∈ range 2816, (g.val e i + 0) * (c.1.getD (2816 * k + i) 0 : ℕ) } ∧
      Holds .Q b { H with val := fun e k => H.val e k + ∑ i ∈ range 2816, (h.val e i + 4) * (c.1.getD (2816 * k + i) 0 : ℕ) } ⦄ := by
  obtain ⟨s3, s4⟩ := Prod.mk.inj s'
  obtain ⟨s5, s6⟩ := Prod.mk.inj sl
  unfold keygen.Keygen.tests_loop0 keygen.TESTS
  refine index_loop _ (fun n (y : Planes large_engine.base.Q U32 × alloc.vec.Vec U32 × mldsa.keccak.Stream × Planes large_engine.base.Wide U64 ×
    Planes large_engine.base.Q U32) => y.1 = key ∧ y.2.1.val.length = 2816 ∧
    (∃ i, Gives y.2.2.1 t i ∧ manyBelowQ t (2816 * (12 - n)) i = some (c.1.drop (2816 * n), c.2)) ∧
    Holds .Wide y.2.2.2.1 ⟨8, 12, fun e k => G.val e k + if k < n then ∑ i ∈ range 2816, g.val e i * (c.1.getD (2816 * k + i) 0 : ℕ) else 0⟩ ∧
    Holds .Q y.2.2.2.2 ⟨1, 12, fun e k => H.val e k + if k < n then ∑ i ∈ range 2816, (h.val e i + 4) * (c.1.getD (2816 * k + i) 0 : ℕ) else 0⟩)
    _ _ _ _ (by simp) ⟨rfl, lw, ⟨0, hs, e⟩, hz.congr_int s3.symm s4.symm (by simp), hl.congr_int s5.symm s6.symm (by simp)⟩ ?_ ?_
  · rintro k it it' ⟨_, v, coins, a, b⟩ lt n ⟨rfl, h1, ⟨i, h2, h3⟩, h4, h5⟩
    have lt : k.val < 12 := by simpa using lt
    dsimp only at h1 h2 h4 h5 hk
    rw [show 2816 * (12 - k.val) = 2816 + 2816 * (12 - (k.val + 1)) by omega] at h3
    obtain ⟨j, m1, m2⟩ := many_add h3
    rw [List.drop_drop, ← Nat.mul_succ] at m2
    obtain ⟨f1, f2, -⟩ := manyBelowQ_facts m1
    simp only [keygen.Keygen.tests_loop0.body, n, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (residues_spec coins v.slice h2 (by rw [show v.slice.val.length = 2816 from h1]; exact m1)) ?_
    rintro ⟨coins', u⟩ ⟨r1, r2⟩
    have lu : (⟨u⟩ : alloc.vec.Vec U32).val.length = 2816 := (nats_length u.val).symm.trans (r1 ▸ f1)
    have get (i : ℕ) (hi : i ∈ range 2816) : (nats (⟨u⟩ : alloc.vec.Vec U32).val).getD i 0 = c.1.getD (2816 * k.val + i) 0 := by
      rw [vec_mk_val, r1, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (mem_range.1 hi), List.getElem?_drop, List.getD_eq_getElem?_getD]
    refine spec_bind (wide_put x a ⟨u⟩ k hx s h4 rfl lt lu) fun a' ha => spec_bind (long_sum _ ⟨u⟩ hk sk lu (r1 ▸ f2)) ?_
    rintro ⟨_, sum⟩ ⟨rfl, hsum⟩
    refine spec_bind (reduce_word_spec sum) fun z hz => ?_
    have small : z.val < q := hz ▸ Nat.mod_lt _ (by decide)
    have cz : (UScalar.cast .U64 z).val = z.val := by scalar_tac
    refine spec_bind (put_spec large_engine.base.Q.Insts.Large_engineBaseBaseU32 b.data.slice k _ (Supply.one_plane h5 rfl) lt (fun _ => cz ▸ small)
      (by rw [cz, hz]; exact (ZMod.natCast_mod _ q).trans hsum)) fun s3 h3 => (spec_ok _).2 ⟨_, rfl, rfl, lu, ⟨j, r2, m2⟩,
        ha.congr_int rfl rfl fun e _ j _ => ?_, (Supply.of_one_plane h5 rfl (v := ⟨s3⟩) h3).congr_int rfl rfl fun e he j _ => ?_⟩
    · by_cases d : j = k.val
      · subst d
        simp only [lt_irrefl, if_false, if_true, add_zero, Nat.lt_succ_self]
        exact congrArg _ (sum_congr rfl fun i hi => by rw [get i hi])
      · simp only [if_neg d, add_zero, show j < k.val + 1 ↔ j < k.val by omega]
    · obtain rfl : e = 0 := by simpa using he
      by_cases d : j = k.val
      · subst d
        simp only [lt_irrefl, if_false, if_true, add_zero, Nat.lt_succ_self]
        exact congrArg _ (sum_congr rfl fun i hi => by rw [get i hi])
      · simp only [if_neg d, add_zero, show j < k.val + 1 ↔ j < k.val by omega]
  · rintro it it' ⟨_, v, coins, a, b⟩ n ⟨rfl, -, -, h4, h5⟩
    simp only [keygen.Keygen.tests_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h4.congr_int s3 s4 fun e _ k hk => by simp only [show k < (12#usize).val from hk, if_true, add_zero],
      h5.congr_int s5 s6 fun e _ k hk => by simp only [show k < (12#usize).val from hk, if_true]⟩

theorem tests_spec (K : Keygen) (r : Run) (w : Array Wire 3#usize) {y g key turns under c} (hp : Listed K.profile) (hy : K.kept = some y)
    (fit : IsKept y (kept y)) (sz : Sizes K.profile False (kept y)) (h0 : Shows .Q r w.val 0 1 (valuesOf K.profile * wiresOf K.profile) key)
    (h1 : Shows .Q r w.val 1 1 1280 turns) (h2 : Shows .Bit r w.val 2 8 2 under) (e : Run.digest r = ok (.Ok g))
    (hc : manyBelowQ (oracle "frazil-large/weights" (named (bytes g.val) 2 [])) (12 * 2816) 0 = some c) :
    let y' := { kept y with key := key.part 0 2816, turns }
    Keygen.tests K r w ⦃ x K' => x = .Ok () ∧ K' = { K with kept := K'.kept, view := K'.view, own := K'.own } ∧ (∃ x ∈ K'.kept, IsKept x y') ∧
      bytes K'.view.val = named (bytes g.val) 2 [] ∧ AreData K'.own.val (testsOf y' under c.1) ∧ Sizes K.profile True y' ∧
      Shape 1 (testsOf y' under c.1) (partsOf K.profile 2) ⦄ := by
  have ws := wires_le hp
  obtain ⟨s1, -, s2, lm, -, s3⟩ := sizes_all sz
  have read {Self ty} (H : large_engine.base.Held Self (UScalar ty)) {ρ} [HeldLaws H ρ] (i : Usize) {a n g} (h : Shows ρ r w.val i.val a n g) :
      ∃ u y, Array.index_usize w i = ok u ∧ batch.points H r u = ok (.Ok y) ∧ Holds ρ y g := by
    obtain ⟨a1, a2, u, hu, a3⟩ := h
    obtain ⟨y, p, k⟩ := shows_at H (u := u) ⟨a1, a2, u, rfl, a3⟩
    exact ⟨u, y, by simp [Array.index_usize, Option.mem_def.1 hu], p, k⟩
  obtain ⟨_, x0, i0, e0, k0⟩ := read onQ 0#usize h0
  obtain ⟨_, x1, i1, e1, k1⟩ := read onQ 1#usize h1
  obtain ⟨_, x2, i2, e2, k2⟩ := read onBit 2#usize h2
  obtain ⟨m, em, -, hm⟩ := mask_at fit 4#usize (by simp [lm])
  intro y'
  unfold Keygen.tests
  simp only [hy, i0, i1, i2, e0, e1, e2, e, em, branch_ok, bind_tc_ok, lift, LargeEngine.Calls.Planes.clone_eq _ _ core.clone.CloneU64 fun _ => rfl,
    LargeEngine.Calls.Planes.clone_eq _ _ core.clone.CloneU32 fun _ => rfl]
  refine spec_bind (LargeEngine.Calls.Planes.part_spec _ x0 _ k0 0#usize profile.BOTH (by rw [h0.2.1]; simpa using ws.2.2)) fun p hk =>
    spec_bind (alloc.vec.from_elem_spec _ _ profile.BOTH rfl) fun v ⟨_, lv⟩ =>
    spec_bind (LargeEngine.Calls.Planes.part_spec _ x2 _ k2 0#usize 1#usize (by rw [h2.2.1]; simp)) fun a ha =>
    spec_bind (LargeEngine.Calls.Planes.part_spec _ x2 _ k2 1#usize 1#usize (by rw [h2.2.1]; simp)) fun b hb =>
    spec_bind (LargeEngine.Calls.Planes.add_scaled_spec _ a _ ha b _ hb 1#u64 1 (scalar_one _) rfl le_rfl) fun verdict hv =>
    spec_bind (after_spec g 2#usize _ (v := []) .nil ⟨by simp, by simp⟩) fun ν hν =>
    spec_bind (oracle_spec _ _ (by constructor <;> decide +kernel)) fun st hst => ?_
  rw [show joined _ = named (bytes g.val) 2 [] by simp [joined, Rust.parts, hν]] at hst
  rw [BOTH_val] at hk
  refine spec_bind (sums_spec y.equal y.tests p m v st fit.1 s1 fit.2.2.2.2.2.1 s2 hk (Prod.ext h0.1 rfl) hm s3 (by simpa using lv) hst hc) ?_
  rintro ⟨_, wide, long⟩ ⟨rfl, hw, hl⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, -⟩ := fit
  refine (spec_ok _).2 ⟨rfl, rfl, ⟨_, rfl, f1, f2, f3, f4, f5, f6, f7, hk, k1⟩, hν, .cons hv (.cons hw (.cons hl .nil)), ⟨sz.1, sz.2.1, ?_⟩,
    shape_two.2 ⟨_, _, _, rfl, Prod.ext h2.1 rfl, Prod.ext (Prod.mk.inj s2).1 (Prod.mk.inj s2).2, Prod.ext (Prod.mk.inj s3).1 (Prod.mk.inj s3).2⟩⟩
  simp [y', sizes, h0.1, h1.1, h1.2.1]

end Refine.FrazilLarge.Generation.Small
