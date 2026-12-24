import Refine.FrazilLarge.Proof.Keygen.First
/-! # The given vectors and the pass of the second batch -/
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

theorem sizes_all {p : Profile} {late : Prop} {y : Kept} (h : Sizes p late y) : sizes y.equal = (8, 2816) ∧ sizes y.bits = (8, 128) ∧
    sizes y.tests = (8, 12) ∧ y.masks.length = 5 ∧ (∀ i < 4, sizes (y.masks.getD i (.zero 0 0)) = (1, wiresOf p)) ∧
    sizes (y.masks.getD 4 (.zero 0 0)) = (1, 12) := by
  obtain ⟨h1, h2, -⟩ := h
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h1
  have len : y.masks.length = 5 := by simpa using congrArg List.length h2
  have get (i : ℕ) (hi : i < 5) := (List.getElem_map sizes (l := y.masks) (h := by simpa [len] using hi)).symm.trans (List.getElem_of_eq h2 _)
  refine ⟨h1.1, h1.2.2.2.1, h1.2.2.2.2.1, len, fun i hi => ?_, ?_⟩ <;> rw [List.getD_eq_getElem _ _ (by omega), get _ (by omega)]
  · interval_cases i <;> rfl
  · rfl
theorem mask_at {x : keygen.Kept} {y : Kept} (h : IsKept x y) (i : Usize) (hi : i.val < y.masks.length) : ∃ m, alloc.vec.Vec.index
    (core.slice.index.SliceIndexUsizeSlice _) x.masks i = ok m ∧ x.masks.index_usize i = ok m ∧ Holds .Q m (y.masks.getD i.val (.zero 0 0)) := by
  have lt := h.2.2.2.2.1.length_eq ▸ hi
  refine ⟨_, idx _ i lt, by rw [← alloc.vec.Vec.index_slice_index, idx _ i lt], ?_⟩
  rw [List.getD_eq_getElem _ _ hi]
  exact (List.forall₂_iff_get.1 h.2.2.2.2.1).2 _ lt hi
theorem many_add {t : Tape} {m n : ℕ} : ∀ {i x}, manyBelowQ t (m + n) i = some x →
    ∃ k, manyBelowQ t m i = some (x.1.take m, k) ∧ manyBelowQ t n k = some (x.1.drop m, x.2) := by
  induction m with
  | zero => exact fun {i x} e => ⟨i, rfl, by simpa using e⟩
  | succ m ih =>
    intro i x e
    rw [Nat.succ_add, manyBelowQ, Option.bind_eq_some_iff] at e
    obtain ⟨a, ea, e⟩ := e
    obtain ⟨b, eb, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨k, h1, h2⟩ := ih eb
    exact ⟨k, by simp [manyBelowQ, ea, h1], h2⟩

variable [W : Fact Words64]
theorem bounds_spec (caps shown : Array U64 2#usize) (x : Planes large_engine.base.Wide U64) (z : Planes large_engine.base.Bit U64) {g : Grid} {m : ℕ}
    (hc : nats caps.val = [138100, 1912958658]) (hx : Holds .Wide x g) (hg : 8 ≤ g.planes ∧ g.count = 1) (hm : 2 ≤ m) (hz : Holds .Bit z (.zero m 128)) :
    keygen.Keygen.given_loop3 ⟨0#usize, 2#usize⟩ caps shown x z ⦃ a r => nats a.val = [valueOf .Wide g 0 0, valueOf .Wide g 1 0] ∧ Holds .Bit r
      ⟨m, 128, fun b i => if b < 2 then (((valueOf .Wide g b 0 + if i % 2 = 0 then 1 else 2 ^ 64 - [138100, 1912958658][b]!) % 2 ^ 64).testBit
        (place i)).toNat else 0⟩ ⦄ := by
  let f (b i : ℕ) : ℕ := (((valueOf .Wide g b 0 + if i % 2 = 0 then 1 else 2 ^ 64 - [138100, 1912958658][b]!) % 2 ^ 64).testBit (place i)).toNat
  unfold keygen.Keygen.given_loop3
  refine index_loop _ (fun k (y : Array U64 2#usize × Planes large_engine.base.Bit U64) => (∀ b < k, y.1.val[b]!.val = valueOf .Wide g b 0) ∧
    Holds .Bit y.2 ⟨m, 128, fun b i => if b < k then f b i else 0⟩) _ _ _ _ (by simp) ⟨by simp, hz.congr_int rfl rfl (by simp)⟩ ?_ ?_
  · rintro b it it' ⟨a, r⟩ hb n ⟨h1, h2⟩
    have hb : b.val < 2 := by simpa using hb
    simp only [keygen.Keygen.given_loop3.body, n, bind_tc_ok, uncurry_apply_pair, lift, Gauss.aget caps b hb]
    refine spec_bind (value_spec _ (.inr rfl) x hx b 0#usize (by omega) (by simp [hg])) fun v hv => ?_
    step as ⟨a', ea⟩
    have at' : a'.val[b.val]! = v := by rw [ea, Array.set_val_eq, Gauss.bang_set v (by simpa using hb), if_pos rfl]
    simp only [Gauss.aget a' b hb, at', bind_tc_ok]
    generalize eb : Array.make 2#usize [core.num.U64.wrapping_add v 1#u64, core.num.U64.wrapping_sub v caps.val[b.val]!] _ = both
    have val (i : ℕ) : both.val[i % 2]!.val = (valueOf .Wide g b.val 0 + if i % 2 = 0 then 1 else 2 ^ 64 - [138100, 1912958658][b.val]!) % 2 ^ 64 := by
      rw [← eb, ← hc, nats_bang, ← show v.val = valueOf .Wide g b.val 0 from hv]
      rcases Nat.mod_two_eq_zero_or_one i with k | k <;> rw [k]
      · exact (core.num.U64.wrapping_add_val_eq v 1#u64).trans (by rw [Numbers.size64]; rfl)
      · exact (core.num.U64.wrapping_sub_val_eq v _).trans (by rw [Numbers.size64]; rfl)
    unfold keygen.Keygen.given_loop3_loop0
    refine spec_bind (index_loop _ (fun k r => Holds .Bit r ⟨m, 128, fun c i => if c < b.val ∨ c = b.val ∧ i < k then f c i else 0⟩)
      (fun r => Holds .Bit r ⟨m, 128, fun c i => if c < b.val + 1 then f c i else 0⟩) _ _ _ (by simp) (h2.congr_int rfl rfl (by simp)) ?_ ?_)
      fun r' hr => (spec_ok _).2 ⟨_, rfl, fun c hc' => ?_, hr⟩
    · intro i it it' r hi n hr
      have hi : i.val < 128 := by simpa using hi
      simp only [keygen.Keygen.given_loop3_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (LargeEngine.Calls.Planes.plane_mut_spec _ r _ hr b (by show _ < m; omega)) ?_
      rintro ⟨s, back⟩ ⟨p1, p2⟩
      step as ⟨i1, e1⟩
      rw [Gauss.aget both i1 (by simp; omega), bind_tc_ok]
      refine spec_bind (place_spec i hi) fun i3 e3 => ?_
      have := (place_lt _ hi).1
      step as ⟨i4, e4, _⟩
      refine spec_bind (put_spec large_engine.base.Bit.Insts.Large_engineBaseBaseU64 s i i4 (y := f b.val i.val) p1 hi (by simp) ?_) fun s2 h2 =>
        (spec_ok _).2 ⟨_, rfl, (p2 s2 _ h2).congr_int rfl rfl fun c _ j _ => ?_⟩
      · simp only [f]
        rw [e4, e1, val, e3, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow, Int.cast_natCast]
        exact (ZMod.natCast_mod _ 2).symm
      · rw [setPlane_val]
        by_cases k : c = b.val
        · subst k
          by_cases l : j = i.val
          · simp [l]
          · simp [l, show j < i.val + 1 ↔ j < i.val by omega]
        · simp [k]
    · intro it it' r n hr
      simp only [keygen.Keygen.given_loop3_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, hr.congr_int rfl rfl fun c _ j hj => ?_⟩
      simp only [show j < (128#usize).val from hj, and_true, show c < b.val ∨ c = b.val ↔ c < b.val + 1 by omega]
    · by_cases k : c = b.val
      · rw [k, at', hv]; rfl
      · rw [ea, Array.set_val_eq, Gauss.bang_set v (by simpa using hb), if_neg k]; exact h1 c (by omega)
  · rintro it it' ⟨a, r⟩ n ⟨h1, h2⟩
    simp only [keygen.Keygen.given_loop3.body, n, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp) fun i _ hi => ?_, h2⟩
    have hi : i < 2 := by simpa using hi
    rw [← bang, nats_bang, h1 i hi]
    interval_cases i <;> rfl

theorem given_spec (K : Keygen) (me : Usize) (slots : Slice Data) {shown y} (hp : Listed K.profile) (caps : nats K.caps.val = [138100, 1912958658])
    (hm : me.val < K.profile.terms.n.val) (hy : K.kept = some y) (fit : IsKept y (kept y)) (sz : Sizes K.profile False (kept y))
    (hs : AreData slots.val shown) (s : Shape K.profile.terms.slots.val shown (partsOf K.profile 1)) :
    let D := [valueOf .Wide (partNo shown 1) 0 0, valueOf .Wide (partNo shown 1) 1 0]
    Keygen.given K me slots ⦃ r K' => K' = { K with shown := K'.shown } ∧ nats K'.shown.val = D ∧ if 2 ^ 64 - 1 ∉ D then
      ∃ G, r = .Ok G ∧ AreData G.val (givenOf K.profile me.val (kept y) shown) else r = .Err .Test ⦄ := by
  have := umax
  have ps := hp.sizes
  have ws := wires_le hp
  have ts := hp.seated.turns_le
  obtain ⟨g0, g1, rfl, e0, e1⟩ := (shape_one hp).1 s
  simp only [sizes, Prod.mk.injEq] at e0 e1
  obtain ⟨_, x0, i0, v0, h0⟩ := view_at onWide 0#usize hs rfl
  obtain ⟨_, x1, i1, v1, h1⟩ := view_at onWide 1#usize hs rfl
  obtain ⟨-, sb, -, lm, sm, -⟩ := sizes_all sz
  have top : K.profile.terms.slots.val * (4 * wiresOf K.profile) ≤ 17 * (4 * 352) := Nat.mul_le_mul (by omega) (by omega)
  have same : valuesOf K.profile * wiresOf K.profile = K.profile.terms.slots.val * (4 * wiresOf K.profile) := by rw [valuesOf]; ring
  have eq : (UScalar.cast .U64 mldsa.ring.Q).val = q := by rw [UScalar.cast_val_eq, Refine.Mldsa.Q_val]; rfl
  intro D
  unfold Keygen.given
  simp only [i0, i1, v0, v1, branch_ok, bind_tc_ok, hy, lift, LargeEngine.Calls.Planes.clone_eq _ _ core.clone.CloneU64 fun _ => rfl]
  refine spec_bind (wires_spec _ hp) fun count hc => spec_bind (enter_spec _ (by simp) _ hp.valid (by omega) me hm) fun into ⟨hto, high⟩ => ?_
  step as ⟨i, ei⟩
  refine spec_bind (LargeEngine.Calls.Planes.new_spec _ _ i (by omega) (by omega)) fun values hv =>
    spec_bind (Profile.values_spec _ hp.seated) fun n hn => spec_bind (Usize.mul_spec (by rw [hn, hc]; omega)) fun all ea => ?_
  obtain ⟨a1, a2, a3⟩ := zero_length (by simp) hv
  rw [hn, hc, same] at ea
  rw [hc] at ei
  unfold keygen.Keygen.given_loop0
  refine spec_bind (data_loop _ id (fun j v => v.val < q ∧ (v.val : Fq) = ((valueOf .Wide g0 (j / wiresOf K.profile) (j % wiresOf K.profile) : ℤ) - 4 : ℤ))
    all values (by rw [a3, ei, ea]) ?_ ?_) ?_
  · intro j it it' z hj n lz _
    have d : j.val / wiresOf K.profile < 4 * K.profile.terms.slots.val := Nat.div_lt_of_lt_mul (by rw [ea] at hj; nlinarith)
    have md := Nat.mod_lt j.val (show 0 < wiresOf K.profile by omega)
    simp only [keygen.Keygen.given_loop0.body, n, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨j1, f1⟩
    step as ⟨j2, f2⟩
    rw [hc] at f1 f2
    refine spec_bind (value_spec _ (.inr rfl) x0 h0 j1 j2 (by omega) (by omega)) fun v hv => spec_bind (UScalar.rem_spec _ (by rw [eq]; decide)) fun e he => ?_
    rw [eq] at he
    have lt : e.val < q := he ▸ Nat.mod_lt _ (by decide)
    have ce : (UScalar.cast .U32 e).val = e.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt.trans (by decide))
    refine spec_bind (Refine.Mldsa.sub_spec _ 4#u32 (ce ▸ lt) (by decide)) fun u ⟨u1, u2⟩ => ?_
    rw [vlend z.data j (by omega), bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨u, rfl, u1, u2.trans ?_⟩
    rw [ce, he, hv, f1, f2]
    push_cast
    exact congrArg (fun x : Fq => x - 4) (ZMod.natCast_mod _ q)
  · intro it it' z n
    simp only [keygen.Keygen.given_loop0.body, n, bind_tc_ok, uncurry_apply_pair, id]
  rintro values' ⟨_, rfl, b1, b2, b3, b4⟩
  rw [ea] at b3 b4
  have hV : Holds .Q values' ⟨K.profile.terms.slots.val, 4 * wiresOf K.profile, fun s i =>
      (valueOf .Wide g0 (4 * s + i / wiresOf K.profile) (i % wiresOf K.profile) : ℤ) - 4⟩ := by
    refine holds_words (by simp) (b1 ▸ a1) (b2 ▸ a2.trans ei) ⟨by simp; omega, by simp; omega⟩ b3 (fun j hj => (b4 j hj).1) fun c hc' j hj => ?_
    refine (b4 _ (index_lt hc' hj)).2.trans ?_
    rw [show c * (4 * wiresOf K.profile) + j = j + wiresOf K.profile * (4 * c) by ring, Nat.add_mul_div_left _ _ ws.1, Nat.add_mul_mod_self_left,
      add_comm (j / _)]
    rfl
  refine spec_bind (Matrix.times_spec _ into _ hto values' _ hV (by simp [enter, LargeEngine.lanes])) fun gap hgap => ?_
  generalize eG : Mat.times _ _ = G at hgap
  have sG : G.planes = 1 ∧ G.count = 4 * wiresOf K.profile := by rw [← eG]; exact ⟨rfl, rfl⟩
  have lG : gap.data.val.length = 4 * wiresOf K.profile := by rw [hgap.length, wordsFor_of_ne (by simp), sG.1, sG.2, one_mul]
  refine spec_bind (Profile.turns_spec _ hp.seated) fun t ht => spec_bind (LargeEngine.Calls.Planes.new_spec _ 1#usize t (by simp) (by omega)) fun picks hpk => ?_
  obtain ⟨c1, c2, c3⟩ := zero_length (by simp) hpk
  step as ⟨i4, e4⟩
  rw [hc] at e4
  unfold keygen.Keygen.given_loop1
  refine spec_bind (data_loop _ (y, ·) (fun j v => v.val < q ∧ (v.val : Fq) = (G.val 0 j - ((kept y).masks.getD (j / wiresOf K.profile) (.zero 0 0)).val 0
    (j % wiresOf K.profile) : ℤ)) i4 gap (lG.trans e4.symm) ?_ ?_) ?_
  · intro j it it' z hj n lz ez
    have d : j.val / wiresOf K.profile < 4 := Nat.div_lt_of_lt_mul (by omega)
    have md := Nat.mod_lt j.val (show 0 < wiresOf K.profile by omega)
    simp only [keygen.Keygen.given_loop1.body, n, bind_tc_ok, uncurry_apply_pair, vget z.data j (by omega), ez]
    step as ⟨j1, f1⟩
    rw [hc] at f1
    obtain ⟨m, -, em, hm⟩ := mask_at fit j1 (by omega)
    obtain ⟨m1, m2⟩ := Prod.mk.inj (sm j1.val (by omega))
    have lm : m.data.val.length = wiresOf K.profile := by rw [hm.length, wordsFor_of_ne (by simp), m1, m2, one_mul]
    rw [em, bind_tc_ok]
    step as ⟨j2, f2⟩
    rw [hc] at f2
    have w1 := word_of (by simp) hgap (c := 0) (i := j.val) (by omega) (by omega)
    have w2 := word_of (by simp) hm (c := 0) (i := j2.val) (by omega) (by omega)
    rw [Nat.zero_mul, Nat.zero_add] at w1 w2
    rw [vat m.data j2 (by omega), bind_tc_ok]
    refine spec_bind (Refine.Mldsa.sub_spec _ _ (bang (l := gap.data.val) (k := j.val) (by omega) ▸ reduced_q.1 hgap.reduced _ (List.getElem_mem _))
      (bang (l := m.data.val) (k := j2.val) (by omega) ▸ reduced_q.1 hm.reduced _ (List.getElem_mem _))) fun u ⟨u1, u2⟩ => ?_
    rw [vlend z.data j (by omega), bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨u, rfl, u1, u2.trans ((congrArg₂ (· - ·) w1 w2).trans (by rw [f1, f2]; exact (Int.cast_sub _ _).symm))⟩
  · intro it it' z n
    simp only [keygen.Keygen.given_loop1.body, n, bind_tc_ok, uncurry_apply_pair]
  rintro _ ⟨gap', rfl, d1, d2, d3, d4⟩
  rw [e4] at d3 d4
  refine spec_bind (Profile.turns_spec _ hp.seated) fun t' ht' => ?_
  unfold keygen.Keygen.given_loop2
  refine spec_bind (data_loop _ id (fun j v => v.val < q ∧ (v.val : Fq) = (enter .Q K.profile.terms me.val).val 0 j) t' picks
    (by rw [c3, ht', ht]; simp) ?_ ?_) ?_
  · intro j it it' z hj n lz _
    have lt : j.val < (enter .Q K.profile.terms me.val).cols := by simp [enter, LargeEngine.lanes]; omega
    have one := hto.entry (by simp) (r := 0) (c := j.val) (by simp [enter, LargeEngine.coords]) lt
    rw [Nat.zero_mul, Nat.zero_add] at one
    have ce : (UScalar.cast .U32 into.at.val[j.val]!).val = into.at.val[j.val]!.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (one.1.trans (by decide))
    simp only [keygen.Keygen.given_loop2.body, n, bind_tc_ok, uncurry_apply_pair, lift, vput z.data j (by omega),
      vget into.at j (by rw [hto.length]; simpa [enter, LargeEngine.coords] using lt)]
    exact (spec_ok _).2 ⟨_, rfl, ce ▸ one.1, ce ▸ (Int.cast_natCast _).symm.trans one.2⟩
  · intro it it' z n
    simp only [keygen.Keygen.given_loop2.body, n, bind_tc_ok, uncurry_apply_pair, id]
  rintro picks' ⟨_, rfl, k1, k2, k3, k4⟩
  rw [ht'] at k3 k4
  have vs := hp.seated.values
  refine spec_bind (Profile.values_spec _ hp.seated) fun n' hn' => spec_bind (LargeEngine.Calls.Planes.new_spec _ n' 128#usize (by omega) (by simp))
    fun b0 hb0 => spec_bind (bounds_spec K.caps K.shown x1 b0 caps h1 ⟨by omega, e1.2⟩ (by omega) hb0) ?_
  rintro ⟨a, bounds⟩ ⟨ha, hb⟩
  have d0 : a.val[(0#usize).val]!.val = D[0]! := by rw [← nats_bang, ha]; rfl
  have d1' : a.val[(1#usize).val]!.val = D[1]! := by rw [← nats_bang, ha]; rfl
  have mx : core.num.U64.MAX.val = 2 ^ 64 - 1 := by simp [U64.rMax]
  have mem : 2 ^ 64 - 1 ∈ D ↔ a.val[(0#usize).val]! = core.num.U64.MAX ∨ a.val[(1#usize).val]! = core.num.U64.MAX := by
    rw [UScalar.eq_equiv, UScalar.eq_equiv, d0, d1', mx, eq_comm, eq_comm (b := 2 ^ 64 - 1)]; simp [D]
  simp only [uncurry_apply_pair, Gauss.aget a 0#usize (by simp), Gauss.aget a 1#usize (by simp), bind_tc_ok]
  split <;> rename_i m0
  · exact (spec_ok _).2 ⟨by rw [← hy], ha, (if_neg (not_not.2 (mem.2 (.inl m0)))).mpr rfl⟩
  split <;> rename_i m1
  · exact (spec_ok _).2 ⟨by rw [← hy], ha, (if_neg (not_not.2 (mem.2 (.inr m1)))).mpr rfl⟩
  refine spec_bind (enter_spec _ (by simp) _ hp.valid (by omega) me hm) fun m ⟨hm', _⟩ =>
    spec_bind (Matrix.times_spec _ m _ hm' bounds _ hb hn') fun z hz => (spec_ok _).2 ⟨by rw [← hy], ha, (if_pos fun h => (mem.1 h).elim m0 m1).mpr
      ⟨_, rfl, .cons ?_ (.cons ?_ (.cons fit.2.2.2.1 (.cons (hn' ▸ hz) .nil)))⟩⟩
  · show Holds .Q gap' { Mat.times _ _ with val := _ }
    erw [eG]
    refine holds_words (by simp) (d1 ▸ hgap.planes) (d2 ▸ hgap.count) hgap.caps (by rw [d3, sG.1, sG.2, one_mul])
      (fun j hj => (d4 j (by simpa [sG] using hj)).1) fun c hc' j hj => ?_
    obtain rfl : c = 0 := by simpa [sG] using hc'
    rw [Nat.zero_mul, Nat.zero_add]
    exact (d4 j (sG.2 ▸ hj)).2
  · refine holds_words (by simp) (k1 ▸ c1) (k2 ▸ c2.trans ht) ⟨by simp, by simp; omega⟩ (by simpa using k3)
      (fun j hj => (k4 j (by simpa using hj)).1) fun c hc' j hj => ?_
    obtain rfl : c = 0 := by simpa using hc'
    rw [Nat.zero_mul, Nat.zero_add]
    exact (k4 j hj).2

end Refine.FrazilLarge.Generation.Small
