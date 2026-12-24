import Refine.Glaze.Proof.Centred.Names
import Refine.Glaze.Proof.Rotation.Pair
/-! # A trial of Rate -/
noncomputable section
namespace Refine.Glaze.Centred
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering Steer Steer.Tab
open Common (Bytes Fq q)
open Fips204 (R Rq highBits useHint)
open Mldsa (par read intProduct Gives Poly rq ri r2 Red)
open Ans (q_eq)
open Comb (vec_read format_set)

theorem noise_runs {f i} (d) (h : Gives d f i) (dev : I64) (hd : |dev.val| < 2 ^ 20) : Runs (centred.noise d dev) (noise dev.val f i)
    fun r y => Gives r.2 f y.2 ∧ ∀ t < 256, (r.1.val[t]!).val = y.1[t]! ∧ |y.1[t]!| < 2 ^ 30 := by
  suffices this : ∀ n : Usize, n.val = 128 → ∀ o, Runs (centred.noise_loop ⟨0#usize, n⟩ d dev o) (draws (Rotation.pair f) n.val i)
      fun r p => Gives r.2 f p.2 ∧ ∀ t < 256,
        let y := ((p.1.flatMap fun g : ℤ × ℤ => [g.1, g.2]).map (Rotation.mul dev.val))[t]!; (r.1.val[t]!).val = y ∧ |y| < 2 ^ 30 by
    unfold noise centred.noise
    generalize draws (Rotation.pair f) = D at this ⊢
    replace this := this 128#usize rfl (Array.repeat 256#usize 0#i64)
    rw [show (128#usize : Usize).val = 128 from rfl] at this
    generalize D 128 i = s at this
    cases s <;> exact this
  intro n hn o
  unfold centred.noise_loop
  refine Runs.draws_loop _ _ (fun xs j (s : draw.Draw × Ints) => Gives s.1 f j ∧ ∀ t < 2 * xs.length,
      let y := ((xs.flatMap fun g : ℤ × ℤ => [g.1, g.2]).map (Rotation.mul dev.val))[t]!; (s.2.val[t]!).val = y ∧ |y| < 2 ^ 30)
    _ n _ i ⟨h, nofun⟩ ?_ ?_
  · rintro k it it' ⟨d, o⟩ xs j hk e lx ⟨g, ho⟩
    have hk : k.val < 128 := hn ▸ hk
    simp only [centred.noise_loop.body, e, bind_tc_ok, lift]
    rw [← Option.map_id' (x := Rotation.pair f j)]
    refine Runs.map (Rotation.pair_runs d g) ?_
    rintro ⟨⟨a, b⟩, d1⟩ ⟨_, j'⟩ hp ⟨rfl, g1⟩
    obtain ⟨b1, b2⟩ := Rotation.pair_le hp
    dsimp only at b1 b2 g1 ⊢
    have c : (IScalar.cast .I128 dev).val = dev.val := by scalar_tac
    have one (x : I128) (hx : |x.val| ≤ 29 * 2 ^ 47) : quick.mul (IScalar.cast .I128 dev) x ⦃ r =>
        (IScalar.cast .I64 r).val = Rotation.mul dev.val x.val ∧ |Rotation.mul dev.val x.val| < 2 ^ 30 ⦄ := by
      have p : |dev.val * x.val| ≤ 2 ^ 20 * (29 * 2 ^ 47) := by rw [abs_mul]; exact mul_le_mul hd.le hx (abs_nonneg _) (by positivity)
      refine spec_mono (Rotation.qmul_spec _ x (by rw [c]; omega)) fun r er => ?_
      rw [c] at er
      have : |r.val| < 2 ^ 30 := by rw [er, Rotation.mul, roundedUp, abs_lt]; rw [abs_le] at p; omega
      refine ⟨?_, er ▸ this⟩
      rw [← er, IScalar.cast_val_eq]; rw [abs_lt] at this
      exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
    step with one a b1 as ⟨x, x1, x2⟩
    step as ⟨i3, e3⟩
    step as ⟨o1, eo1⟩
    step with one b b2 as ⟨y, y1, y2⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨o2, eo2⟩
    refine ⟨_, rfl, g1, fun t ht => ?_⟩
    have ll : ((xs.flatMap fun g : ℤ × ℤ => [g.1, g.2]).map (Rotation.mul dev.val)).length = 2 * k.val := by
      rw [List.length_map, Fips204.length_flatMap_const _ _ 2 (fun _ => rfl), lx, Nat.mul_comm]
    rw [List.length_append, lx] at ht
    rw [lx] at ho
    dsimp only
    rw [List.flatMap_append, List.map_append, eo2, eo1, Mldsa.set_get _ _ _ _ (by show i8.val < 256; omega),
      Mldsa.set_get _ _ _ _ (by show i3.val < 256; omega)]
    generalize (xs.flatMap fun g : ℤ × ℤ => [g.1, g.2]).map (Rotation.mul dev.val) = L at ll ho
    have (t : ℕ) : (L ++ ([(a.val, b.val)].flatMap fun g : ℤ × ℤ => [g.1, g.2]).map (Rotation.mul dev.val))[t]! =
        if t = 2 * k.val + 1 then Rotation.mul dev.val b.val else if t = 2 * k.val then Rotation.mul dev.val a.val else L[t]! := by
      rw [show L ++ _ = (L ++ [Rotation.mul dev.val a.val]) ++ [Rotation.mul dev.val b.val] by simp, snoc_get, snoc_get]; simp [ll]
    rw [this, e8, e7, e3]
    split_ifs
    exacts [⟨y1, y2⟩, ⟨x1, x2⟩, ho t (by simp at ht; omega)]
  · rintro it it' ⟨d, o⟩ xs j e lx ⟨g, ho⟩
    simp only [centred.noise_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g, fun t ht => ho t (by rw [lx, hn]; exact ht)⟩

theorem two_bytes_spec {f i} (d) (h : Gives d f i) (m : U16) (w : ℕ) (hm : m.val = 2 ^ w - 1) : centred.two_bytes d m ⦃ a d' =>
    (∀ j < 256, (a.val[j]!).val = number (read f (i + 2 * j) 2) % 2 ^ w) ∧ Gives d' f (i + 512) ⦄ := by
  unfold centred.two_bytes
  step as ⟨s, back, hs, hb⟩
  have ls : s.length = 512 := by rw [Slice.length, hs]; exact (Array.repeat 512#usize 0#u8).property
  step with fill_spec d s h as ⟨d1, y, h1, h2, h3⟩
  rw [ls] at h1 h2 h3
  have eb : (back y).val = y.val := by rw [hb]; exact back_val _ _ h1
  unfold centred.two_bytes_loop
  refine spec_bind (fill_loop _ (fun j (v : U16) => v.val = number (read f (i + 2 * j) 2) % 2 ^ w) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr => (spec_ok _).2 ⟨fun j hj => hr.1 j (Nat.zero_le _) hj, h3⟩
  · intro j it it' z _ hj e _ _
    have hj : j.val < 256 := hj
    simp only [centred.two_bytes_loop.body, e, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step with Mldsa.read_spec (back y) i1 (by show _ < 512; omega) as ⟨a, ea⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step with Mldsa.read_spec (back y) i4 (by show _ < 512; omega) as ⟨b, eb'⟩
    step as ⟨z', ez⟩
    refine ⟨_, ?_, by rw [ez]⟩
    have g (t : ℕ) (ht : t < 512) : byte y.val[t]! = f (i + t) := by
      have := congrArg (·[t]!) h2
      simp only [Mldsa.read, bytes] at this
      have l : t < y.val.length := ht.trans_eq h1.symm
      rwa [getElem!_pos _ t (by rwa [List.length_map]), getElem!_pos _ t (by rwa [List.length_ofFn]), List.getElem_map, List.getElem_ofFn,
        ← getElem!_pos y.val t] at this
    rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, u16_from_le]
    simp only [Array.make, Array.from_val, bytes_cons, bytes_nil]
    rw [ea, eb', eb, g _ (by omega), g _ (by omega), e4, e3, e1]
    simp [Mldsa.read, List.ofFn_succ, Nat.add_assoc]
  · intro it it' z e; simp [centred.two_bytes_loop.body, e]

theorem Serves.t0 {T S} (h : Serves T S) (v : Vec Ints) (h1 : S.P.k ≤ v.val.length) (h2 : ∀ x ∈ v.val, Small 40 (ip x)) :
    Serves { T with t0 := v } { S with t0 := v.val.map ip } :=
  ⟨⟨h.1.format, h.1.cell, h.1.lens, h.1.cols, h.1.second, h.1.pos, h.1.neg, ⟨rfl, h1, h2⟩, h.1.reach⟩, h.2⟩
theorem u32_eq {N : Usize} (a b : Std.Array U32 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have r' : r = decide (a = b) := by rw [← Bool.coe_iff_coe, h, this, decide_eq_true_eq]
  rw [← r', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]

/-- The tests of step 5 and 6 on one row. -/
theorem row_test (f : params.Format) (v : Vec Ints) (a : Usize) (V : ℕ → ℤ) (la : a.val < v.val.length)
    (hV : ∀ j < 256, ((v.val[a.val]!).val[j]!).val = V j ∧ 0 ≤ V j ∧ V j < q) (e ct : Ints) (E : List ℤ)
    (he : ∀ t < 256, (e.val[t]!).val = E[t]! ∧ |E[t]!| < 2 ^ 30) (hc : Small 49 (ip ct)) (w1 : Vec Poly) (lw : a.val < w1.val.length)
    (L : Std.Array U32 256#usize → Result (Std.Array U32 256#usize)) (hL : ∀ s, L s = centred.trial_loop3_loop0 ⟨0#usize, 256#usize⟩ v a e ct s)
    (ones : Usize) (ho : ones.val < 2 ^ 20) {β} (k : Bool → Usize → Result β) (P)
    (hk : let seen (j : ℕ) : Fq := (V j - E[j]! + (ip ct)[j]! : ℤ)
      let hint (j : ℕ) : Bool := highBits (par (setOf f)) (seen j) ≠ (ri w1.val[a.val]!)[j]!
      ∀ b n, (b = true ↔ ∀ j < 256, useHint (par (setOf f)) (hint j) (seen j) = (ri w1.val[a.val]!)[j]!) →
        n.val = ones.val + (List.range 256).countP hint → k b n ⦃ P ⦄) :
    (do let seen1 ← L (Array.repeat 256#usize 0#u32)
        let a1 ← mldsa.round.high_bits (setOf f) seen1
        let a2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Poly) w1 a
        let hint ← mldsa.round.differences a1 a2
        let a3 ← mldsa.round.use_hints (setOf f) hint seen1
        let a4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Poly) w1 a
        let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a3 a4
        let i3 ← mldsa.round.weight hint
        let ones1 ← ones + UScalar.cast .Usize i3
        k b ones1) ⦃ P ⦄ := by
  have hQ := Q_val
  rw [hL]
  unfold centred.trial_loop3_loop0
  refine spec_bind (fill_loop _ (fun j (x : U32) => u32 x = (V j - E[j]! + (ip ct)[j]!) % q) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' z _ hj en _ _
    have hj : j.val < 256 := hj
    simp only [centred.trial_loop3_loop0.body, en, bind_tc_ok, lift]
    step with vec_read v a la as ⟨row, er⟩
    step with Mldsa.read_spec row j hj as ⟨x, ex⟩
    step with Mldsa.read_spec e j hj as ⟨y, ey⟩
    obtain ⟨v1, v2, v3⟩ := hV _ hj
    obtain ⟨n1, n2⟩ := he _ hj
    have c2 := hc.get _ hj
    rw [← er, ← ex] at v1
    rw [← ey] at n1
    rw [q_eq] at v3
    rw [abs_lt] at n2 c2
    have : -2 ^ 40 < x.val - y.val ∧ x.val - y.val < 2 ^ 40 := by omega
    clear he hV hk
    step as ⟨i3, e3⟩
    step with Mldsa.read_spec ct j hj as ⟨c, ec⟩
    rw [← ec] at c2
    step as ⟨i5, e5⟩
    step with rem_euclid_spec i5 params.Q (by rw [hQ]; decide) as ⟨p, ep⟩
    rw [show params.Q.val = (q : ℤ) from hQ] at ep
    step as ⟨z', ez⟩
    exact ⟨_, by rw [low32 p (ep ▸ mod_range _), ep, e5, e3, v1, n1, ip_get! _ _ hj, ec], by rw [ez]⟩
  · intro it it' z en; simp [centred.trial_loop3_loop0.body, en]
  rintro s ⟨hs, -⟩
  have red : Red s := fun j hj => by have := hs j (Nat.zero_le _) hj; have := mod_range (V j - E[j]! + (ip ct)[j]!); simp only [u32] at *; omega
  have sv (j) (hj : j < 256) : (rq s)[j] = ((V j - E[j]! + (ip ct)[j]! : ℤ) : Fq) := by
    rw [rq, Vector.getElem_ofFn, ← Int.cast_natCast, show (((s.val[j]!).val : ℕ) : ℤ) = _ from hs j (Nat.zero_le _) hj, ZMod.intCast_mod]
  step with Mldsa.high_bits_spec (setOf f) s red as ⟨a1, _, e1⟩
  step with vec_read w1 a lw as ⟨a2, e2⟩
  step with Mldsa.differences_spec a1 a2 as ⟨h, eh⟩
  step with Mldsa.use_hints_spec (setOf f) h s red as ⟨a3, _, e3⟩
  step with vec_read w1 a lw as ⟨a4, e4⟩
  rw [u32_eq, bind_tc_ok]
  step with Mldsa.weight_spec h as ⟨n, en⟩
  have hv (j) (hj : j < 256) : (r2 h)[j] = decide (highBits (par (setOf f)) ((V j - E[j]! + (ip ct)[j]! : ℤ) : Fq) ≠ (ri w1.val[a.val]!)[j]!) := by
    rw [eh, Vector.getElem_zipWith, e1, Vector.getElem_map, sv j hj, e2, getElem!_pos (ri _) j hj]
  have cnt : n.val = (List.range 256).countP fun j =>
      decide (highBits (par (setOf f)) ((V j - E[j]! + (ip ct)[j]! : ℤ) : Fq) ≠ (ri w1.val[a.val]!)[j]!) := by
    have : (r2 h).toList = (List.range 256).map fun j =>
        decide (highBits (par (setOf f)) ((V j - E[j]! + (ip ct)[j]! : ℤ) : Fq) ≠ (ri w1.val[a.val]!)[j]!) :=
      List.ext_getElem (by simp) fun j h1 h2 => by
        rw [Vector.getElem_toList, List.getElem_map, List.getElem_range]; exact hv j (by simpa using h1)
    rw [en, ← Vector.count_toList, this, List.count_eq_countP, List.countP_map]
    exact List.countP_congr fun _ _ => by simp
  have nb : n.val ≤ 256 := cnt ▸ List.countP_le_length.trans (by simp)
  have cv : (UScalar.cast .Usize n).val = n.val := U32.cast_Usize_val_eq n
  refine spec_bind (Usize.add_spec (x := ones) (y := UScalar.cast .Usize n) (by rw [cv]; have := usize_big; omega)) fun o eo => ?_
  refine hk _ o ?_ (by rw [eo, cv, cnt])
  rw [decide_eq_true_eq, e4]
  refine ⟨fun z j hj => ?_, fun z => Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) fun j h1 h2 => UScalar.eq_of_val_eq ?_)⟩
  · dsimp only
    rw [← hv j hj, ← sv j hj, ← z, getElem!_pos (ri a3) j hj, e3, Vector.getElem_zipWith]
  · have hj : j < 256 := by simpa using h1
    have := z j hj
    dsimp only at this
    rw [← hv j hj, ← sv j hj, ← Vector.getElem_zipWith (f := useHint (par (setOf f))) hj, ← e3, getElem!_pos (ri _) j hj] at this
    simp only [ri, Vector.getElem_ofFn, Nat.cast_inj] at this
    rwa [getElem!_pos _ j h1, getElem!_pos _ j h2] at this

end Refine.Glaze.Centred
