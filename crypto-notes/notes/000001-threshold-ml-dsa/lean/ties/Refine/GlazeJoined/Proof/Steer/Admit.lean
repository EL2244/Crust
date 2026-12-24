import Refine.GlazeJoined.Proof.Steer.Ball
/-! # The test on a challenge -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

/-- c, continued by its negative. -/
def ext (c : ℕ → ℤ) (j : ℕ) : ℤ := if j < 256 then c j else -c (j - 256)
def corr (c : ℕ → ℤ) (i : ℕ) : ℤ := ∑ p ∈ range 256, c p * ext c (p + i)
theorem corr_eq (c : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) : ∑ e ∈ range 256, c e * (if k ≤ e then c (e - k) else -c (256 - k + e)) = corr c k := by
  have a := sum_range_add (fun e => c e * (if k ≤ e then c (e - k) else -c (256 - k + e))) k (256 - k)
  have b := sum_range_add (fun p => c p * ext c (p + k)) (256 - k) k
  rw [show k + (256 - k) = 256 by omega] at a
  rw [show 256 - k + k = 256 by omega] at b
  rw [a, corr, b, add_comm]
  congr 1 <;> refine sum_congr rfl fun e he => ?_ <;> have he := mem_range.1 he
  · rw [if_pos (by omega), ext, if_pos (by omega), Nat.add_sub_cancel_left, mul_comm, Nat.add_comm]
  · rw [if_neg (by omega), ext, if_neg (by omega), show 256 - k + e + k - 256 = e by omega]; ring
theorem corr_neg (c : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) : corr c (256 - k) = -corr c k := by
  rw [← corr_eq c k hk, corr, ← sum_neg_distrib]
  refine sum_congr rfl fun e he => ?_
  unfold ext
  by_cases d : k ≤ e
  · rw [if_neg (by omega), if_pos d, show e + (256 - k) - 256 = e - k by omega]; ring
  · rw [if_pos (by omega), if_neg d, Nat.add_comm]; ring
theorem corr_squares (c : ℕ → ℤ) : ∑ k ∈ range 256, corr c k ^ 2 = 2 * ∑ k ∈ range 128, corr c k ^ 2 - corr c 0 ^ 2 := by
  have z : corr c 128 = 0 := by have := corr_neg c 128 (by decide); simp only [Nat.reduceSub] at this; omega
  have a := sum_range_add (fun k => corr c k ^ 2) 128 128
  have b := sum_range_reflect (fun k => corr c (128 + k) ^ 2) 128
  have d : ∑ k ∈ range 128, corr c (128 + (128 - 1 - k)) ^ 2 = ∑ k ∈ range 128, corr c (k + 1) ^ 2 := sum_congr rfl fun k hk => by
    rw [show 128 + (128 - 1 - k) = 256 - (k + 1) by have := mem_range.1 hk; omega, corr_neg _ _ (by have := mem_range.1 hk; omega), neg_sq]
  have e := sum_range_succ' (fun k => corr c k ^ 2) 128
  rw [sum_range_succ, z] at e
  simp only [Nat.reduceAdd] at a
  rw [a, ← b, d]; omega
theorem product_corr (a : R) (k : Fin 256) : (intProduct (Glaze.Steering.adjoint a) a)[k] = corr (fun p => a[p]!) k := by
  rw [← corr_eq _ _ k.2.le, intProduct, Fin.getElem_fin, Vector.getElem_ofFn, ← Fin.sum_univ_eq_sum_range
    (fun e => a[e]! * (if k.val ≤ e then a[e - k.val]! else -a[256 - k.val + e]!))]
  refine sum_congr rfl fun e _ => ?_
  have := k.2; have := e.2
  rw [mul_comm, getElem!_pos a e.val e.2, Fin.getElem_fin]
  congr 1
  simp only [Glaze.Steering.adjoint, Fin.getElem_fin, Vector.getElem_ofFn, Fin.le_def, Fin.sub_def]
  by_cases d : e.val ≤ k.val
  · rw [if_pos d]
    by_cases z : e.val = k.val
    · rw [if_pos (by omega), if_pos z.ge, z, Nat.sub_self, getElem!_pos a 0 (by decide)]
    · rw [if_neg (by omega), if_neg (by omega), show 256 - (256 - e.val + k.val) % 256 = 256 - k.val + e.val by omega]
  · rw [if_neg d, if_neg (by omega), if_pos (by omega), neg_neg, show 256 - (256 - e.val + k.val) % 256 = e.val - k.val by omega]
theorem lay_power (c : ℕ → ℤ) (p i : ℕ) (hp : p < 256) (hi : i < 256) (h : |c p| ≤ 1) (h0 : c p ≠ 0) : -lay c (power c p + i) = c p * ext c (p + i) := by
  have := abs_le.1 h
  unfold power lay ext
  obtain g | g : c p = -1 ∨ c p = 1 := by omega
  · rw [g, if_pos (show (-1 : ℤ) < 0 by decide), if_neg (by omega : ¬ p + 256 + i < 256)]
    by_cases d : p + i < 256
    · rw [if_pos d, if_pos (by omega), show p + 256 + i - 256 = p + i by omega]; ring
    · rw [if_neg d, if_neg (by omega), show p + 256 + i - 512 = p + i - 256 by omega]; ring
  · rw [g, if_neg (show ¬ (1 : ℤ) < 0 by decide)]
    by_cases d : p + i < 256
    · simp only [if_pos d]; ring
    · simp only [if_neg d]; rw [if_pos (by omega)]; ring
theorem lay_le {f : ℕ → ℤ} {B : ℤ} (h : ∀ i < 256, |f i| ≤ B) (j : ℕ) (hj : j < 768) : |lay f j| ≤ B := by
  rw [lay_mod _ _ hj]; split
  · exact h _ (Nat.mod_lt _ (by decide))
  · rw [abs_neg]; exact h _ (Nat.mod_lt _ (by decide))
theorem BallIs.place {b c} (h : BallIs b c) {n : ℕ} (hn : n < b.count.val) : (support c 256)[n]! < 256 ∧ c (support c 256)[n]! ≠ 0 :=
  support_lt (by rw [getElem!_pos _ n (h.count.1 ▸ hn)]; exact List.getElem_mem _)
/-- 128 entries of a row from place o on. -/
theorem part_spec {ty : Type} [Inhabited ty] (a : Std.Array ty 768#usize) (o : Usize) (ho : o.val + 128 ≤ 768) {β} (k : Slice ty → Result β) (P : β → Prop)
    (hk : ∀ s : Slice ty, s.val.length = 128 → (∀ i < 128, s.val[i]! = a.val[o.val + i]!) → k s ⦃ P ⦄) :
    (do let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice ty)) a { start := o }
        let part ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice ty) s { «end» := 128#usize }
        k part) ⦃ P ⦄ := by
  have la : a.val.length = 768 := a.property
  step as ⟨s, es, ls⟩
  have ls : s.val.length = 768 - o.val := by simpa using ls
  step as ⟨t, et, lt⟩
  have lt : t.val.length = 128 := by simpa using lt
  refine hk t lt fun i hi => ?_
  rw [getElem!_pos t.val i (by omega), getElem!_pos a.val _ (by omega)]
  simp only [et, es, List.slice, Array.val_to_slice, List.getElem_take, List.getElem_drop, List.drop_zero]

theorem admissible_spec (f : glaze.params.Format) (S : Key) (hS : S.P = par (setOf f) ∧ S.spread = spreadOf f) (b : steer.Ball) (a : R)
    (h : BallIs b fun p => a[p]!) : steer.admissible f b ⦃ r => r = true ↔ Admits S a ⦄ := by
  set c : ℕ → ℤ := fun p => a[p]! with hc
  let term (n i : ℕ) := -lay c (power c (support c 256)[n]! + i)
  unfold steer.admissible steer.admissible_loop0
  refine spec_bind (index_loop _ (fun m (u : Std.Array I8 128#usize) => ∀ i < 128, (u.val[i]!).val = ∑ n ∈ range m, term n i ∧ |(u.val[i]!).val| ≤ m)
    (fun u => ∀ i < 128, (u.val[i]!).val = corr c i ∧ |corr c i| ≤ 60) _ _ _ (by simp)
    (fun i hi => by rw [Mldsa.Sample.repeat_get (n := 128#usize) _ hi]; exact ⟨rfl, le_rfl⟩) ?_ ?_) fun u hu => ?_
  · intro n it it' u hn e g
    have c60 := h.count.2
    obtain ⟨p1, p2⟩ := h.place hn
    have pw := h.powers _ hn
    have pl : power c (support c 256)[n.val]! < 512 := by unfold power; split <;> omega
    simp only [steer.admissible_loop0.body, e, bind_tc_ok, lift]
    step with read_spec b.powers n (by omega : n.val < 64) as ⟨i, ei⟩
    have ci : (UScalar.cast .Usize i).val = i.val := by scalar_tac
    step as ⟨o, eo⟩
    rw [ci, ei, pw, Nat.mod_eq_of_lt pl] at eo
    refine part_spec b.c o (by omega) _ _ fun s ls hs => ?_
    unfold steer.admissible_loop0_loop0
    refine spec_bind (fill_loop _ (fun i (v : I8) => v.val = ∑ n ∈ range (n.val + 1), term n i ∧ |v.val| ≤ (n.val + 1 : ℕ)) _ _ _ (by simp) (by simp) ?_ ?_)
      fun l' g => (spec_ok _).2 ⟨_, rfl, fun i hi => g.1 i (Nat.zero_le _) hi⟩
    · intro j it it' x _ hj e _ same
      have hj : j.val < 128 := hj
      simp only [steer.admissible_loop0_loop0.body, e, bind_tc_ok, lift]
      step with read_spec x j hj as ⟨y, ey⟩
      step with slice_read s j (by omega) as ⟨z, ez⟩
      step as ⟨x', ex⟩
      refine ⟨core.num.I8.wrapping_add y z, and_assoc.1 ⟨?_, by rw [ex]⟩⟩
      obtain ⟨g1, g2⟩ := g j.val hj
      rw [← same j.val (.inr le_rfl), ← ey] at g1 g2
      have gz : z.val = term n.val j.val := by rw [ez, hs _ hj, h.laid _ (by omega), eo]
      have bz : |z.val| ≤ 1 := by rw [gz, abs_neg]; exact lay_le (fun i _ => h.small i) _ (by omega)
      rw [abs_le] at g2 bz ⊢
      have : (core.num.I8.wrapping_add y z).val = y.val + z.val := by
        rw [core.num.I8.wrapping_add_val_eq]
        exact Int.bmod_eq_of_le (by simp [IScalar.size, IScalarTy.numBits]; omega) (by simp [IScalar.size, IScalarTy.numBits]; omega)
      rw [this, sum_range_succ, ← g1, ← gz]
      omega
    · intro it it' x e; simp [steer.admissible_loop0_loop0.body, e]
  · intro it it' u e g
    simp only [steer.admissible_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
    obtain ⟨g1, g2⟩ := g i hi
    have : (u.val[i]!).val = corr c i := by
      rw [g1, h.count.1, support_sum c fun p => -lay c (power c p + i)]
      refine sum_congr rfl fun p hp => ?_
      split
      · exact lay_power c p i (mem_range.1 hp) (by omega) (h.small p) ‹_›
      · rw [not_not.1 ‹¬ c p ≠ 0›, zero_mul]
    exact ⟨this, this ▸ g2.trans (by exact_mod_cast h.count.2)⟩
  have sq (i) (hi : i < 128) : 0 ≤ corr c i * corr c i ∧ corr c i * corr c i ≤ 3600 :=
    ⟨mul_self_nonneg _, by have := abs_le.1 (hu i hi).2; nlinarith⟩
  unfold steer.admissible_loop1
  refine spec_bind (index_loop _ (fun m (s : I32) => s.val = ∑ i ∈ range m, corr c i ^ 2 ∧ 0 ≤ s.val ∧ s.val ≤ 3600 * m)
    (fun s => s.val = ∑ i ∈ range 128, corr c i ^ 2 ∧ 0 ≤ s.val ∧ s.val ≤ 3600 * 128) _ _ _ (by simp) ⟨rfl, le_rfl, le_rfl⟩ ?_ ?_) fun s ⟨s1, s2, s3⟩ => ?_
  · rintro i it it' s hi e ⟨g1, g2, g3⟩
    have hi : i.val < 128 := hi
    simp only [steer.admissible_loop1.body, e, bind_tc_ok, lift]
    step with read_spec u i hi as ⟨x, ex⟩
    step with read_spec u i hi as ⟨y, ey⟩
    rw [← ex] at ey
    subst ey
    have cx : (IScalar.cast .I32 y).val = corr c i.val := by rw [← (hu _ hi).1, ← ex]; scalar_tac
    have := sq _ hi
    have m : (core.num.I32.wrapping_mul (IScalar.cast .I32 y) (IScalar.cast .I32 y)).val = corr c i.val * corr c i.val := by
      rw [core.num.I32.wrapping_mul_val_eq, cx]
      exact Int.bmod_eq_of_le (by simp [IScalar.size, IScalarTy.numBits]; omega) (by simp [IScalar.size, IScalarTy.numBits]; omega)
    refine ⟨_, rfl, ?_⟩
    rw [core.num.I32.wrapping_add_val_eq, m, Int.bmod_eq_of_le (by simp [IScalar.size, IScalarTy.numBits]; omega)
      (by simp [IScalar.size, IScalarTy.numBits]; omega), sum_range_succ, ← g1, _root_.sq]
    omega
  · intro it it' s e g
    simp only [steer.admissible_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  step with Glaze.Steer.tau_spec f as ⟨tau, et, tl⟩
  simp only [lift, bind_tc_ok]
  have c2 : (UScalar.hcast .I64 tau).val = tau.val := by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
  generalize UScalar.hcast .I64 tau = t at c2
  obtain ⟨sp, e1, e2⟩ : ∃ sp, glaze.params.Format.spread_hundredths f = ok sp ∧ sp.val = spreadOf f := by cases f <;> exact ⟨_, rfl, rfl⟩
  have sb : 0 ≤ sp.val * sp.val ∧ sp.val * sp.val ≤ 2 ^ 30 := by rw [e2]; cases f <;> decide
  have cs : (IScalar.cast .I64 s).val = s.val := by scalar_tac
  rw [e1, bind_tc_ok]
  step as ⟨i2, e3⟩
  step with read_spec u 0#usize (by decide) as ⟨x, ex⟩
  step with read_spec u 0#usize (by decide) as ⟨y, ey⟩
  rw [← ex] at ey
  subst ey
  have cx : (IScalar.cast .I64 y).val = corr c 0 := by rw [← (hu 0 (by decide)).1, ← show y = _ from ex]; scalar_tac
  generalize IScalar.cast .I64 y = z at cx
  have q0 := sq 0 (by decide)
  rw [← cx] at q0
  have tt : 0 ≤ t.val * t.val ∧ t.val * t.val ≤ 3600 := ⟨mul_self_nonneg _, by rw [c2]; exact_mod_cast Nat.mul_le_mul tl tl⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  step as ⟨i12, e12⟩
  rw [decide_eq_true_iff, Admits, Glaze.Steer.sum_toList, sum_congr rfl fun k _ => by rw [product_corr],
    Fin.sum_univ_eq_sum_range (fun k => corr c k ^ 2), corr_squares, hS.1, hS.2, ← e2, ← et, ← c2, ← s1, ← cx, _root_.sq, _root_.sq, _root_.sq]
  show i11.val ≤ i12.val ↔ _
  rw [e11, e12, e10, e9, e8, e7, e3, cs]; rfl

end Refine.GlazeJoined.Steers
