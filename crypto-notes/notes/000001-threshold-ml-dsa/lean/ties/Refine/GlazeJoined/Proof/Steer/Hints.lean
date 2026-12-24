import Refine.GlazeJoined.Proof.Steer.Admit
/-! # The score of a choice -/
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

open Glaze.Steer.Tab (sum_range_le)
def cost (r y : ℤ) : ℤ := if 0 ≤ 4092 - |y| then max (r - abs (4092 - |y|)) 0 ^ 2 else 2 * r ^ 2 - max (r - abs (4092 - |y|)) 0 ^ 2
theorem close_le {r : ℤ} (h0 : 0 ≤ r) (h : r < 2 ^ 11) (g : ℤ) : 0 ≤ max (r - |g|) 0 * max (r - |g|) 0 ∧ max (r - |g|) 0 * max (r - |g|) 0 ≤ r * r ∧
    r * r ≤ 2 ^ 22 := by
  have := abs_nonneg g
  have a : 0 ≤ max (r - |g|) 0 := le_max_right _ _
  exact ⟨by positivity, mul_le_mul (by omega) (by omega) a h0, by nlinarith⟩
theorem cost_range {r : ℤ} (h0 : 0 ≤ r) (h : r < 2 ^ 11) (y : ℤ) : 0 ≤ cost r y ∧ cost r y ≤ 2 ^ 23 := by
  have := close_le h0 h (4092 - |y|)
  unfold cost
  simp only [_root_.sq]
  split <;> omega
theorem product_turn (t a : R) (j : ℕ) (hj : j < 256) : (intProduct t a)[j]! = ∑ p ∈ range 256, a[p]! * turn (fun i => t[i]!) p j := by
  rw [getElem!_pos _ j hj, intProduct, Vector.getElem_ofFn, ← Fin.sum_univ_eq_sum_range (fun p => a[p]! * turn (fun i => t[i]!) p j)]
  refine sum_congr rfl fun e _ => ?_
  have := e.2
  rw [mul_comm, getElem!_pos a e.val e.2, Fin.getElem_fin, turn]
  congr 1
  simp only [Fin.getElem_fin, Fin.le_def, Fin.sub_def]
  split
  · rw [getElem!_pos t _ (by omega)]; congr 1; omega
  · rw [getElem!_pos t _ (by omega)]; congr 2; omega
theorem size16 (u : I16) (h : |u.val| < 2 ^ 15) : core.num.I16.unsigned_abs u ⦃ a => (UScalar.hcast .I16 a).val = |u.val| ⦄ := by
  rw [core.num.I16.unsigned_abs, spec_ok, UScalar.hcast_val_eq]
  have : (⟨BitVec.ofNat 16 u.val.natAbs⟩ : U16).val = u.val.natAbs := by
    show (BitVec.ofNat 16 _).toNat = _
    rw [BitVec.toNat_ofNat, Int.abs_eq_natAbs] at *; omega
  rw [this, ← Int.abs_eq_natAbs]
  exact Int.bmod_eq_of_le (by have := abs_nonneg u.val; simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
theorem sub16 (x y : I16) (h : |x.val - y.val| < 2 ^ 15) : (core.num.I16.wrapping_sub x y).val = x.val - y.val := by
  rw [abs_lt] at h
  rw [core.num.I16.wrapping_sub_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalar.size, IScalarTy.numBits]; omega) (by simp [IScalar.size, IScalarTy.numBits]; omega)
theorem fit32 (v : ℤ) (h : -2 ^ 31 ≤ v ∧ v < 2 ^ 31) : v.bmod (2 ^ 32) = v :=
  Int.bmod_eq_of_le (by omega) (by omega)
theorem max16 (x y : I16) : core.cmp.Ord.max.trait_default core.cmp.OrdI16 x y ⦃ r => r.val = max x.val y.val ⦄ := by
  step as ⟨r, e⟩
  rw [e, core.cmp.impls.OrdI16.max]
  split <;> scalar_tac
theorem wide16 (z : I16) : (IScalar.cast .I32 z).val = z.val := by scalar_tac
theorem edge_spec : steer.EDGE ⦃ r => r.val = 4092 ⦄ := by
  have hQ := Q_val
  unfold steer.EDGE steer.DROP
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [IScalar.cast_val_eq, e2, e1, ei, hQ]; decide

theorem costs_spec (r : I16) (h0 : 0 ≤ r.val) (h : r.val < 2 ^ 11) (x : Std.Array I16 128#usize) (hx : ∀ i < 128, |(x.val[i]!).val| ≤ 2 ^ 14) :
    steer.hints_loop1 ⟨0#usize, 128#usize⟩ r x 0#i32 0#i16 ⦃ s p => s.val + 2 * (r.val * r.val) * p.val = ∑ i ∈ range 128, cost r.val (x.val[i]!).val ∧
      |s.val| ≤ 2 ^ 29 ∧ 0 ≤ p.val ∧ p.val ≤ 128 ⦄ := by
  unfold steer.hints_loop1
  refine index_loop _ (fun m (s : I32 × I16) => s.1.val + 2 * (r.val * r.val) * s.2.val = ∑ i ∈ range m, cost r.val (x.val[i]!).val ∧
    |s.1.val| ≤ m * 2 ^ 22 ∧ 0 ≤ s.2.val ∧ s.2.val ≤ m) _ _ _ _ (by simp) ⟨by simp, by simp, le_rfl, le_rfl⟩ ?_ ?_
  · rintro i it it' ⟨s, p⟩ hi e ⟨g1, g2, g3, g4⟩
    have hi : i.val < 128 := hi
    dsimp only at g1 g2 g3 g4
    simp only [steer.hints_loop1.body, e, bind_tc_ok, lift]
    step with read_spec x i hi as ⟨y, ey⟩
    have by' := hx _ hi
    rw [← ey] at by'
    have ay := abs_nonneg y.val
    step with size16 y (by omega) as ⟨i2, e2⟩
    step with edge_spec as ⟨i4, e4⟩
    have eg := sub16 i4 (UScalar.hcast .I16 i2) (by rw [e2, e4, abs_lt]; omega)
    rw [e2, e4] at eg
    generalize core.num.I16.wrapping_sub i4 (UScalar.hcast .I16 i2) = g at eg
    have bg : |g.val| ≤ 2 ^ 14 := by rw [abs_le]; omega
    have ag := abs_nonneg g.val
    step with size16 g (by omega) as ⟨i5, e5⟩
    have e7 := sub16 r (UScalar.hcast .I16 i5) (by rw [e5, abs_lt]; omega)
    rw [e5] at e7
    generalize core.num.I16.wrapping_sub r (UScalar.hcast .I16 i5) = i7 at e7
    step with max16 i7 0#i16 as ⟨c, ec⟩
    have ec' : c.val = max (r.val - |g.val|) 0 := by rw [ec, e7]
    step as ⟨o, eo⟩
    have eo' : o.val = if g.val < 0 then -1 else 0 := by rw [eo]; exact Scalar.shr_sign g (k := 15) rfl
    have e10 : (core.num.I16.wrapping_sub (c ^^^ o) o).val = if g.val < 0 then -c.val else c.val := by
      rw [sub16 _ _ (by rw [Scalar.sign_xor eo', eo', abs_lt]; split <;> omega), Scalar.sign_xor eo', eo']; split <;> omega
    obtain ⟨q1, q2, q3⟩ := close_le h0 h g.val
    rw [← ec'] at q1 q2
    have e12 : (core.num.I32.wrapping_mul (IScalar.cast .I32 c) (IScalar.cast .I32 (core.num.I16.wrapping_sub (c ^^^ o) o))).val =
        if g.val < 0 then -(c.val * c.val) else c.val * c.val := by
      rw [core.num.I32.wrapping_mul_val_eq, wide16, wide16, e10, mul_ite, mul_neg]
      exact fit32 _ (by split <;> omega)
    rw [abs_le] at g2
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rw [core.num.I32.wrapping_add_val_eq, e12, fit32 _ (by split <;> omega), sub16 p o (by rw [eo', abs_lt]; split <;> omega), eo', sum_range_succ, ← g1, ← ey,
      cost, ← eg, ← ec', abs_le]
    split
    · rw [if_neg (by omega)]; exact ⟨by ring, by omega, by omega, by omega⟩
    · rw [if_pos (by omega)]; exact ⟨by ring, by omega, by omega, by omega⟩
  · rintro it it' ⟨s, p⟩ e g
    simp only [steer.hints_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.1, g.2.1.trans (by decide), g.2.2⟩

theorem hints_spec (low : Slice I16) (L : ℕ → ℤ) (hl : low.val.length = 256 ∧ ∀ i < 256, (low.val[i]!).val = L i ∧ |L i| ≤ 8184)
    (t0 : Std.Array I16 768#usize) (t : R) (ht : (∀ j < 768, (t0.val[j]!).val = lay (fun i => t[i]!) j) ∧ ∀ i < 256, |t[i]!| ≤ 64) (b : steer.Ball) (a : R)
    (h : BallIs b fun p => a[p]!) (o : Usize) (ho : o.val ≤ 128) (r : I16) (h0 : 0 ≤ r.val) (hr : r.val < 2 ^ 11) :
    steer.hints low t0 b o r ⦃ s => (s.val : ℤ) = ∑ i ∈ range 128, cost r.val (L (o.val + i) + (intProduct t a)[o.val + i]!) ⦄ := by
  set c : ℕ → ℤ := fun p => a[p]! with hc
  let term (n i : ℕ) := c (support c 256)[n]! * turn (fun i => t[i]!) (support c 256)[n]! (o.val + i)
  unfold steer.hints
  step as ⟨s, back, es, eb⟩
  step as ⟨i, ei⟩
  step as ⟨s1, e1, l1⟩
  have l1 : s1.val.length = 128 := by simp at l1; omega
  have ls : s.val.length = 128 := by rw [es]; exact (Array.repeat 128#usize 0#i16).property
  step as ⟨s2, e2⟩
  have x0 (j) (hj : j < 128) : ((back s2).val[j]!).val = L (o.val + j) := by
    rw [eb, e2, Array.from_slice_val _ _ l1, ← (hl.2 _ (by omega)).1, getElem!_pos s1.val j (by omega), getElem!_pos low.val _ (by omega)]
    simp only [e1, List.slice, List.getElem_take, List.getElem_drop]
  generalize back s2 = x at x0
  unfold steer.hints_loop0
  refine spec_bind (index_loop _ (fun m (u : Std.Array I16 128#usize) => ∀ i < 128, (u.val[i]!).val = L (o.val + i) + ∑ n ∈ range m, term n i ∧
      |(u.val[i]!).val| ≤ 8184 + 64 * m) (fun u => ∀ i < 128, (u.val[i]!).val = L (o.val + i) + (intProduct t a)[o.val + i]! ∧ |(u.val[i]!).val| ≤ 2 ^ 14)
    _ _ _ (by simp) (fun i hi => by rw [x0 i hi]; exact ⟨by simp, by simpa using (hl.2 _ (by omega)).2⟩) ?_ ?_) fun u hu => ?_
  · intro n it it' u hn e g
    have c60 := h.count.2
    obtain ⟨p1, p2⟩ := h.place hn
    have pw := h.powers _ hn
    have sm := abs_le.1 (h.small (support c 256)[n.val]!)
    have pl : power c (support c 256)[n.val]! < 512 ∧ power c (support c 256)[n.val]! % 256 = (support c 256)[n.val]! ∧
        sign (power c (support c 256)[n.val]!) = c (support c 256)[n.val]! := by 
      unfold power sign
      split
      · exact ⟨by omega, by omega, (if_neg (by omega)).trans (by omega)⟩
      · exact ⟨by omega, by omega, by first | omega | exact (if_pos (by omega)).trans (by omega)⟩
    simp only [steer.hints_loop0.body, e, bind_tc_ok, lift]
    step with read_spec b.powers n (by omega : n.val < 64) as ⟨i, ei⟩
    have ci : (UScalar.cast .Usize i).val = power c (support c 256)[n.val]! := by rw [← pw, ← ei]; scalar_tac
    step with start_spec _ (ci ▸ pl.1) as ⟨i2, e2⟩
    have := usize_big
    step as ⟨i3, e3⟩
    rw [ci] at e2
    refine part_spec t0 i3 (by omega) _ _ fun s ls hs => ?_
    unfold steer.hints_loop0_loop0
    refine spec_bind (fill_loop _ (fun i (v : I16) => v.val = L (o.val + i) + ∑ n ∈ range (n.val + 1), term n i ∧ |v.val| ≤ 8184 + 64 * (n.val + 1 : ℕ))
      _ _ _ (by simp) (by simp) ?_ ?_) fun l' g => (spec_ok _).2 ⟨_, rfl, fun i hi => g.1 i (Nat.zero_le _) hi⟩
    · intro j it it' x _ hj e _ same
      have hj : j.val < 128 := hj
      simp only [steer.hints_loop0_loop0.body, e, bind_tc_ok, lift]
      step with read_spec x j hj as ⟨y, ey⟩
      step with slice_read s j (by omega) as ⟨z, ez⟩
      step as ⟨x', ex⟩
      refine ⟨core.num.I16.wrapping_add y z, and_assoc.1 ⟨?_, by rw [ex]⟩⟩
      obtain ⟨g1, g2⟩ := g j.val hj
      rw [← same j.val (.inr le_rfl), ← ey] at g1 g2
      have gl : z.val = lay (fun i => t[i]!) (i3.val + j.val) := by rw [ez, hs _ hj, ht.1 _ (by omega)]
      have bz : |z.val| ≤ 64 := gl ▸ lay_le ht.2 _ (by omega)
      have gz : z.val = term n.val j.val := by rw [gl, e3, e2, Nat.add_assoc, lay_start _ _ _ pl.1 (by omega), pl.2.1, pl.2.2]
      rw [abs_le] at g2 bz ⊢
      have : (core.num.I16.wrapping_add y z).val = y.val + z.val := by
        rw [core.num.I16.wrapping_add_val_eq]
        exact Int.bmod_eq_of_le (by simp [IScalar.size, IScalarTy.numBits]; omega) (by simp [IScalar.size, IScalarTy.numBits]; omega)
      rw [this, sum_range_succ, ← add_assoc, ← g1, ← gz]
      omega
    · intro it it' x e; simp [steer.hints_loop0_loop0.body, e]
  · intro it it' u e g
    simp only [steer.hints_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
    obtain ⟨g1, g2⟩ := g i hi
    have := h.count.2
    refine ⟨?_, by omega⟩
    rw [g1, h.count.1, support_sum c fun p => c p * turn (fun i => t[i]!) p (o.val + i), product_turn _ _ _ (by omega)]
    refine congrArg _ (sum_congr rfl fun p _ => ?_)
    split
    · rfl
    · rw [show a[p]! = 0 from not_not.1 ‹¬ c p ≠ 0›, zero_mul]
  step with costs_spec r h0 hr u (fun i hi => (hu i hi).2) as ⟨sum, past, g1, g2, g3, g4⟩
  simp only [lift, bind_tc_ok]
  have c1 := wide16 r
  have c5 := wide16 past
  generalize IScalar.cast .I32 r = r' at c1
  generalize IScalar.cast .I32 past = p' at c5
  obtain ⟨-, -, q3⟩ := close_le h0 hr 0
  have q0 := mul_self_nonneg r.val
  step as ⟨i2, e2⟩
  have m4 : i2.val * r'.val = 2 * (r.val * r.val) := by rw [e2, c1]; ring
  step as ⟨i4, e4⟩
  have m6 : 0 ≤ i4.val * p'.val ∧ i4.val * p'.val ≤ 2 ^ 23 * 128 :=
    ⟨mul_nonneg (by omega) (by omega), mul_le_mul (by omega) (by omega) (by omega) (by omega)⟩
  step as ⟨i6, e6⟩
  have tot := sum_range_le 128 fun i => cost_range h0 hr (u.val[i]!).val
  rw [← g1, ← m4, ← e4, ← c5, ← e6] at tot
  rw [sum_congr rfl fun i hi => by rw [← (hu i (mem_range.1 hi)).1], ← g1, ← m4, ← e4, ← c5, ← e6, IScalar.hcast_val_eq, core.num.I32.wrapping_add_val_eq,
    fit32 _ (by omega)]
  simp only [UScalarTy.numBits]
  omega

end Refine.GlazeJoined.Steers
