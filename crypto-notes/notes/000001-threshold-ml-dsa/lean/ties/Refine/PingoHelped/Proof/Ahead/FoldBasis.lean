import Refine.PingoHelped.Proof.Ahead.FoldHalve
/-! # Helpers ahead: the polynomials of the first level -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead field ControlFlow
open Folding (Triple)
open Refine.Pingo.Cl (V push_is small_is signed_is neg_is grow)

open Polynomial (C X)

theorem wide16 : fold.WIDE.val = 16 := by simp [fold.WIDE]
theorem points30 : fold.POINTS.val = 30 := by simp [fold.POINTS]
theorem cast64 (l : Usize) : (UScalar.cast .U64 l).val = l.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (l.hBounds.trans_le (by rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]))
theorem hcast128 (l : Usize) (h : l.val < 2 ^ 32) : (UScalar.hcast .I128 l).val = l.val := by
  rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)

/-- The product of X - l over the points l below k but i, and that of i - l. -/
def upper (i k : ℕ) : Polynomial F := ∏ l ∈ (Finset.range k).erase i, (X - C (l : F))
def lower (i k : ℕ) : F := ∏ l ∈ (Finset.range k).erase i, ((i : F) - l)
theorem node_eq (i n : ℕ) : node i n = upper i n * C (lower i n)⁻¹ := by
  simp only [node, Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, upper, lower, ← map_prod, Finset.prod_inv_distrib]
  ring
theorem node_degree {i n : ℕ} (h : i < n) : (node i n).natDegree < n := by
  have one (x y : F) : (Lagrange.basisDivisor x y).natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le (x - y)⁻¹ (X - C y)).trans (Polynomial.natDegree_X_sub_C_le y)
  unfold node Lagrange.basis
  refine ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ 1 fun l _ => one _ _)).trans_lt ?_
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 h), Finset.card_range]; simp; omega
theorem basis_degree {i : ℕ} (h : i < 47) : (basis i).natDegree < if i < 16 then 16 else 31 := by
  unfold basis
  split_ifs
  · exact node_degree ‹_›
  · exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (node_degree (by omega)) (node_degree (by omega)))
  · exact node_degree (by omega)
  · exact node_degree (by omega)
theorem erase_succ {M : Type} [CommMonoid M] (f : ℕ → M) (i k : ℕ) :
    ∏ l ∈ (Finset.range (k + 1)).erase i, f l = (∏ l ∈ (Finset.range k).erase i, f l) * if k = i then 1 else f k := by
  rw [Finset.range_add_one]
  split_ifs with c
  · rw [c, Finset.erase_insert (by simp), Finset.erase_eq_of_notMem (by simp), mul_one]
  · rw [Finset.erase_insert_of_ne c, Finset.prod_insert (by simp), mul_comm]

theorem shift_spec (n l : Usize) (hn : 1 ≤ n.val) {v : V} (P : Polynomial F) (lv : v.val.length = n.val) (hv : Upto v.val n.val P.coeff) :
    fold.node_loop0_loop0 ⟨1#usize, n⟩ n v l ⦃ r => r.val.length = n.val ∧
      Upto r.val n.val fun t => if 0 < t then P.coeff (t - 1) - P.coeff t * l.val else P.coeff t ⦄ := by
  unfold fold.node_loop0_loop0
  refine index_loop _ (fun k (x : V) => 1 ≤ k ∧ x.val.length = n.val ∧
    Upto x.val n.val fun t => if n.val - k < t then P.coeff (t - 1) - P.coeff t * l.val else P.coeff t) _ _ _ _ (by simpa)
    ⟨le_rfl, lv, hv.congr le_rfl fun t ht => by rw [if_neg (by simp; omega)]⟩ ?_ ?_
  · intro j it it' x hj e ⟨h1, lx, hx⟩
    simp only [fold.node_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha, _⟩
    step as ⟨a1, ha1, _⟩
    step with hx.read a1 (by omega) as ⟨f, hf⟩
    step as ⟨a2, ha2, _⟩
    step with hx.read a2 (by omega) as ⟨f1, hf1⟩
    rw [if_neg (by omega)] at hf hf1
    simp only [lift, bind_tc_ok]
    step with small_is _ _ (cast64 l) as ⟨f2, hf2⟩
    step with mul_is hf1 hf2 as ⟨f3, hf3⟩
    step with sub_is hf hf3 as ⟨f4, hf4⟩
    step as ⟨a4, ha4, _⟩
    step with hx.write a4 (by omega) as ⟨_, back, hb⟩
    refine ⟨_, rfl, by omega, (hb _ _ hf4).1.trans lx, (hb _ _ hf4).2.congr le_rfl fun t _ => ?_⟩
    by_cases c : t = a4.val
    · subst c; rw [Function.update_self, if_pos (by omega), show a1.val = a4.val - 1 by omega, show a2.val = a4.val by omega]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' x e ⟨_, lx, hx⟩
    simp only [fold.node_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lx, by simpa using hx⟩

theorem node_spec (i n : Usize) (hi : i.val < n.val) (hn : n.val ≤ 31) : fold.node i n ⦃ r => Holds r.val ((range n.val).map (node i.val n.val).coeff) ⦄ := by
  unfold fold.node
  step with Cl.zeros n _ rfl as ⟨o, lo, ho⟩
  step with ho.write 0#usize (by simp; omega) as ⟨_, back, hb⟩
  obtain ⟨l1, u1⟩ := hb _ _ one_is
  refine spec_bind (Pₘ := fun r => r.1.val.length = n.val ∧ Upto r.1.val n.val (upper i.val n.val).coeff ∧ Is r.2 (lower i.val n.val)) ?_ ?_
  · unfold fold.node_loop0
    refine index_loop _ (fun k (s : V × Fe) => s.1.val.length = n.val ∧ Upto s.1.val n.val (upper i.val k).coeff ∧ Is s.2 (lower i.val k)) _ _ _ _ (by simp)
      ⟨l1.trans lo, u1.congr le_rfl fun t _ => by simp [upper, Function.update_apply, Polynomial.coeff_one], by simpa [lower] using one_is⟩ ?_ ?_
    · rintro l it it' ⟨x, b⟩ hl e ⟨lx, hx, hb⟩
      dsimp only at lx hx hb
      simp only [fold.node_loop0.body, e, bind_tc_ok]
      show (if _ then _ else _) ⦃ _ ⦄
      split
      · rename_i c
        have c : l.val ≠ i.val := by simpa using c
        step with shift_spec n l (by omega) _ lx hx as ⟨y, ly, hy⟩
        step with hy.read 0#usize (by simp; omega) as ⟨f, hf⟩
        simp only [lift, bind_tc_ok]
        step with small_is _ _ (cast64 l) as ⟨f1, hf1⟩
        step with mul_is hf hf1 as ⟨f2, hf2⟩
        step with neg_is hf2 as ⟨f3, hf3⟩
        step with hy.write 0#usize (by simp; omega) as ⟨_, bk, hk⟩
        have e1 := hcast128 i (by omega)
        have e2 := hcast128 l (by omega)
        step as ⟨d, hd⟩
        step with signed_is d _ hd as ⟨f4, hf4⟩
        step with mul_is hb hf4 as ⟨b1, hb1⟩
        refine ⟨_, rfl, (hk _ _ hf3).1.trans ly, (hk _ _ hf3).2.congr le_rfl fun t _ => ?_, hb1.congr ?_⟩
        · rw [upper, upper, erase_succ, if_neg c, mul_sub]
          rcases t with _ | t
          · simp
          · simp [Polynomial.coeff_mul_X]
        · rw [lower, lower, erase_succ, if_neg c, e1, e2]; push_cast; rfl
      · rename_i c
        have c : l.val = i.val := by simpa using c
        exact (spec_ok _).2 ⟨_, rfl, lx, by rwa [upper, erase_succ, if_pos c, mul_one], by rwa [lower, erase_succ, if_pos c, mul_one]⟩
    · rintro it it' ⟨x, b⟩ e h
      simp only [fold.node_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨x, b⟩ ⟨lx, hx, hb⟩
  dsimp only at lx hx hb ⊢
  step as ⟨w, hw⟩
  rw [hb.2] at hw
  unfold fold.node_loop1
  refine index_loop _ (fun k (y : V) => y.val.length = n.val ∧ Upto y.val n.val fun t =>
    if t < k then (node i.val n.val).coeff t else (upper i.val n.val).coeff t) _ _ _ _ (by simp) ⟨lx, hx.congr le_rfl fun t _ => by simp⟩ ?_ ?_
  · intro j it it' y hj e ⟨ly, hy⟩
    simp only [fold.node_loop1.body, e, bind_tc_ok]
    step with hy.read j hj as ⟨f, hf⟩
    rw [if_neg (by omega)] at hf
    step with mul_is hf hw as ⟨f1, hf1⟩
    step with hy.write j hj as ⟨_, bk, hk⟩
    refine ⟨_, rfl, (hk _ _ hf1).1.trans ly, (hk _ _ hf1).2.congr le_rfl fun t _ => ?_⟩
    by_cases c : t = j.val
    · subst c; rw [Function.update_self, if_pos (by omega), node_eq, Polynomial.coeff_mul_C]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' y e ⟨ly, hy⟩
    simp only [fold.node_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, upto_holds (hy.congr le_rfl fun t ht => if_pos ht) ly⟩

/-- The first k polynomials. -/
def Begun (b : alloc.vec.Vec V) (k : ℕ) : Prop := b.val.length = k ∧ ∀ i < k, Holds (b.val[i]!).val ((range (if i < 16 then 16 else 31)).map (basis i).coeff)
theorem Begun.push {b k} (h : Begun b k) (hk : k < 47) {v : V} (hv : Holds v.val ((range (if k < 16 then 16 else 31)).map (basis k).coeff)) :
    alloc.vec.Vec.push b v ⦃ r => Begun r (k + 1) ⦄ := by
  have := h.1
  have := @usize_big
  step as ⟨r, hr⟩
  refine ⟨by rw [hr]; simp [h.1], fun i hi => ?_⟩
  rw [hr, getElem!_pos _ _ (by simp; omega)]
  by_cases c : i < k
  · rw [List.getElem_append_left (by omega), ← getElem!_pos b.val i]; exact h.2 i c
  · obtain rfl : i = k := by omega
    rw [List.getElem_append_right (by omega)]; simpa using hv

theorem sent_spec (m i : Usize) (hm : m.val < 30) (hi : i.val = 15) : (if m < i then ok m else m + 1#usize) ⦃ r => r.val = sentPoint m.val ⦄ := by
  have := @usize_big
  unfold sentPoint
  split <;> rename_i c <;> simp only [UScalar.lt_equiv, hi] at c
  · simp [c]
  · step as ⟨r, hr⟩; rw [if_neg c, hr]

theorem basis_new (coin : Bool) : fold.Basis.new coin ⦃ b => coin = true → IsBasis b ⦄ := by
  unfold fold.Basis.new
  split
  swap
  · simp_all
  have := wide16; have := points30; have := @usize_big
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1⟩
  step with node_spec i i1 (by omega) (by omega) as ⟨last, hl⟩
  rw [show i.val = 15 by omega, show i1.val = 31 by omega] at hl
  refine spec_bind (Pₘ := fun r => Begun r 16) ?_ fun o ho => ?_
  · unfold fold.Basis.new_loop0
    refine index_loop _ (fun k x => Begun x k) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · intro j it it' x hj e hx
      simp only [fold.Basis.new_loop0.body, e, bind_tc_ok]
      step with node_spec j fold.WIDE hj (by omega) as ⟨v, hv⟩
      step with hx.push (by omega) (v := v) (by rw [wide16] at hv hj; simpa [basis, hj] using hv) as ⟨y, hy⟩
      exact ⟨_, rfl, hy⟩
    · intro it it' x e hx
      simp only [fold.Basis.new_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, wide16 ▸ hx⟩
  refine spec_bind (Pₘ := fun r => Begun r 46) ?_ fun o1 ho1 => ?_
  · unfold fold.Basis.new_loop1
    refine index_loop _ (fun k x => Begun x (16 + k)) _ _ _ _ (by simp) ho ?_ ?_
    · intro m it it' x hm e hx
      simp only [fold.Basis.new_loop1.body, e, bind_tc_ok]
      step as ⟨a, ha, _⟩
      step with sent_spec m a (by omega) (by omega) as ⟨m1, hm1⟩
      step as ⟨a1, ha1⟩
      have : sentPoint m.val < 31 := by unfold sentPoint; split <;> omega
      step with node_spec m1 a1 (by omega) (by omega) as ⟨w, hw⟩
      rw [hm1, show a1.val = 31 by omega] at hw
      obtain ⟨lw, uw⟩ := holds_upto hw
      have ul := (holds_upto hl).2
      refine spec_bind (Pₘ := fun r => Holds r.val ((range 31).map (basis (16 + m.val)).coeff)) ?_ fun w1 hw1 => ?_
      · unfold fold.Basis.new_loop1_loop0
        have ln : (alloc.vec.Vec.len w).val = 31 := by simpa using lw
        refine index_loop _ (fun k (y : V) => y.val.length = 31 ∧ Upto y.val 31 fun t =>
          if t < k then (basis (16 + m.val)).coeff t else (node (sentPoint m.val) 31).coeff t) _ _ _ _ (by simp) ⟨lw, uw.congr le_rfl fun t _ => by simp⟩ ?_ ?_
        · intro u jt jt' y hu e ⟨ly, hy⟩
          simp only [fold.Basis.new_loop1_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
          step as ⟨q, hq, _⟩
          refine spec_bind (Pₘ := fun f => Is f ((basis (16 + m.val)).coeff u.val)) ?_ fun f hf => ?_
          · split <;> rename_i c <;> simp only [UScalar.lt_equiv, show q.val = 15 by omega] at c
            · step with hy.read u (by omega) as ⟨f1, hf1⟩
              step with ul.read u (by omega) as ⟨f2, hf2⟩
              refine spec_mono (sub_is hf1 hf2) fun r hr => hr.congr ?_
              rw [if_neg (by omega), basis, if_neg (by omega), if_pos (by omega), sentPoint, if_pos c, Nat.add_sub_cancel_left, Polynomial.coeff_sub]
            · refine spec_mono (hy.read u (by omega)) fun r hr => hr.congr ?_
              rw [if_neg (by omega), basis, if_neg (by omega), if_neg (by omega), if_pos (by omega), sentPoint, if_neg c, show 16 + m.val - 15 = m.val + 1 by omega]
          step with hy.write u (by omega) as ⟨_, bk, hk⟩
          refine ⟨_, rfl, (hk _ _ hf).1.trans ly, (hk _ _ hf).2.congr le_rfl fun t _ => ?_⟩
          by_cases c : t = u.val
          · subst c; rw [Function.update_self, if_pos (by omega)]
          · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
        · intro jt jt' y e ⟨ly, hy⟩
          simp only [fold.Basis.new_loop1_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, upto_holds (hy.congr le_rfl fun t ht => if_pos (ln ▸ ht)) ly⟩
      step with hx.push (by omega) (v := w1) (by rwa [if_neg (by omega)]) as ⟨y, hy⟩
      exact ⟨_, rfl, hy⟩
    · intro it it' x e hx
      simp only [fold.Basis.new_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [points30] at hx⟩
  step with ho1.push (by omega) (v := last) (by simpa [basis] using hl) as ⟨y, hy⟩
  exact fun _ => hy

theorem at_upto {b} (hb : IsBasis b) (m : Slice Fe) {μ : ℕ → F} (hm : Upto m.val 31 μ) :
    fold.Basis.at b m ⦃ y => Holds y.val.val ((range 47).map fun i => ∑ u ∈ Finset.range 31, (basis i).coeff u * μ u) ⦄ := by
  unfold fold.Basis.at fold.Basis.at_loop0
  have ln : (alloc.vec.Vec.len b).val = 47 := by simpa using hb.1
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine index_loop _ (fun k (x : zeroize.Zeroizing V) => Holds x.val.val ([] ++ (range k).map fun i => ∑ u ∈ Finset.range 31, (basis i).coeff u * μ u))
    _ _ _ _ (by simp) (by simp [Holds, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' x hi e hx
    rw [ln] at hi
    have lb := hb.1
    simp only [fold.Basis.at_loop0.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    obtain ⟨lv, uv⟩ := holds_upto (hb.2 i.val hi)
    rw [getElem!_pos b.val i.val (by omega), ← hv] at lv uv
    have hd := basis_degree hi
    generalize hn : (if i.val < 16 then 16 else 31) = n at lv uv hd
    have n31 : n ≤ 31 := by rw [← hn]; split <;> omega
    refine spec_bind (Pₘ := fun s => Is s (∑ u ∈ Finset.range 31, (basis i.val).coeff u * μ u)) ?_ fun s hs => ?_
    · unfold fold.Basis.at_loop0_loop0
      have l1 : (alloc.vec.Vec.len v).val = n := by simpa using lv
      refine index_loop _ (fun k s => Is s (∑ u ∈ Finset.range k, (basis i.val).coeff u * μ u)) _ _ _ _ (by simp) zero_is ?_ ?_
      · intro u jt jt' s hu e hs
        simp only [fold.Basis.at_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨v1, hv1⟩
        rw [← hv] at hv1; subst hv1
        step with uv.read u (by omega) as ⟨f, hf⟩
        step with hm.slice u (by omega) as ⟨f1, hf1⟩
        step with mul_is hf hf1 as ⟨f2, hf2⟩
        step with add_is hs hf2 as ⟨s1, hs1⟩
        exact ⟨_, rfl, hs1.congr (Finset.sum_range_succ _ _).symm⟩
      · intro jt jt' s e hs
        simp only [fold.Basis.at_loop0_loop0.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, hs.congr ?_⟩
        rw [l1]
        exact Finset.sum_subset (Finset.range_mono n31) fun u _ hu => by
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_le (by simpa using hu)), zero_mul]
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    step with push_is hx (by simp; omega) hs as ⟨y, hy⟩
    exact ⟨_, rfl, grow _ (fun i => ∑ u ∈ Finset.range 31, (basis i).coeff u * μ u) _ ▸ hy⟩
  · intro it it' x e hx
    simp only [fold.Basis.at_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ln ▸ hx⟩

theorem powers_spec {z ζ} (hz : Is z ζ) : fold.powers z ⦃ r => Upto r.val 31 (ζ ^ ·) ⦄ := by
  unfold fold.powers fold.powers_loop
  have := points30; have := @usize_big
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_spec Fe.Insts.CoreCloneClone Fe.ONE i rfl as ⟨o, ho, _⟩
  step as ⟨n, hn⟩
  have u0 : Upto o.val 31 fun _ => 1 := by rw [ho, show i.val = 31 by omega]; exact upto_replicate one_is _
  refine index_loop _ (fun k (x : V) => 1 ≤ k ∧ Upto x.val 31 fun t => if t < k then ζ ^ t else 1) _ _ _ _ (by simp; omega)
    ⟨le_rfl, u0.congr le_rfl fun t _ => by split <;> simp_all⟩ ?_ ?_
  · intro u it it' x hu e ⟨h1, hx⟩
    simp only [fold.powers_loop.body, e, bind_tc_ok]
    step as ⟨j, hj, _⟩
    step with hx.read j (by omega) as ⟨f, hf⟩
    rw [if_pos (by omega)] at hf
    step with mul_is hf hz as ⟨f1, hf1⟩
    step with hx.write u (by omega) as ⟨_, bk, hk⟩
    refine ⟨_, rfl, by omega, (hk _ _ hf1).2.congr le_rfl fun t _ => ?_⟩
    by_cases c : t = u.val
    · subst c; rw [Function.update_self, if_pos (by omega), ← pow_succ, show j.val + 1 = u.val by omega]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' x e ⟨_, hx⟩
    simp only [fold.powers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr le_rfl fun t ht => if_pos (by omega)⟩
/-- All polynomials at a public value. -/
theorem at_point {b} (hb : IsBasis b) {v : V} {ζ : F} (hv : Upto v.val 31 (ζ ^ ·)) :
    fold.Basis.at b (alloc.vec.Vec.deref v) ⦃ y => Upto y.val.val 47 fun i => (basis i).eval ζ ⦄ :=
  spec_mono (at_upto hb _ (by rwa [deref_val])) fun y hy => (holds_upto hy).2.congr le_rfl fun i hi =>
    (Polynomial.eval_eq_sum_range' ((basis_degree hi).trans_le (by split <;> omega)) ζ).symm

end Refine.PingoHelped.Ahead
