import Refine.GlazeDealer.Proof.Whole.Sums
import Refine.Glaze.Proof.Steer.Base
/-! # The test that the shares add up to the key -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq modq ntt)
open Mldsa (par read_spec set_get Poly Red AllRed rq vq ri vi IsMatrix)
open Listed (slice_read)
open List (range Forall₂)
set_option maxRecDepth 4000


theorem take_step {α : Type} (l : List α) (i : ℕ) (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] :=
  List.take_succ_eq_append_getElem h

/-- The shares are summed, and compared with the rests if same is set. -/
theorem sum_spec (n : ℕ) (M : Slice dealer.Member) (same : Bool) (z : zeroize.Zeroizing (Vec Ints)) (h25 : M.val.length ≤ 25)
    (hz : z.val.val.length = n ∧ ∀ j < n, ∀ i < 256, (z.val.val[j]!).val[i]! = 0#i64)
    (hM : ∀ m ∈ M.val, m.share.val.length = n ∧ m.rest.val.length = n ∧ ∀ x ∈ m.share.val, Small 40 (ip x)) :
    dealer.adds_up_loop0 ⟨0#usize, M.len⟩ M same 0#i64 z ⦃ a y => (a = 0#i64 ↔ (same = true → ∀ m ∈ M.val, m.share = m.rest)) ∧
      y.val.val.length = n ∧ ∀ j < n, ∀ i : Fin 256, (ip y.val.val[j]!)[i] = (M.val.map fun m => (ip m.share.val[j]!)[i]).sum ∧
        |(ip y.val.val[j]!)[i]| ≤ 25 * 2 ^ 40 ⦄ := by
  unfold dealer.adds_up_loop0
  refine index_loop _ (fun k (s : Bool × I64 × zeroize.Zeroizing (Vec Ints)) => s.1 = same ∧
    (s.2.1 = 0#i64 ↔ (same = true → ∀ m ∈ M.val.take k, m.share = m.rest)) ∧ s.2.2.val.val.length = n ∧ ∀ j < n, ∀ i : Fin 256,
      (ip s.2.2.val.val[j]!)[i] = ((M.val.take k).map fun m => (ip m.share.val[j]!)[i]).sum ∧ |(ip s.2.2.val.val[j]!)[i]| ≤ k * 2 ^ 40)
    _ _ _ _ (by simp) ⟨rfl, by simp, hz.1, fun j hj i => by
      rw [Fin.getElem_fin, ip_get, hz.2 j hj i i.isLt]; simp⟩ ?_ ?_
  · rintro k it it' ⟨b, a, y⟩ hk e ⟨rfl, h1, h2, h3⟩
    have hk : k.val < M.val.length := by simpa using hk
    dsimp only at h1 h2 h3
    obtain ⟨l1, l2, sm⟩ := hM _ (List.getElem_mem hk)
    have one (j) (hj : j < n) (i : Fin 256) : |(ip M.val[k.val].share.val[j]!)[i]| < 2 ^ 40 :=
      small_iff.1 (sm _ (by rw [getElem!_pos _ j (by omega)]; exact List.getElem_mem _)) i i.isLt
    have fit (j) (hj : j < n) (i : Fin 256) : |(ip y.val.val[j]!)[i] + (ip M.val[k.val].share.val[j]!)[i]| ≤ (k.val + 1 : ℕ) * 2 ^ 40 := by
      have := (h3 j hj i).2
      have := one j hj i
      refine (abs_add_le ..).trans ?_
      push_cast; linarith
    simp only [dealer.adds_up_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      alloc.vec.Vec.deref_mut]
    step as ⟨m, em⟩
    subst em
    have h2' : y.val.slice.length = n := h2
    step with add_times_spec y.val.slice M.val[k.val].share.deref 1#i64 (by rw [h2', ← l1]; simp) (fun j hj i => by
      have := fit j (h2' ▸ hj) i
      have : ((k.val + 1 : ℕ) : ℤ) ≤ 25 := by omega
      simp only [deref_val, show (1#i64).val = 1 from rfl, one_mul]
      change |(ip y.val.val[j]!)[i] + _| < _
      nlinarith) as ⟨w, lw, ew⟩
    have sums (j) (hj : j < n) (i : Fin 256) : (ip w.val[j]!)[i] = ((M.val.take (k.val + 1)).map fun m => (ip m.share.val[j]!)[i]).sum ∧
        |(ip w.val[j]!)[i]| ≤ (k.val + 1 : ℕ) * 2 ^ 40 := by
      have := ew j (h2' ▸ hj) i
      simp only [deref_val, show (1#i64).val = 1 from rfl, one_mul] at this
      change _ = (ip y.val.val[j]!)[i] + _ at this
      rw [this, take_step _ _ hk, List.map_append, List.sum_append, ← (h3 j hj i).1]
      exact ⟨by simp, fit j hj i⟩
    have lw : w.val.length = n := lw.trans h2
    split <;> rename_i c
    · step as ⟨m2, e2⟩
      step as ⟨m3, e3⟩
      subst e2 e3
      step with Listed.differences_spec M.val[k.val].share.deref M.val[k.val].rest.deref (by rw [deref_val, deref_val, l1, l2]) as ⟨d, ed⟩
      refine ⟨_, rfl, c.symm, ?_, lw, sums⟩
      simp only [deref_val] at ed
      rw [or_zero, h1, ed, take_step _ _ hk]
      simp only [c, forall_const, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
      exact and_congr_right fun _ => ⟨fun h => alloc.vec.Vec.ext _ _ h, fun h => by rw [h]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using c, by simpa [c] using h1, lw, sums⟩
  · rintro it it' ⟨b, a, y⟩ e ⟨-, h1, h2, h3⟩
    simp only [dealer.adds_up_loop0.body, e, bind_tc_ok]
    simp only [Slice.len_val, List.take_length] at h1 h3
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, fun j hj i => ⟨(h3 j hj i).1, (h3 j hj i).2.trans ?_⟩⟩
    have : (M.val.length : ℤ) ≤ 25 := by omega
    nlinarith

/-- The image is compared with D t, place by place. -/
theorem compare_spec (k : ℕ) (K : Usize) (hK : K.val = k) (p : fips.Public) (D : I64) (w : zeroize.Zeroizing (Vec Poly)) (hD : |D.val| ≤ 2520)
    (h1 : AllRed p.t1.val k) (h0 : k ≤ p.t0.val.length ∧ ∀ x ∈ p.t0.val, Small 13 (ip x)) (hw : k ≤ w.val.val.length) :
    dealer.adds_up_loop1 ⟨0#usize, K⟩ p D w 0#u32 ⦃ d => d.val = 0 ↔ ∀ r < k, ∀ i < 256, (((w.val.val[r]!).val[i]!).val : ℤ) =
      D.val * (2 ^ 13 * ((p.t1.val[r]!).val[i]!).val + ((p.t0.val[r]!).val[i]!).val) % q ⦄ := by
  have hN := N_val
  let P (r i : ℕ) : Prop := (((w.val.val[r]!).val[i]!).val : ℤ) =
    D.val * (2 ^ 13 * ((p.t1.val[r]!).val[i]!).val + ((p.t0.val[r]!).val[i]!).val) % q
  unfold dealer.adds_up_loop1
  refine index_loop _ (fun u (s : fips.Public × U32) => s.1 = p ∧ (s.2.val = 0 ↔ ∀ r < u, ∀ i < 256, P r i)) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro r it it' ⟨p₀, d⟩ hr e ⟨e₀, a⟩
    obtain rfl : p = p₀ := e₀.symm
    have hr : r.val < k := hK ▸ hr
    simp only [dealer.adds_up_loop1.body, e, bind_tc_ok]
    have inner : dealer.adds_up_loop1_loop0 ⟨0#usize, ring.N⟩ p D w d r ⦃ p' z => p' = p ∧ (z.val = 0 ↔ d.val = 0 ∧ ∀ i < 256, P r.val i) ⦄ := by
      unfold dealer.adds_up_loop1_loop0
      refine index_loop _ (fun u (z : U32) => z.val = 0 ↔ d.val = 0 ∧ ∀ i < u, P r.val i) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro i it it' z hi e b
        have hi : i.val < 256 := hN ▸ hi
        have q' : q = 8380417 := rfl
        simp only [dealer.adds_up_loop1_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
          alloc.vec.Vec.index_slice_index]
        step with Comb.vec_read p.t1 r (by have := h1.1; omega) as ⟨a1, e1⟩
        step with read_spec a1 i hi as ⟨x1, ex1⟩
        have b1 : x1.val < q := by rw [ex1, e1]; exact h1.2 _ hr _ hi
        have c1 : (UScalar.hcast .I64 x1).val = x1.val := by
          rw [UScalar.hcast_val_eq]
          exact Int.bmod_eq_of_le (by simp) (by simp; omega)
        step as ⟨s, es⟩
        have es : s.val = 2 ^ 13 * x1.val := by
          rw [es, c1, Int.shiftLeft_eq, mul_comm]
          exact Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega)
        step with Comb.vec_read p.t0 r (by omega) as ⟨a0, e0⟩
        step with read_spec a0 i hi as ⟨x0, ex0⟩
        have b0 : |x0.val| < 2 ^ 13 := by
          have := small_iff.1 (h0.2 a0 (by rw [e0, getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)) _ hi
          rwa [ip_get, ← ex0] at this
        rw [abs_lt] at b0
        step as ⟨t, et⟩
        step with Comb.vec_read w.val r (by omega) as ⟨a2, e2⟩
        step with read_spec a2 i hi as ⟨x2, ex2⟩
        have bt : |t.val| < 2 ^ 37 := by rw [abs_lt]; omega
        have bm : |D.val * t.val| < 2 ^ 49 := by
          rw [abs_mul]; nlinarith [abs_nonneg D.val, abs_nonneg t.val]
        rw [abs_lt] at bm
        step as ⟨m, em⟩
        step with Mldsa.reduce_signed_spec m (by omega) as ⟨v, ev⟩
        refine ⟨_, rfl, ?_⟩
        rw [UScalar.val_or, Nat.or_eq_zero_iff, b, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right, and_assoc]
        simp only [P, ← e1, ← e0, ← e2, ← ex1, ← ex0, ← ex2, ← es, ← et, ← em, ← ev, Nat.cast_inj]
      · intro it it' z e b
        simp only [dealer.adds_up_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, hN ▸ b⟩
    step with inner as ⟨p', z, ep, b⟩
    exact ⟨_, rfl, ep, by rw [b, a]; exact (Nat.forall_lt_succ_right (p := fun r => ∀ i < 256, P r i)).symm⟩
  · rintro it it' ⟨p₀, d⟩ e ⟨-, a⟩
    simp only [dealer.adds_up_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hK ▸ a⟩

theorem adds_up_spec (hw : Words64) (p : fips.Public) (A : Matrix p.format) (h : KeyIs p.format p A)
    (low : (par (setOf p.format)).k ≤ p.t0.length ∧ ∀ x ∈ p.t0.val, Small 13 (ip x)) (u : Option (Slice Ints))
    (M : Slice dealer.Member) (same : Bool) (D n : ℕ) (hn : n = (par (setOf p.format)).l + (par (setOf p.format)).k)
    (h0 : 0 < M.val.length) (h25 : M.val.length ≤ 25) (hD : D ≤ 2520) (hu : ∀ x ∈ u, x.val.length = n ∧ ∀ a ∈ x.val, Small 36 (ip a))
    (hM : ∀ m ∈ M.val, m.scale.val = D ∧ m.share.val.length = n ∧ m.rest.val.length = n ∧ ∀ x ∈ m.share.val, Small 40 (ip x)) :
    dealer.adds_up p u M same ⦃ b => b = true ↔ AddsUp A (Fips204.pkDecode _ (text p.pk)).2 (p.t0.val.map ip) D
      (u.map (·.val.map ip)) (M.val.map (·.share.val.map ip)) ∧ (same = true → ∀ m ∈ M.val, m.share = m.rest) ⦄ := by
  obtain ⟨eD, ln, -⟩ := hM _ (List.getElem_mem h0)
  unfold dealer.adds_up
  step as ⟨m, em⟩
  step as ⟨m', em'⟩
  subst em em'
  step with Steer.rows_spec core.clone.CloneI64 (fun _ => rfl) 0#i64 as ⟨z, lz, ez⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have ln' : (alloc.vec.Vec.len M.val[0].share).val = n := by simpa using ln
  step with sum_spec n M same ⟨z⟩ h25 ⟨lz.trans ln', fun j hj => ez j (ln' ▸ hj)⟩ (fun m hm => (hM m hm).2) as ⟨a, y, ea, ly, ey⟩
  let x := total D (u.map (·.val.map ip)) (M.val.map (·.share.val.map ip))
  have shares (j) (hj : j < n) (i : Fin 256) : ((M.val.map (·.share.val.map ip)).map fun x => (x[j]!)[i]).sum = (ip y.val.val[j]!)[i] := by
    rw [(ey j hj i).1, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun m hm => by
      simp only [Function.comp]; rw [Nonce.map_ip _ _ (by have := (hM m hm).2.1; omega)])
  refine spec_bind (Pₘ := fun s : zeroize.Zeroizing (Vec Ints) => s.val.val.length = n ∧ ∀ j < n, ip s.val.val[j]! = x j ∧ Small 49 (x j)) ?_ ?_
  · cases u with
    | none =>
      refine (spec_ok _).2 ⟨ly, fun j hj => ?_⟩
      have e : ip y.val.val[j]! = x j := Vector.ext fun i hi => by
        simp only [x, total, Vector.getElem_ofFn, Option.map_none, Option.elim_none, mul_zero, sub_zero]
        exact (shares j hj ⟨i, hi⟩).symm
      exact ⟨e, e ▸ small_iff.2 fun i hi => (ey j hj ⟨i, hi⟩).2.trans_lt (by norm_num)⟩
    | some v =>
      obtain ⟨lv, sv⟩ := hu v rfl
      have fit (j) (hj : j < n) (i : Fin 256) : |(ip y.val.val[j]!)[i] + -D * (ip v.val[j]!)[i]| < 2 ^ 49 := by
        have b1 := (ey j hj i).2
        have b2 := small_iff.1 (sv _ (show v.val[j]! ∈ v.val by rw [getElem!_pos _ j (by omega)]; exact List.getElem_mem _)) i i.isLt
        have : (D : ℤ) ≤ 2520 := by omega
        refine (abs_add_le ..).trans_lt ?_
        rw [abs_mul, abs_neg, Nat.abs_cast]
        change |(ip v.val[j]!)[i]| < _ at b2
        nlinarith [abs_nonneg (ip v.val[j]!)[i]]
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
      step as ⟨c, ec⟩
      rw [eD] at ec
      have ly' : y.val.slice.length = n := ly
      step with add_times_spec y.val.slice v c (by rw [ly', ← lv]) (fun j hj i => by
        rw [ec]; exact (fit j (ly' ▸ hj) i).trans (by norm_num)) as ⟨s, ls, es⟩
      refine ⟨ls.trans ly, fun j hj => ?_⟩
      have e (i : Fin 256) : (x j)[i] = (ip y.val.val[j]!)[i] + -D * (ip v.val[j]!)[i] := by
        have m : (v.val.map ip)[j]! = ip v.val[j]! := Nonce.map_ip _ _ (lv ▸ hj)
        rw [← shares j hj i, ← m, neg_mul, ← sub_eq_add_neg]
        exact Vector.getElem_ofFn i.isLt
      refine ⟨Vector.ext fun i hi => ?_, small_iff.2 fun i hi => ?_⟩
      · have := es j (ly' ▸ hj) ⟨i, hi⟩
        rw [ec] at this
        exact this.trans (e ⟨i, hi⟩).symm
      · have := fit j hj ⟨i, hi⟩
        rwa [← e] at this
  rintro s ⟨ls, es⟩
  step with image_spec hw p A rfl rfl h.matrix s.val.deref x (by simpa [← hn] using ls) (by simpa [← hn] using es) as ⟨w, lw, rw', ew⟩
  step with compare_spec _ w.len (by simpa using lw) p M.val[0].scale ⟨w⟩ (by rw [eD, Nat.abs_cast]; omega) h.t1.1 low lw.ge as ⟨d, ed⟩
  simp only [ct.open, spec_ok, Bool.and_eq_true, decide_eq_true_eq, ea, UScalar.eq_equiv d]
  refine and_congr_left fun _ => ed.trans ?_
  unfold AddsUp
  rw [← ew, ← h.t1.2, eD]
  have one (r : ℕ) (hr : r < (par (setOf p.format)).k) (i : ℕ) (hi : i < 256) (t : ℤ) : (rq w.val[r]!)[i] = (t : Fq) ↔
      (((w.val[r]!).val[i]!).val : ℤ) = t % q := by
    have := rw'.2 r hr i hi
    rw [show (rq w.val[r]!)[i] = (((w.val[r]!).val[i]!).val : Fq) from Vector.getElem_ofFn hi, ← Int.cast_natCast,
      ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt (by omega) (by omega)]
  simp only [Vector.ext_iff, vq, vi, modq, toRq, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin]
  refine forall₂_congr fun r hr => forall₂_congr fun i hi => ?_
  rw [one r hr i hi, Nonce.map_ip _ _ (by have := low.1; simp at this; omega), ip_get]
  simp only [ri, Vector.getElem_ofFn]

end Refine.Glaze.Dealer
