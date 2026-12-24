import Refine.MoulinCore.Proof.Secret
import Refine.MoulinHelped.Core.Proof.Statistic.Cells
import Refine.MoulinHelped.Core.Proof.Statistic.On
import Refine.MoulinHelped.Proof.Short.Words
import Rust.MoulinHelped.Funs
import MoulinHelped.Proof.MacField
open Refine.Moulin Shared.Gauss Moulin MoulinHelped.MacField
/-! # The gate's gap of one attempt

value_at reads coefficient a of the share of Delta v, accepted_at that of Delta b, and gap puts them together with the
keys and the mask into the model's testGap. -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_helped
open Refine.Helped.Small (F4 vals4 elem4)
open Refine.Helped.Gate
open Shared.Gauss (conj)

@[step] theorem row_spec : deposit.ROW ⦃ r => r.val = 377 ⦄ := by
  unfold deposit.ROW dist.CELLS ntt.N; step*
/-- The product of the factors on the correlation and on the Gram values, with the row's own value. -/
theorem value_at_spec (ready : deposit.Ready) {term factors : Slice field.Fp} {T : ℕ → Fp} {n : ℕ} (ht : Wp term.val n T)
    {Gm : ℕ → Fp} {m : ℕ} (hg : Wp ready.gram.val m Gm) {F : ℕ → Fp} (hf : Wp factors.val 3201 F) (a : Usize)
    (hn : 377 * (a.val + 1) ≤ n) (hm : 128 * (a.val + 1) ≤ m) :
    short.value_at ready term factors a ⦃ r => FpOk r ∧ fpOf r = ∑ k ∈ range 256, F (2816 + k) * T (377 * a.val + k) +
      ∑ k ∈ range 128, F (3072 + k) * Gm (128 * a.val + k) + T (377 * a.val + 256) ⦄ := by
  unfold short.value_at
  step as ⟨rw1, erw1⟩
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  step as ⟨rw2, erw2⟩
  step as ⟨i2, ei2⟩
  rw [erw1] at ei; rw [erw2] at ei2
  refine spec_bind (ht.slice_spec term rfl i i2 377 (by omega) (by omega)) fun row hrow => ?_
  erw [secret_deref, bind_tc_ok]
  have nv : ntt.N.val = 256 := by unfold ntt.N; rfl
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  rw [nv] at e3 e5
  replace e3 : i3.val = 128 := by omega
  replace e5 : i5.val = 128 := by omega
  rw [e3] at e4; rw [e5, e6] at e7
  refine spec_bind (hg.vec_spec i4 i7 128 (by omega) (by omega)) fun gm hgm => ?_
  refine spec_bind gram_spec fun g8 eg8 => ?_
  step as ⟨i9, e9⟩
  refine spec_bind gram_spec fun g10 eg10 => ?_
  refine spec_bind (hf.slice_spec factors rfl i9 g10 256 (by rw [e9, eg8, eg10, nv]) (by omega)) fun s hs => ?_
  refine spec_bind (hs.dot_spec hrow s row rfl rfl (by norm_num) (by norm_num)) fun f ⟨gf, ef⟩ => ?_
  refine spec_bind gram_spec fun g11 eg11 => spec_bind coin_spec fun g12 eg12 => ?_
  refine spec_bind (hf.slice_spec factors rfl g11 g12 128 (by rw [eg11, eg12]) (by omega)) fun s1 hs1 => ?_
  refine spec_bind (hs1.dot_spec hgm s1 gm rfl rfl (by norm_num) le_rfl) fun f1 ⟨gf1, ef1⟩ => ?_
  refine spec_bind (fpLaws.add f f1 gf gf1) fun f2 ⟨gf2, ef2⟩ => ?_
  refine spec_bind (hrow.index_spec row rfl ntt.N (by omega)) fun f3 ⟨gf3, ef3⟩ => spec_mono (fpLaws.add f2 f3 gf2 gf3) fun r ⟨gr, er⟩ => ⟨gr, ?_⟩
  show fpLaws.val r = _
  rw [er, ef2]
  change fpOf f + fpOf f1 + fpOf f3 = _
  rw [ef, ef1, ef3, ei, e9, eg8, nv, e4, eg11]
/-- The sum over the cells that the statistic admits. -/
theorem accepted_at_spec {term : Slice field.Fp} {T : ℕ → Fp} {n : ℕ} (ht : Wp term.val n T) (cells : Slice Bool) (hc : cells.val.length = 120)
    (a : Usize) (hn : 377 * (a.val + 1) ≤ n) :
    short.accepted_at term cells a ⦃ r => FpOk r ∧ fpOf r = ∑ j ∈ range 120 with cells.val[j]! = true, T (377 * a.val + 257 + j) ⦄ := by
  unfold short.accepted_at short.accepted_at_loop
  step as ⟨rw1, erw1⟩
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  step as ⟨rw2, erw2⟩
  step as ⟨i2, ei2⟩
  rw [erw1] at ei; rw [erw2] at ei2
  refine spec_bind (ht.slice_spec term rfl i i2 377 (by omega) (by omega)) fun row hrow => ?_
  have nv : ntt.N.val = 256 := by unfold ntt.N; rfl
  refine index_loop _ (fun p (s : field.Fp) => FpOk s ∧ fpOf s = ∑ j ∈ range p with cells.val[j]! = true, T (377 * a.val + 257 + j))
    _ _ _ _ (by simp) ⟨by unfold FpOk field.Fp.ZERO; simp, by unfold fpOf field.Fp.ZERO; simp⟩ ?_ ?_
  · rintro p it it' s hp k ⟨g, J⟩
    have hp : p.val < 120 := by scalar_tac
    simp only [short.accepted_at_loop.body, k, bind_tc_ok]
    step as ⟨b, eb⟩
    split
    · step as ⟨j1, ej1⟩
      step as ⟨j2, ej2⟩
      rw [nv] at ej1
      refine spec_bind (hrow.index_spec row rfl j2 (by omega)) fun x ⟨gx, ex⟩ => spec_bind (fpLaws.add s x g gx) fun y ⟨gy, ey⟩ =>
        (spec_ok _).2 ⟨_, rfl, gy, ?_⟩
      rw [show fpOf y = fpLaws.val y from rfl, ey, sum_filter, sum_range_succ, ← sum_filter]
      change fpOf s + fpOf x = _
      rw [J, ex, ej2, ej1, ei, if_pos (by rw [getElem!_pos cells.val p.val (by omega)]; simpa [eb] using ‹b = true›)]
      congr 2; omega
    · refine (spec_ok _).2 ⟨_, rfl, g, ?_⟩
      rw [J, sum_filter, sum_filter, sum_range_succ, if_neg (by rw [getElem!_pos cells.val p.val (by omega)]; simpa [eb] using ‹¬ b = true›), add_zero]
  · rintro it it' s k J
    simp only [short.accepted_at_loop.body, k, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hc] using J⟩
theorem f4Of_make (a b c d : field.Fp) : f4Of (Array.make 4#usize [a, b, c, d]) = elem4 ![fpOf a, fpOf b, fpOf c, fpOf d] := by
  unfold f4Of; congr 1; funext i; fin_cases i <;> rfl
theorem f4Ok_make {a b c d : field.Fp} (ha : FpOk a) (hb : FpOk b) (hc : FpOk c) (hd : FpOk d) : F4Ok (Array.make 4#usize [a, b, c, d]) := by
  intro i; fin_cases i <;> assumption
theorem root_eq : elem4 ![0, 1, 0, 0] = (AdjoinRoot.root _ : F4) := by
  rw [show (elem4 : (Fin 4 → Fp) ≃ₗ[Fp] F4) = ofCoords from rfl, elem4_eq, Fin.sum_univ_four]; simp
theorem wp_of_below {l : List U64} {n : ℕ} {x : Fin n → Fp} (h : Below P l x) : Wp l n fun i => if hi : i < n then x ⟨i, hi⟩ else 0 := by
  have ln : l.length = n := by simpa [nats] using congrArg List.length h
  refine ⟨ln, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_ofFn, Option.map_some] at this
  rw [dif_pos (ln ▸ hi), Option.some.injEq] at this
  show FpOk l[i] ∧ fpOf l[i] = (if hi : i < n then x ⟨i, hi⟩ else 0)
  rw [dif_pos (ln ▸ hi)]
  exact ⟨by show _ < _; rw [this]; exact ZMod.val_lt _, by show ((l[i].val : ℕ) : Fp) = _; rw [this, ZMod.natCast_zmod_val]⟩
theorem wp_read4 {l : List U64} {n : ℕ} {f : ℕ → Fp} (h : Wp l n f) (s : Slice U64) (e : s.val = l) (hn : 4 ≤ n) :
    field.F4.Insts.Moulin_coreFieldElementFp.read s 0#usize ⦃ r => F4Ok r ∧ f4Of r = elem4 fun a => f a ⦄ := by
  subst e
  refine spec_mono (f4ElemLaws.read s 0#usize (by rw [h.1]; simpa using hn) h.goods) fun r ⟨g, c⟩ => ⟨g, f4_ext fun i => ?_⟩
  rw [show f4Of r = f4ElemLaws.val r from rfl]
  erw [c i]
  simp only [LinearEquiv.apply_symm_apply]
  have := (h.2 i.val (by rw [h.1]; omega)).2
  simpa using this
theorem elem4_sum (s : Finset ℕ) (c : ℕ → Fp) (t : Fin 4 → ℕ → Fp) :
    elem4 (fun a => ∑ k ∈ s, c k * t a k) = ∑ k ∈ s, c k • elem4 (fun a => t a k) := by
  rw [show (fun a => ∑ k ∈ s, c k * t a k) = ∑ k ∈ s, c k • (fun a => t a k) by funext a; simp [Finset.sum_apply], map_sum]
  simp_rw [map_smul]
theorem elem4_add (f g : Fin 4 → Fp) : elem4 (fun a => f a + g a) = elem4 f + elem4 g := map_add elem4 f g
theorem elem4_sum' (s : Finset ℕ) (t : Fin 4 → ℕ → Fp) : elem4 (fun a => ∑ k ∈ s, t a k) = ∑ k ∈ s, elem4 (fun a => t a k) := by
  rw [show (fun a => ∑ k ∈ s, t a k) = ∑ k ∈ s, (fun a => t a k) by funext a; simp [Finset.sum_apply], map_sum]
theorem make4 (f0 f1 f2 f3 : field.Fp) {S : Fin 4 → Fp} (e0 : fpOf f0 = S 0) (e1 : fpOf f1 = S 1) (e2 : fpOf f2 = S 2) (e3 : fpOf f3 = S 3) :
    f4Of (Array.make 4#usize [f0, f1, f2, f3]) = elem4 S := by
  rw [f4Of_make]; congr 1; funext i; fin_cases i <;> simp [e0, e1, e2, e3]
/-- The gate's gap: the share of Delta v less v times the share of Delta, plus Z times Delta (b - 1), less the mask. X k is
the F4 element of the four rows at k. -/
theorem gap_spec (ready : deposit.Ready) (live : short.Live) {r : Row} (hk : RowIs ready.batch.params r) (hs : r.sc1 ≤ 4096)
    {ch : Chal} (hc : IntsAre live.pick.c.val ch) (hch : ∀ k, |ch k| ≤ 1) (hcc : IntsAre live.pick.cc.val (times ch (conj ch)))
    {d : ℕ → Fp} (hd : Below P ready.batch.difference.val fun n : Fin 2816 => MoulinHelped.slot d (n / 256) (n % 256))
    {T Gm K Rd : ℕ → Fp} (hT : Wp live.guard.term.1.val 2788 T) (hg : Wp ready.gram.val 512 Gm) (hK : Wp ready.keys.1.val 4 K)
    (hR : Wp live.guard.random.1.val 1284 Rd) (v : field.Fp) (hv : FpOk v) :
    short.gap ready live v ⦃ g => F4Ok g ∧ let X (k : ℕ) : F4 := elem4 fun a => T (377 * a.val + k)
      f4Of g = ∑ k ∈ range 256, onCross ch k • X k + ∑ k ∈ range 128, onGram ch k • elem4 (fun a => Gm (128 * a.val + k)) + X 256 -
        fpOf v • elem4 (fun a => K a) + AdjoinRoot.root _ * (∑ j ∈ range 120 with Admitted r (fpOf v) j, X (257 + j) - elem4 (fun a => K a)) -
        elem4 (fun a => Rd a) ⦄ := by
  obtain ⟨att, ⟨⟨rp, rq⟩, ⟨tp, tq⟩⟩, pk, num, w⟩ := live
  obtain ⟨batch, signers, ⟨kp, kq⟩, gram, guards, dropped, set, named⟩ := ready
  dsimp only at *
  unfold short.gap
  simp only [secret_deref, bind_tc_ok, Std.lift]
  refine spec_bind (factors_on_spec statistic.Gram.Scaled hk hs hc hch hcc (sd := batch.difference.deref) (by rwa [Rust.deref_val])) fun fs hfs => ?_
  have wf := wp_of_below hfs
  refine spec_bind (admitted_spec hk (x := fpOf v) (by rw [fpOf, ZMod.val_natCast, Nat.mod_eq_of_lt hv])) fun cells hcl => ?_
  have lc : cells.val.length = 120 := by simp
  have hT' : Wp (alloc.vec.Vec.deref tp).val 2788 T := by rw [Rust.deref_val]; exact hT
  have wf' : Wp (alloc.vec.Vec.deref fs).val 3201 (fun i => if hi : i < 3201 then (if 3072 ≤ i ∧ i < 3200 then factor r ch d i * gramScale .Scaled r
      else factor r ch d i) else 0) := by rw [Rust.deref_val]; exact wf
  have v0 := value_at_spec ⟨batch, signers, (kp, kq), gram, guards, dropped, set, named⟩ hT' hg wf' 0#usize (by simp) (by simp)
  have v1 := value_at_spec ⟨batch, signers, (kp, kq), gram, guards, dropped, set, named⟩ hT' hg wf' 1#usize (by simp) (by simp)
  have v2 := value_at_spec ⟨batch, signers, (kp, kq), gram, guards, dropped, set, named⟩ hT' hg wf' 2#usize (by simp) (by simp)
  have v3 := value_at_spec ⟨batch, signers, (kp, kq), gram, guards, dropped, set, named⟩ hT' hg wf' 3#usize (by simp) (by simp)
  refine spec_bind v0 fun f0 ⟨g0, e0⟩ => spec_bind v1 fun f1 ⟨g1, e1⟩ => spec_bind v2 fun f2 ⟨g2, e2⟩ => spec_bind v3 fun f3 ⟨g3, e3⟩ => ?_
  have a0 := accepted_at_spec hT' cells.to_slice (by simp) 0#usize (by simp)
  have a1 := accepted_at_spec hT' cells.to_slice (by simp) 1#usize (by simp)
  have a2 := accepted_at_spec hT' cells.to_slice (by simp) 2#usize (by simp)
  have a3 := accepted_at_spec hT' cells.to_slice (by simp) 3#usize (by simp)
  refine spec_bind a0 fun b0 ⟨h0, k0⟩ => spec_bind a1 fun b1 ⟨h1, k1⟩ => spec_bind a2 fun b2 ⟨h2, k2⟩ => spec_bind a3 fun b3 ⟨h3, k3⟩ => ?_
  refine spec_bind (wp_read4 hK (alloc.vec.Vec.deref kp) (by rw [Rust.deref_val]) (by norm_num)) fun dl ⟨gd, ed⟩ => ?_
  refine spec_bind (f4_scale_spec dl v gd hv) fun sc ⟨gsc, esc⟩ => ?_
  refine spec_bind (f4_sub_spec _ sc (f4Ok_make g0 g1 g2 g3) gsc) fun f9 ⟨g9, e9⟩ => ?_
  refine spec_bind (f4_sub_spec _ dl (f4Ok_make h0 h1 h2 h3) gd) fun f10 ⟨g10, e10⟩ => ?_
  have z0 : F4Ok (Array.make 4#usize [field.Fp.ZERO, field.Fp.ONE, field.Fp.ZERO, field.Fp.ZERO]) :=
    f4Ok_make (by unfold FpOk field.Fp.ZERO; simp) (by unfold FpOk field.Fp.ONE; simp) (by unfold FpOk field.Fp.ZERO; simp) (by unfold FpOk field.Fp.ZERO; simp)
  refine spec_bind (f4_mul_spec _ f10 z0 g10) fun f11 ⟨g11, e11⟩ => ?_
  refine spec_bind (f4_add_spec f9 f11 g9 g11) fun f12 ⟨g12, e12⟩ => ?_
  refine spec_bind (wp_read4 hR (alloc.vec.Vec.deref rp) (by rw [Rust.deref_val]) (by norm_num)) fun mk ⟨gm, emk⟩ => ?_
  refine spec_mono (f4_sub_spec f12 mk g12 gm) fun g ⟨gg, eg⟩ => ⟨gg, ?_⟩
  have ez : f4Of (Array.make 4#usize [field.Fp.ZERO, field.Fp.ONE, field.Fp.ZERO, field.Fp.ZERO]) = AdjoinRoot.root _ := by
    rw [f4Of_make, ← root_eq]; congr 1; funext i; fin_cases i <;> simp [fpOf, field.Fp.ZERO, field.Fp.ONE]
  have F1 (k) (hk : k < 256) : (if hi : 2816 + k < 3201 then (if 3072 ≤ 2816 + k ∧ 2816 + k < 3200 then factor r ch d (2816 + k) * gramScale .Scaled r
      else factor r ch d (2816 + k)) else 0) = onCross ch k := by
    rw [dif_pos (by omega), if_neg (by omega), factor, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have F2 (k) (hk : k < 128) : (if hi : 3072 + k < 3201 then (if 3072 ≤ 3072 + k ∧ 3072 + k < 3200 then factor r ch d (3072 + k) * gramScale .Scaled r
      else factor r ch d (3072 + k)) else 0) = onGram ch k := by
    rw [dif_pos (by omega), if_pos (by omega), factor, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, gramScale, mul_one]
  have cellsOf (j) (hj : j ∈ range 120) : (cells.to_slice.val[j]! = true) = Admitted r (fpOf v) j := by
    have := hcl j (mem_range.1 hj); simp only [Array.val_to_slice] at this ⊢; exact propext this
  have row (a : ℕ) (f : field.Fp) (e : fpOf f = ∑ k ∈ range 256, (if hi : 2816 + k < 3201 then (if 3072 ≤ 2816 + k ∧ 2816 + k < 3200 then
      factor r ch d (2816 + k) * gramScale .Scaled r else factor r ch d (2816 + k)) else 0) * T (377 * a + k) +
      ∑ k ∈ range 128, (if hi : 3072 + k < 3201 then (if 3072 ≤ 3072 + k ∧ 3072 + k < 3200 then factor r ch d (3072 + k) * gramScale .Scaled r
      else factor r ch d (3072 + k)) else 0) * Gm (128 * a + k) + T (377 * a + 256)) :
      fpOf f = ∑ k ∈ range 256, onCross ch k * T (377 * a + k) + ∑ k ∈ range 128, onGram ch k * Gm (128 * a + k) + T (377 * a + 256) := by
    rw [e]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun k hk => ?_) (sum_congr rfl fun k hk => ?_)) rfl
    · rw [F1 k (mem_range.1 hk)]
    · rw [F2 k (mem_range.1 hk)]
  have val4 : f4Of (Array.make 4#usize [f0, f1, f2, f3]) = ∑ k ∈ range 256, onCross ch k • (elem4 fun a : Fin 4 => T (377 * a.val + k)) +
      ∑ k ∈ range 128, onGram ch k • elem4 (fun a : Fin 4 => Gm (128 * a.val + k)) + elem4 (fun a : Fin 4 => T (377 * a.val + 256)) := by
    rw [make4 f0 f1 f2 f3 (S := fun a : Fin 4 => ∑ k ∈ range 256, onCross ch k * T (377 * a.val + k) +
      ∑ k ∈ range 128, onGram ch k * Gm (128 * a.val + k) + T (377 * a.val + 256)) (row 0 f0 e0) (row 1 f1 e1) (row 2 f2 e2) (row 3 f3 e3),
      elem4_add, elem4_add, elem4_sum, elem4_sum]
  have accept (a : ℕ) (f : field.Fp) (e : fpOf f = ∑ j ∈ range 120 with cells.to_slice.val[j]! = true, T (377 * a + 257 + j)) :
      fpOf f = ∑ j ∈ range 120 with Admitted r (fpOf v) j, T (377 * a + (257 + j)) := by
    rw [e, filter_congr fun j hj => by rw [cellsOf j hj]]; simp only [add_assoc]
  have acc4 : f4Of (Array.make 4#usize [b0, b1, b2, b3]) = ∑ j ∈ range 120 with Admitted r (fpOf v) j, elem4 (fun a : Fin 4 => T (377 * a.val + (257 + j))) := by
    rw [make4 b0 b1 b2 b3 (S := fun a : Fin 4 => ∑ j ∈ range 120 with Admitted r (fpOf v) j, T (377 * a.val + (257 + j))) (accept 0 b0 k0) (accept 1 b1 k1)
      (accept 2 b2 k2) (accept 3 b3 k3), elem4_sum']
  rw [eg, e12, e9, e11, e10, esc, val4, acc4, ez, ed, emk]
end Refine.Helped
