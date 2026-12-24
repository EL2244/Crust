import Refine.Serac.Proof.Deposits.Both
import Refine.Serac.Proof.Tests
import MoulinCores.Proof.Fit
/-! # The number T(c) -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.Mldsa (rq centre1 norm1)
open Common.Negacyclic (mul conj)
open _root_.MoulinCores (gain cross)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

theorem dot_ofFn {R : Type} [CommRing R] {n : ℕ} (a b : Fin n → R) : dot (List.ofFn a) (List.ofFn b) = ∑ i, a i * b i := by
  rw [dot, ← List.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp) fun i _ _ => by simp)
theorem half_sum (g : ℤ) (h : Fin 256 → ℤ) : ∑ i : Fin 128, (if i.val = 0 then 1 else 2) * g * h (i.castLE (by omega)) =
    g * (h 0 + 2 * ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, h k) := by
  have e : ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, h k = ∑ i : Fin 127, h (i.succ.castLE (by omega)) := by
    refine (Finset.sum_bij (fun (i : Fin 127) _ => i.succ.castLE (by omega)) (fun i _ => ?_) (fun i _ j _ e => ?_) (fun k hk => ?_) fun _ _ => rfl).symm
    · simp
    · exact Fin.ext (by simpa using congrArg Fin.val e)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
  rw [e, Fin.sum_univ_succ, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun i _ => by simp; ring
theorem folded_holds : Folded := fun k s n c => by
  have e := half_sum (gain k) fun i => mul c (conj c) i * cross s s i
  rw [← Common.Negacyclic.dot_self_conj (Common.Negacyclic.conj_mul_conj c) (MoulinCores.conj_cross s)] at e
  refine congrArg (ZMod.val (n := wideP)) ?_
  rw [statistic, onU, onGamma, dot_ofFn, dot_ofFn, MoulinCores.statistic]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun i _ => congrArg _ (ZMod.natCast_zmod_val (n := wideP) (n.product i))
  · have := congrArg (Int.cast : ℤ → Fp) e
    push_cast at this ⊢
    refine Eq.trans (Finset.sum_congr rfl fun i _ => by ring) this

theorem residue_spec (x : I64) : answer.residue x ⦃ r => IsP r (x.val : Fp) ⦄ := by
  unfold answer.residue
  refine spec_bind SeedEngine.Proof.primeP_spec fun p hp => ?_
  have hP := wideP_eq
  have e : (UScalar.hcast .I64 p).val = wideP := by rw [UScalar.hcast_val_eq, hp, wideP_eq]; rfl
  have h1 := Int.emod_nonneg x.val (show (wideP : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x.val (show (0 : ℤ) < wideP by omega)
  simp only [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun r : I64 => r.val = x.val % wideP) ?_ fun r hr => (spec_ok _).2 ?_
  · rw [core.num.I64.rem_euclid, if_neg (by omega), e]
    have e := IScalar.tryMkOpt_eq .I64 (x.val % wideP)
    unfold IScalar.tryMk
    cases o : IScalar.tryMkOpt .I64 (x.val % wideP) with
    | some r => rw [o] at e; exact (spec_ok _).2 e.1
    | none => rw [o] at e; exact absurd (by simp only [IScalar.inBounds, IScalarTy.I64_numBits_eq]; omega) e
  have r2 : ((IScalar.hcast .U64 r).val : ℤ) = r.val := by rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
  exact ⟨by omega, by rw [resP, ← Int.cast_natCast, r2, hr, ZMod.intCast_mod]⟩
/-- The words hold the first k of these residues. -/
def Upto (y : ℕ → Fp) (k : ℕ) (v : alloc.vec.Vec U64) : Prop := RedP v.val ∧ resPs v.val = (List.range k).map y
theorem Upto.push {y k v} (h : Upto y k v) {a : U64} (ha : IsP a (y k)) (hk : k < 2 ^ 16) :
    alloc.vec.Vec.push v a ⦃ Upto y (k + 1) ⦄ := by
  have l : v.val.length = k := by simpa [resPs] using congrArg List.length h.2
  step as ⟨w, hw⟩
  refine ⟨fun x hx => ?_, by rw [hw, List.range_succ, List.map_append, ← h.2, resPs, List.map_append]; simp [ha.2, resPs]⟩
  rw [hw, List.mem_append, List.mem_singleton] at hx
  exact hx.elim (h.1 x) (· ▸ ha.1)
theorem newStatistic_spec (_ : Words64) {p} (L : view.Limits) (c : Mldsa.Poly) (hp : Row p) (hL : IsLimits L p) (hc : Mldsa.Red c)
    (hn : norm1 (centre1 (rq c)) ≤ 1) : answer.Statistic.new L c ⦃ t => IsStatistic t p.scale.val (chal (rq c)) ⦄ := by
  have hs := hp.sizes.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold answer.Statistic.new rule.GAMMA view.Limits.holds
  rw [hL.profile]
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  have h1 : i1.val = p.scale.val := by rw [h1, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
  refine spec_bind (U64.div_spec (x := i) (y := i1) (by omega)) fun i2 h2 => ?_
  refine spec_bind (NunatakCores.Proof.Sign.shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [bind_tc_ok, lift]
  have h2 : i2.val = gain p.scale.val := by rw [h2, hi, h1]; rfl
  have big : gain p.scale.val < 2 ^ 16 := by rcases hs with e | e <;> rw [e] <;> decide
  have one : (UScalar.cast_fromBool .U64 true).val = 1 := by simp
  refine spec_bind (U64.mul_spec (x := i2) (by rw [one, h2]; scalar_tac)) fun g hg => ?_
  have hg : g.val = gain p.scale.val := by rw [hg, h2, one, mul_one]
  refine spec_bind (Mldsa.centred_spec c hc) fun a ha => ?_
  have ea : coeffs a = chal (rq c) := funext fun i => by rw [chal, ← ha]; exact (Mldsa.si_getElem a i i.isLt).symm
  have small (i : Fin 256) : |chal (rq c) i| ≤ 1 := by
    have := (Mldsa.norm1_le ..).1 hn i
    rw [chal, Int.abs_eq_natAbs]; exact_mod_cast this
  refine spec_bind (correlation_one _ a (by simp) fun i => ea ▸ (small i).trans (by norm_num)) fun sq hsq => ?_
  rw [ea] at hsq
  unfold answer.Statistic.new_loop0 answer.Statistic.new_loop1
  refine spec_bind (index_loop _ (Upto fun j => ((a.val[j]!).val : Fp)) (Upto (fun j => ((a.val[j]!).val : Fp)) 256) _ _ _ (by simp)
    ⟨by simp [RedP], by simp [resPs]⟩ ?_ ?_) fun v hv => ?_
  · intro j it it' v hj e h
    have hj : j.val < 256 := hj
    simp only [answer.Statistic.new_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (Residue.at_spec a j hj) fun x ex => spec_bind (residue_spec _) fun r hr => ?_
    have : (IScalar.cast .I64 x).val = (a.val[j.val]!).val := by rw [← ex]; scalar_tac
    exact spec_bind (h.push (this ▸ hr) (by omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
  · intro it it' v e h
    simp only [answer.Statistic.new_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  let y (j : ℕ) : Fp := ((if j = 0 then 1 else 2) * gain p.scale.val * (sq.val[j]!).val : ℤ)
  refine spec_bind (index_loop _ (Upto y) (Upto y 128) _ _ _ (by simp) ⟨by simp [RedP], by simp [resPs]⟩ ?_ ?_) fun u hu => ?_
  · intro j it it' v hj e h
    rw [gamma_val] at hj
    simp only [answer.Statistic.new_loop1.body, e, bind_tc_ok]
    refine spec_bind (Residue.at_spec sq j hj) fun x ex => spec_bind (residue_spec _) fun r hr => ?_
    have hP := wideP_eq
    split
    · rename_i z
      have z : j.val = 0 := congrArg UScalar.val z
      refine spec_bind (mulP r g hr (isP_of_val hg (by omega))) fun m hm => ?_
      exact spec_bind (h.push (by simp only [y, if_pos z, ← ex]; push_cast; simpa [mul_comm] using hm) (by omega))
        fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
    · rename_i z
      have z : j.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e)
      step as ⟨g2, hg2⟩
      refine spec_bind (mulP r g2 hr (isP_of_val (hg2.trans (by rw [hg])) (by omega))) fun m hm => ?_
      exact spec_bind (h.push (by simp only [y, if_neg z, ← ex]; push_cast at hm ⊢; simpa [mul_comm] using hm) (by omega))
        fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
  · intro it it' v e h
    simp only [answer.Statistic.new_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, gamma_val ▸ h⟩
  refine (spec_ok _).2 ⟨hv.1, hv.2.trans ?_, hu.1, hu.2.trans ?_⟩
  · rw [onU, ← ea]
    exact List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn]) fun i _ _ => by
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, coeffs]
  · rw [onGamma]
    refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn]) fun i h1 _ => ?_
    have hi : i < 128 := by simpa only [List.length_map, List.length_range] using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, y, hsq ⟨i, by omega⟩ hi]
    rfl
theorem dot_sum {R : Type} [CommRing R] [Inhabited R] {a b : List R} {n : ℕ} (h : min a.length b.length = n) :
    dot a b = ∑ i ∈ Finset.range n, a[i]! * b[i]! := by
  have : List.zipWith (· * ·) a b = (List.range n).map fun i => a[i]! * b[i]! := List.ext_getElem (by simpa using h) fun i h1 _ => by
    simp only [List.length_zipWith] at h1
    rw [List.getElem_zipWith, List.getElem_map, List.getElem_range, getElem!_pos a i (by omega), getElem!_pos b i (by omega)]
  rw [dot, this]; rfl
theorem resPs_get (l : List U64) {i : ℕ} (h : i < l.length) : (resPs l)[i]! = resP l[i]! := by simp [resPs, h]
theorem _root_.Refine.Serac.IsStatistic.lengths {t k c} (h : IsStatistic t k c) : t.c.val.length = 256 ∧ t.gamma.val.length = 128 :=
  ⟨(List.length_map _).symm.trans ((congrArg List.length h.2.1).trans List.length_ofFn),
    (List.length_map _).symm.trans ((congrArg List.length h.2.2.2).trans List.length_ofFn)⟩
/-- The sum s of at most n products is y. -/
def Piled (n : ℕ) (y : Fp) (s : U128) : Prop := s.val ≤ n * 2 ^ 98 ∧ (s.val : Fp) = y
theorem Piled.add {n y s} (h : Piled n y s) (hn : n < 1024) {a b : U64} (ha : a.val < wideP) (hb : b.val < wideP) : Piled (n + 1) (y + resP a * resP b)
    (core.num.U128.wrapping_add s (core.num.U128.wrapping_mul (UScalar.cast .U128 a) (UScalar.cast .U128 b))) := by
  have := mul_lt_P ha hb
  have := h.1
  rw [Piled, add_mul_wide s a b (by omega)]
  exact ⟨by omega, by push_cast; rw [h.2]; rfl⟩
theorem on_spec (_ : Words64) {k c} (t : answer.Statistic) (u Γ : Slice U64) (ht : IsStatistic t k c) (lu : u.val.length = 256) (hu : RedP u.val)
    (lΓ : Γ.val.length = 128) (hΓ : RedP Γ.val) : answer.Statistic.on t u Γ ⦃ r => IsP r (statistic k c (resPs u.val) (resPs Γ.val)) ⦄ := by
  obtain ⟨l1, l2⟩ := ht.lengths
  unfold answer.Statistic.on answer.Statistic.on_loop0 answer.Statistic.on_loop1
  let x (n : ℕ) : Fp := ∑ i ∈ Finset.range n, resP t.c.val[i]! * resP u.val[i]!
  let y (n : ℕ) : Fp := ∑ i ∈ Finset.range n, resP t.gamma.val[i]! * resP Γ.val[i]!
  refine spec_bind (index_loop _ (fun n s => Piled n (x n) s) (fun r => r.1 = t ∧ Piled 256 (x 256) r.2) _ _ _ (by simp)
    ⟨by simp, by simp [x]⟩ ?_ ?_) ?_
  · intro i it it' s hi e h
    have hi : i.val < 256 := hi
    simp only [answer.Statistic.on_loop0.body, e, bind_tc_ok, lift]
    step as ⟨a, ea⟩
    refine spec_bind (Residue.slice_at_spec u i (by omega)) fun b eb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← getElem!_pos t.c.val i.val (by omega)] at ea
    simp only [x, Finset.sum_range_succ, ← ea, ← eb]
    exact h.add (by omega) (ea ▸ redP_get ht.1 _) (eb ▸ redP_get hu _)
  · intro it it' s e h
    simp only [answer.Statistic.on_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
  rintro ⟨t', s⟩ ⟨et, hs⟩
  obtain rfl : t = t' := et.symm
  refine spec_bind (index_loop _ (fun n s => Piled (256 + n) (x 256 + y n) s) (Piled (256 + 128) (x 256 + y 128)) _ _ _ (by simp)
    (by simpa [y] using hs) ?_ ?_) fun s hs => ?_
  · intro i it it' s hi e h
    rw [gamma_val] at hi
    simp only [answer.Statistic.on_loop1.body, e, bind_tc_ok, lift]
    step as ⟨a, ea⟩
    refine spec_bind (Residue.slice_at_spec Γ i (by omega)) fun b eb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← getElem!_pos t.gamma.val i.val (by omega)] at ea
    simp only [y, Finset.sum_range_succ, ← ea, ← eb, ← add_assoc]
    exact h.add (by omega) (ea ▸ redP_get ht.2.2.1 _) (eb ▸ redP_get hΓ _)
  · intro it it' s e h
    simp only [answer.Statistic.on_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, gamma_val ▸ h⟩
  refine spec_mono (reduceP s (by have := hs.1; omega)) fun r hr => ?_
  rw [statistic, ← ht.2.1, ← ht.2.2.2, dot_sum (n := 256) (by simp only [resPs, List.length_map]; omega),
    dot_sum (n := 128) (by simp only [resPs, List.length_map]; omega),
    Finset.sum_congr rfl fun i hi => by rw [resPs_get _ (l1 ▸ Finset.mem_range.1 hi), resPs_get _ (lu ▸ Finset.mem_range.1 hi)],
    Finset.sum_congr (s₁ := Finset.range 128) rfl fun i hi => by
      rw [resPs_get _ (l2 ▸ Finset.mem_range.1 hi), resPs_get _ (lΓ ▸ Finset.mem_range.1 hi)]]
  exact hs.2 ▸ hr
theorem weigh_spec (W : Words64) {k c n} (t : answer.Statistic) (D : U64) (pool kit nonce : deposits.Both) (ht : IsStatistic t k c)
    (hD : D.val < wideP) (h1 : Sized pool (129, 1)) (h2 : Sized kit (1 + n, 63 + n)) (h3 : Sized nonce (256, 0)) :
    answer.Statistic.weigh t D pool kit nonce ⦃ r => RedP r.1.val ∧ twin r = weigh k c D.val (both pool) (both kit) (both nonce) ⦄ := by
  obtain ⟨l1, l2⟩ := ht.lengths
  have ⟨a1, b1, _⟩ := h1; have ⟨a2, b2, _⟩ := h2; have ⟨a3, _, _⟩ := h3
  have hγ := gamma_val
  dsimp only at a1 b1 a2 b2 a3
  unfold answer.Statistic.weigh answer.Statistic.weigh_loop0 answer.Statistic.weigh_loop1 answer.Statistic.weigh_loop2
  step as ⟨s, es⟩
  step as ⟨s1, es1⟩
  rw [← getElem!_pos kit.p.val _ (by omega)] at es
  rw [← getElem!_pos pool.p.val _ (by omega), hγ] at es1
  refine spec_bind (scaleSix s1 D (es1 ▸ h1.atP (by simp)) (isP_of_val rfl hD)) fun s2 hs2 => ?_
  refine spec_bind (minusSix s s2 (es ▸ h2.atP (i := 0) (by simp)) hs2) fun x0 hx0 => ?_
  refine spec_bind (verdict_spec W D) fun v hv => ?_
  simp only [lift, bind_tc_ok]
  let z := (both kit).p[0]! - (both pool).p[128]! * inSix (D.val : Fp)
  let x (m : ℕ) : Six := ∑ i ∈ Finset.range m, (both nonce).p[i]! * inSix (resP t.c.val[i]!)
  let y (m : ℕ) : Six := ∑ i ∈ Finset.range m, (both pool).p[i]! * inSix (resP t.gamma.val[i]!)
  refine spec_bind (index_loop _ (fun m s => IsSix s (z + x m)) (fun r => r.1 = t ∧ IsSix r.2 (z + x 256)) _ _ _ (by simp)
    ((add_zero z).symm ▸ hx0 : IsSix x0 (z + x 0)) ?_ ?_) ?_
  · intro i it it' s hi e h
    have hi : i.val < 256 := hi
    simp only [answer.Statistic.weigh_loop0.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    rw [← getElem!_pos nonce.p.val _ (by omega)] at ea
    rw [← getElem!_pos t.c.val _ (by omega)] at eb
    refine spec_bind (scaleSix a b (ea ▸ h3.atP hi) (isP_self (eb ▸ redP_get ht.1 _))) fun w hw => ?_
    refine spec_bind (plusSix s w h hw) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa only [x, Finset.sum_range_succ, ← eb, add_assoc] using hr
  · intro it it' s e h
    simp only [answer.Statistic.weigh_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
  rintro ⟨t', x1⟩ ⟨et, hx1⟩
  obtain rfl : t = t' := et.symm
  refine spec_bind (index_loop _ (fun m s => IsSix s (z + x 256 + y m)) (IsSix · (z + x 256 + y 128)) _ _ _ (by simp)
    (by simpa [y] using hx1) ?_ ?_) fun x2 hx2 => ?_
  · intro i it it' s hi e h
    simp only [answer.Statistic.weigh_loop1.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    rw [← getElem!_pos pool.p.val _ (by omega)] at ea
    rw [← getElem!_pos t.gamma.val _ (by omega)] at eb
    refine spec_bind (scaleSix a b (ea ▸ h1.atP (show i.val < 129 by omega)) (isP_self (eb ▸ redP_get ht.2.2.1 _))) fun w hw => ?_
    refine spec_bind (plusSix s w h hw) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa only [y, Finset.sum_range_succ, ← eb, add_assoc] using hr
  · intro it it' s e h
    simp only [answer.Statistic.weigh_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hγ ▸ h⟩
  let g (m : ℕ) : K := ∑ a ∈ Finset.range m with (verdict D.val ^^^ 1).testBit a, ((both pool).k[0]! :: (both kit).k)[a]!
  refine spec_bind (index_loop _ (fun m s => elK s = g m) (elK · = g 64) _ _ _ (by simp) (by simp [g]) ?_ ?_) fun r hr => ?_
  · intro a it it' s ha e h
    have ha : a.val < 64 := ha
    simp only [answer.Statistic.weigh_loop2.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    have bit : (u &&& 1#u64) = 1#u64 ↔ (verdict D.val ^^^ 1).testBit a.val := by
      rw [UScalar.eq_equiv, UScalar.val_and, hu, UScalar.val_xor, hv]; exact shr_and_one
    split
    · rename_i one
      refine spec_bind (Pₘ := fun o => elK o = ((both pool).k[0]! :: (both kit).k)[a.val]!) ?_ fun o ho => ?_
      · split
        · have : a.val = 0 := by scalar_tac
          step as ⟨o, ho⟩
          rw [this, List.getElem!_cons_zero, ← h1.atK (by simp), ho, getElem!_pos pool.k.val _ (by omega)]
        · have : a.val ≠ 0 := by scalar_tac
          step as ⟨j, hj⟩
          step as ⟨o, ho⟩
          rw [show a.val = j.val + 1 by omega, List.getElem!_cons_succ, ← h2.atK (show j.val < 63 + n by omega), ho,
            getElem!_pos kit.k.val _ (by omega)]
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by simp only [g, Finset.sum_filter, Finset.sum_range_succ, if_pos (bit.1 one)] at h ⊢; rw [hw, h, ho]⟩
    · rename_i one
      exact (spec_ok _).2 ⟨_, rfl, by simp only [g, Finset.sum_filter, Finset.sum_range_succ, if_neg (mt bit.2 one), add_zero] at h ⊢; exact h⟩
  · intro it it' s e h
    simp only [answer.Statistic.weigh_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine (spec_ok _).2 ⟨hx2.1, Prod.ext (hx2.2.trans ?_) hr⟩
  have get (l : List U64) {i : ℕ} (h : i < l.length) : ((resPs l).map inSix)[i]! = inSix (resP l[i]!) := by simp [resPs, h]
  rw [weigh, ← ht.2.1, ← ht.2.2.2, dot_sum (n := 256) (by simp only [resPs, List.length_map, h3.lengths.1]; omega),
    dot_sum (n := 128) (by simp only [resPs, List.length_map, h1.lengths.1]; omega),
    Finset.sum_congr rfl fun i hi => by rw [get _ (l1 ▸ Finset.mem_range.1 hi)],
    Finset.sum_congr (s₁ := Finset.range 128) rfl fun i hi => by rw [get _ (l2 ▸ Finset.mem_range.1 hi)]]
theorem statistics_holds : Statistics := fun W L _ hp hL =>
  ⟨fun c hc hn => newStatistic_spec W L c hp hL hc hn, fun t _ u Γ ht lu hu lΓ hΓ => on_spec W t u Γ ht lu hu lΓ hΓ⟩

end Refine.Serac.Proof
