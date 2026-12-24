import Aggregate.Circuit.Proof.Fidelity.Digest
import Aggregate.Circuit.Proof.Fidelity.Link
import Aggregate.Unregistered.Statement.Fidelity.LinkDefs
import Aggregate.Unregistered.Statement.Key.Link
open Aggregate.Circuit.Unregistered Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner.FrontProof

open Finset hiding toList sum
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Link.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

theorem v_eqPoint (n : ℕ) (bit word ps pj : List (Lc R)) :
    Spec X σ (eqEval X.O (bit ++ word) (ps ++ pj)) fun c => bit.length = 6 → ps.length = 6 → pj.length = n →
      Walk.val φ σ c = extension n
        (fun b w => eqv 6 (at' φ σ bit) b * eqv n (at' φ σ word) w) (at' φ σ ps) (at' φ σ pj) := by
  have := V.charP φ X
  refine (V.eqEval φ _ _).mono fun c _ h hb hs hj => ?_
  have hl : (bit ++ word).length = 6 + n := by rw [h.1, List.length_append, hs, hj]
  have e : extension n (fun b w => eqv 6 (at' φ σ bit) b * eqv n (at' φ σ word) w) (at' φ σ ps)
      (at' φ σ pj) = (∑ b ∈ range (2 ^ 6), eqv 6 (at' φ σ bit) b * eqv 6 (at' φ σ ps) b) *
        ∑ j ∈ range (2 ^ n), eqv n (at' φ σ word) j * eqv n (at' φ σ pj) j := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring
  rw [e, sum_eqv_eqv, sum_eqv_eqv, h.2, hl, eqPt, prod_range_add]
  congr 1
  · exact prod_congr rfl fun k hk => by
      have := mem_range.1 hk
      rw [V.vals_append, V.vals_append, if_pos (by omega), if_pos (by omega)]; rfl
  · exact prod_congr rfl fun k _ => by
      rw [V.vals_append, V.vals_append, if_neg (by omega), if_neg (by omega), hb, hs,
        Nat.add_sub_cancel_left]; rfl

def ee (a b : ℕ → E) (i j : ℕ) : E := 1 + a i + b j

def addr (e : ℕ → ℕ → E) (cw pj : ℕ → E) : E :=
  let o := fun i => cw i * pj i
  let z := fun i => e i i + cw i * pj i
  let top := o 8 * o 9 * (o 10 * o 11)
  let rho := e 0 0 * e 1 1 * e 2 2 * o 3 * (o 4 * o 5 * o 6) * (e 7 7 * (e 8 8 * e 9 9 * e 10 10 * e 11 11 + top)) * z 12
  let own := (e 0 0 * e 1 1 * e 2 2 * e 3 3 * e 4 4 * o 5 + e 0 0 * e 1 1 * o 2 * o 3 * o 4 * z 5) * o 6 *
    (e 7 7 * (e 8 8 * e 9 9 + cw 8 * pj 8 * (cw 9 * pj 9))) * (e 10 10 * e 11 11)
  let most := e 0 2 * e 1 3 * e 2 4 * (e 3 5 * e 4 6 + cw 3 * pj 5 * (cw 4 * pj 6))
  let at23 := cw 0 * pj 2 * (cw 1 * pj 3) * (cw 2 * pj 4) * (e 3 5 + cw 3 * pj 5) * (cw 4 * pj 6)
  let src := cw 5 * cw 6 * pj 8 * pj 9 * (most + at23) * (e 7 7 * (e 8 10 * e 9 11 + cw 8 * pj 10 * (cw 9 * pj 11))) *
    (e 10 0 * e 11 1)
  let mu := e 0 0 * e 1 1 * e 2 2 * z 3 * (o 4 * o 5 * o 6) * o 7 * top
  rho + o 12 * (own + src + mu)

theorem closed_eq (x : E) (cw ps pj : ℕ → E) : closedWeight x cw ps pj =
    (∏ k ∈ range 6, (1 + ps k * (1 + x ^ 2 ^ k))) * addr (ee cw pj) cw pj := rfl

theorem v_ones (n : ℕ) (a b : Pt R) :
    Spec X σ (ones X.O n a b) fun o => ∀ i < n, Walk.val φ σ (o i) = pv φ σ a i * pv φ σ b i :=
  (bindM (V.eachTab φ n _ (fun i => pv φ σ a i * pv φ σ b i) fun i _ => v_mul (φ := φ) (a i) (b i))
    fun o => pureM (ofList o)).mono fun _ _ ⟨_, h, e⟩ i hi => e ▸ h.2 i hi

theorem val_zero (h : σ (stmt 0) = 1) (a b ab : Lc R) :
    Walk.val φ σ (zero X.O a b ab) = 1 + Walk.val φ σ a + Walk.val φ σ b + Walk.val φ σ ab := by
  simp only [zero, val_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_one h]
  ring

theorem v_eqOn (n : ℕ) (a b : Pt R) : Spec X σ (eqOn X.O n a b) fun c =>
    Walk.val φ σ c = ((List.range n).map fun k => 1 + pv φ σ a k + pv φ σ b k).prod :=
  (V.eqEvalP φ n a b).mono fun _ _ h => by rw [h, prod_range_list]; rfl

theorem v_six (a b : Pt R) (o0 o1 : Lc R) : Spec X σ (six X.O a b o0 o1) fun c =>
    Walk.val φ σ c = ee (pv φ σ a) (pv φ σ b) 0 0 * (ee (pv φ σ a) (pv φ σ b) 1 1 * ee (pv φ σ a) (pv φ σ b) 2 2 +
      Walk.val φ σ o0 * Walk.val φ σ o1) := by
  refine (bindM (v_eqOn (φ := φ) 2 _ _) fun all => bindM (v_mul (φ := φ) o0 o1) fun top =>
    v_mul (φ := φ) _ (add X.O all top)).mono ?_
  rintro c h1 ⟨all, ha, top, ht, hc⟩
  have ha' : Walk.val φ σ all = ee (pv φ σ a) (pv φ σ b) 1 1 * (ee (pv φ σ a) (pv φ σ b) 2 2 * 1) := ha
  rw [hc, val_add, ha', ht, val_eq1 h1, mul_one]; rfl

theorem v_onRho (cw pj o : Pt R) (e3 top o46 : Lc R) : Spec X σ (onRho X.O cw pj o e3 top o46) fun c =>
    let e := ee (pv φ σ cw) (pv φ σ pj)
    Walk.val φ σ c = Walk.val φ σ e3 * Walk.val φ σ (o 3) * Walk.val φ σ o46 *
      (e 7 7 * (e 8 8 * e 9 9 * e 10 10 * e 11 11 + Walk.val φ σ top)) * (e 12 12 + Walk.val φ σ (o 12)) := by
  refine (bindM (v_eqOn (φ := φ) 4 _ _) fun all => bindM (v_mul (φ := φ) _ (add X.O all top)) fun blocks =>
    v_prod (φ := φ) [e3, o 3, o46, blocks, zero X.O (cw 12) (pj 12) (o 12)]).mono ?_
  rintro c h1 ⟨all, ha, blocks, hb, hc⟩ e
  have ha' : Walk.val φ σ all = e 8 8 * (e 9 9 * (e 10 10 * (e 11 11 * 1))) := ha
  have h7 : Walk.val φ σ (eq1 X.O (cw 7) (pj 7)) = e 7 7 := val_eq1 h1 _ _
  have hz : Walk.val φ σ (zero X.O (cw 12) (pj 12) (o 12)) = e 12 12 + Walk.val φ σ (o 12) := val_zero h1 _ _ _
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at hc
  rw [hc, hb, val_add, ha', h7, hz]
  clear_value e
  ring

theorem v_onOwn (cw pj o : Pt R) (e2 e3 : Lc R) : Spec X σ (onOwn X.O cw pj o e2 e3) fun c =>
    let e := ee (pv φ σ cw) (pv φ σ pj)
    Walk.val φ σ c = (Walk.val φ σ e3 * e 3 3 * e 4 4 * Walk.val φ σ (o 5) +
             Walk.val φ σ e2 * Walk.val φ σ (o 2) * Walk.val φ σ (o 3) * Walk.val φ σ (o 4) * (e 5 5 + Walk.val φ σ (o 5))) * Walk.val φ σ (o 6) *
      (e 7 7 * (e 8 8 * e 9 9 + Walk.val φ σ (o 8) * Walk.val φ σ (o 9))) * (e 10 10 * e 11 11) := by
  refine (bindM (v_prod (φ := φ) _) fun e5 => bindM (v_prod (φ := φ) _) fun low =>
    bindM (v_six (φ := φ) _ _ _ _) fun k => bindM (v_eqOn (φ := φ) 2 _ _) fun y =>
    v_prod (φ := φ) [add X.O e5 low, o 6, k, y]).mono ?_
  rintro c h1 ⟨e5, h5, low, hl, k, hk, y, hy, hc⟩ e
  have hk' : Walk.val φ σ k = e 7 7 * (e 8 8 * e 9 9 + Walk.val φ σ (o 8) * Walk.val φ σ (o 9)) := hk
  have hy' : Walk.val φ σ y = e 10 10 * (e 11 11 * 1) := hy
  have h3 : Walk.val φ σ (eq1 X.O (cw 3) (pj 3)) = e 3 3 := val_eq1 h1 _ _
  have h4 : Walk.val φ σ (eq1 X.O (cw 4) (pj 4)) = e 4 4 := val_eq1 h1 _ _
  have hz : Walk.val φ σ (zero X.O (cw 5) (pj 5) (o 5)) = e 5 5 + Walk.val φ σ (o 5) := val_zero h1 _ _ _
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at hc h5 hl
  rw [hc, val_add, h5, hl, hk', hy', h3, h4, hz]
  clear_value e
  ring

theorem v_onSource (cw pj : Pt R) : Spec X σ (onSource X.O cw pj) fun c =>
    let a := pv φ σ cw
    let b := pv φ σ pj
    let e := ee a b
    Walk.val φ σ c = a 5 * a 6 * b 8 * b 9 * (e 0 2 * e 1 3 * e 2 4 * (e 3 5 * e 4 6 + a 3 * b 5 * (a 4 * b 6)) +
             a 0 * b 2 * (a 1 * b 3) * (a 2 * b 4) * (e 3 5 + a 3 * b 5) * (a 4 * b 6)) *
      (e 7 7 * (e 8 10 * e 9 11 + a 8 * b 10 * (a 9 * b 11))) * (e 10 0 * e 11 1) := by
  refine (bindM (v_ones (φ := φ) 5 cw (frm 2 pj)) fun o => bindM (v_eqOn (φ := φ) 3 _ _) fun l3 =>
    bindM (v_eqOn (φ := φ) 2 _ _) fun h2 => bindM (v_mul (φ := φ) (o 3) (o 4)) fun from24 =>
    bindM (v_mul (φ := φ) l3 (add X.O h2 from24)) fun most => bindM (v_prod (φ := φ) _) fun at23 =>
    bindM (v_ones (φ := φ) 2 _ _) fun ko => bindM (v_six (φ := φ) _ _ (ko 0) (ko 1)) fun k =>
    bindM (v_eqOn (φ := φ) 2 _ _) fun y =>
    v_prod (φ := φ) [cw 5, cw 6, pj 8, pj 9, add X.O most at23, k, y]).mono ?_
  rintro c h1 ⟨o, ho, l3, g3, h2, g2, from24, g24, most, gm, at23, ga, ko, gko, k, gk, y, gy, hc⟩ a b e
  have o0 : Walk.val φ σ (o 0) = a 0 * b 2 := ho 0 (by norm_num)
  have o1 : Walk.val φ σ (o 1) = a 1 * b 3 := ho 1 (by norm_num)
  have o2 : Walk.val φ σ (o 2) = a 2 * b 4 := ho 2 (by norm_num)
  have o3 : Walk.val φ σ (o 3) = a 3 * b 5 := ho 3 (by norm_num)
  have o4 : Walk.val φ σ (o 4) = a 4 * b 6 := ho 4 (by norm_num)
  have k0 : Walk.val φ σ (ko 0) = a 8 * b 10 := gko 0 (by norm_num)
  have k1 : Walk.val φ σ (ko 1) = a 9 * b 11 := gko 1 (by norm_num)
  have g3' : Walk.val φ σ l3 = e 0 2 * (e 1 3 * (e 2 4 * 1)) := g3
  have g2' : Walk.val φ σ h2 = e 3 5 * (e 4 6 * 1) := g2
  have gk' : Walk.val φ σ k = e 7 7 * (e 8 10 * e 9 11 + Walk.val φ σ (ko 0) * Walk.val φ σ (ko 1)) := gk
  have gy' : Walk.val φ σ y = e 10 0 * (e 11 1 * 1) := gy
  have hz : Walk.val φ σ (zero X.O (cw 3) (frm 2 pj 3) (o 3)) = e 3 5 + Walk.val φ σ (o 3) := val_zero h1 _ _ _
  have hc' : Walk.val φ σ c = a 5 * (a 6 * (b 8 * (b 9 * (Walk.val φ σ (add X.O most at23) * (Walk.val φ σ k * (Walk.val φ σ y * 1)))))) := hc
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at ga
  rw [hc', val_add, gm, val_add, ga, g24, hz, gk', gy', g3', g2', o0, o1, o2, o3, o4, k0, k1]
  clear_value e a b
  ring

theorem v_byAddress (cw pj : Pt R) : Spec X σ (byAddress X.O cw pj) fun c =>
    Walk.val φ σ c = addr (ee (pv φ σ cw) (pv φ σ pj)) (pv φ σ cw) (pv φ σ pj) := by
  refine (bindM (v_ones (φ := φ) 13 cw pj) fun o => bindM (v_eqOn (φ := φ) 2 cw pj) fun e2 =>
    bindM (v_mul (φ := φ) e2 _) fun e3 => bindM (v_prod (φ := φ) _) fun o78 => bindM (v_prod (φ := φ) _) fun o11 =>
    bindM (v_mul (φ := φ) o78 o11) fun top => bindM (v_prod (φ := φ) _) fun o46 =>
    bindM (v_onRho (φ := φ) cw pj o e3 top o46) fun rho => bindM (v_onOwn (φ := φ) cw pj o e2 e3) fun own =>
    bindM (v_onSource (φ := φ) cw pj) fun src => bindM (v_prod (φ := φ) _) fun mu =>
    bindM (v_mul (φ := φ) (o 12) (sum X.O [own, src, mu])) fun lane => pureM (add X.O rho lane)).mono ?_
  rintro - h1 ⟨o, ho, e2, g2, e3, g3, o78, g78, o11, g11, top, gt, o46, g46, rho, gr, own, go, src, gs, mu, gm,
    lane, gl, rfl⟩
  have g2' : Walk.val φ σ e2 = ee (pv φ σ cw) (pv φ σ pj) 0 0 * (ee (pv φ σ cw) (pv φ σ pj) 1 1 * 1) := g2
  have h2 : Walk.val φ σ (eq1 X.O (cw 2) (pj 2)) = ee (pv φ σ cw) (pv φ σ pj) 2 2 := val_eq1 h1 _ _
  have hz : Walk.val φ σ (zero X.O (cw 3) (pj 3) (o 3)) = ee (pv φ σ cw) (pv φ σ pj) 3 3 + Walk.val φ σ (o 3) :=
    val_zero h1 _ _ _
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, val_sum, List.sum_cons, List.sum_nil]
    at g78 g11 g46 gm gl gr go gs
  rw [val_add, gl, gr, go, gs, gm, hz, gt, g3, g46, g78, g11, h2, g2']
  simp (disch := norm_num) only [ho, addr]
  generalize ee (pv φ σ cw) (pv φ σ pj) = e
  ring

theorem v_weight {lb : R → ℕ → R} (L : Laws X lb) (hS : Shifts X) (cw ps pj : List (Lc R)) :
    Spec X σ (weight X.O cw ps pj) fun c => Walk.val φ σ c =
      closedWeight (algebraMap K E (X.wd 2)) (at' φ σ cw) (at' φ σ ps) (at' φ σ pj) := by
  refine (spec_need _).bind fun _ => (v_byAddress (φ := φ) (ofList cw) (ofList pj)).bind fun w =>
    (V.prodList φ _).mono fun c h1 hc hw _ => ?_
  rw [closed_eq, hc, List.map_append, List.prod_append, List.map_map, prod_range_list]
  congr 1
  · refine prod_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    have hlt : 2 ^ k < 64 := by interval_cases k <;> norm_num
    rw [Function.comp, V.val_add, V.val_one φ h1, V.val_scale_ck,
      L.wdXor 1 (by norm_num) _ (Nat.pow_lt_pow_right (by norm_num) hlt), X.one, wd_pow hS _ hlt,
      map_add, map_one, map_pow]
    rfl
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact hw

theorem keep_weight (p : Point R) (ps pj : List (Lc R)) : Spec X σ (Link.weight X.O p ps pj) fun _ => True :=
  (spec_need _).bind fun _ => (spec_eqFirst _ _).bind fun _ => (spec_eqEval _ _).bind fun _ =>
    (spec_dot _ _).bind fun _ => (spec_prod _).mono fun _ _ _ _ _ _ _ => trivial

variable [Algebra (ZMod 2) K] {β : Module.Basis (Fin 64) (ZMod 2) K}

theorem v_clearWeight {lb : R → ℕ → R} (L : Laws X lb) (hS : Shifts X)
    (hβ : ∀ b : Fin 64, β b = X.wd (2 ^ (b : ℕ))) (p : Point R) (ps pj : List (Lc R)) (hj : pj.length = 13) :
    Spec X σ (clearWeight X.O p ps pj) fun c => ∀ n u (Z : Decode.InnerStmt), PointAt φ σ n u p →
      Walk.val φ σ c = (∏ i ∈ Ico 8 12, at' φ σ pj i) * extension 9 (linkAt β Z u).wt (at' φ σ ps)
        fun k => if k < 8 then at' φ σ pj k else at' φ σ pj 12 := by
  have hl : (pj.take 8 ++ pj.drop 12).length = 9 := by simp [hj]
  have h := evalOne (φ := φ) (σ := σ) L hS hβ p [] ps _ hl
  rw [Link.linkEval, if_neg (by omega)] at h
  refine h.bind fun w => (V.prodList φ _).mono fun c _ hc hw n u Z hp => ?_
  rw [hc, List.map_append, List.prod_append, V.prod_vals, length_cut _ _ _ (by omega), prod_Ico_eq_prod_range]
  congr 1
  · exact prod_congr rfl fun k hk => by rw [vals_cut, if_pos (mem_range.1 hk)]; rfl
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hw n u Z hp]
    refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
    refine congrArg (fun f : ℕ → E => _ * f j * _) (eqv_ag fun k hk => ?_)
    rw [at'_eq, V.vals_append, List.length_take, show min 8 pj.length = 8 by omega, V.vals_take, V.vals_drop]
    split_ifs
    · rfl
    · rw [show 12 + (k - 8) = 12 by omega]; rfl

end Aggregate.Iop.Fidelity.Link.Any
