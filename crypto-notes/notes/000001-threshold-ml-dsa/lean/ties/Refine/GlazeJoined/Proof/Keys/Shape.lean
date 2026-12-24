import Refine.GlazeJoined.Proof.Keys.Steps
import Refine.Glaze.Proof.Listed.Rows
import Refine.Glaze.Proof.Listed.Check
/-! # key::shape on a rest that passed the check in integers, for numbers in wider ranges than those of Glaze -/
noncomputable section
namespace Refine.Glaze.Play.Steps
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (par)
open _root_.Glaze _root_.Glaze.Proof _root_.Glaze.Game.Fixed.Newton
open _root_.Glaze.Game (Starts)
open Nonce (Wide wideOf fraction restOf get_fin)
open GlazeJoined (Start Answers newton Shapes)
open Listed

/-- What shape needs of the numbers, with I for the inverse of the scale. -/
def Roomy (ρ : Listed.Row) (I : ℤ) : Prop := ρ.In ∧ (0 < I ∧ I ≤ 2 ^ 108 ∧ |ρ.scale * I - 2 ^ 190| * 2 ^ 10 ≤ 2 ^ 64 * I) ∧
  (1252 ^ 2 * ρ.v₁.1 ≤ 10 ^ 8 * (32 * ρ.smooth ^ 2 * ρ.v₁.2) ∨ 1252 ^ 2 * ρ.v₂.1 ≤ 10 ^ 8 * (1200 ^ 2 * ρ.v₂.2)) ∧ 2 * ρ.half * 10 ^ 4 ≤ 6 * 2 ^ 64 * ρ.tau ∧
  (∀ v ∈ [ρ.v₁, ρ.v₀, ρ.v₂], 5 * v.1 ≤ 2 ^ 35 * v.2) ∧
  Gauss.Fits (ρ.v₁.1.toNat, ρ.v₁.2.toNat) (ρ.v₂.1.toNat, ρ.v₂.2.toNat) ρ.l ρ.k ∧ Gauss.FitsPlanes (ρ.v₀.1.toNat, ρ.v₀.2.toNat) 1
instance (ρ I) : Decidable (Roomy ρ I) := by unfold Roomy; infer_instance

/-- A pass gives K1, and kappa covers the load at each root. -/
theorem covers {ρ : Listed.Row} {x D κ g} {S : ℝ} (h : ρ.In) (hD : 0 < D) (e : check ρ x D = .ok (κ, g)) (hS : |ρ.scale / 2 ^ 64 - S| ≤ 1 / 2 ^ 10) :
    let M := model ρ x D κ S
    KeyCheck.K1 κ ∧ K4 ρ ((gamma ρ x D)[·]!) ∧ SelfAdjoint M.kappa ∧ M.reserve ≤ 1 / 8 ∧
      ∀ j, (2 : ℝ)⁻¹ ^ 10 ≤ (value M.kappa j).re ∧ M.load j / (1 - M.reserve) ≤ (value M.kappa j).re ^ 2 := by
  intro M
  simp only [check] at e
  split_ifs at e with k4 k0 k3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
  have g0 := (abs_nonneg _).trans (gamma_le (x := x) h hD 0 (by norm_num))
  have w := weight_le h g0 k4
  obtain ⟨w0, w1, w2⟩ := reserve_real (x := x) (D := D) (κ := kappa ρ ((gamma ρ x D)[·]!)) (S := S) h
  have adj : SelfAdjoint M.kappa := KeyCheck.adjoint_of _ S
  have main (j) : (2 : ℝ)⁻¹ ^ 10 ≤ (value M.kappa j).re ∧ √(M.load j * (1 / (1 - M.reserve))) ≤ (value M.kappa j).re := by
    obtain ⟨z, hz, both⟩ := at_root j
    have a := both (exact_adjoint (x := x) (D := D) h)
    rw [value_exact (κ := kappa ρ ((gamma ρ x D)[·]!)) (S := S) h, Complex.ofReal_re] at a
    have b := (abs_le.1 (atRoot_near ((gamma ρ x D)[·]!) (fun t => 2 ^ 64 * co (exact ρ x D) t) 3 (gamma_near h hD) z)).1
    simp only [mul_assoc (2 ^ 64 : ℝ), ← mul_sum] at b
    rw [mul_left_comm 2 (2 ^ 64 : ℝ), ← mul_add, ← a] at b
    have w' : (weight ((gamma ρ x D)[·]!) : ℝ) ≤ 2 ^ 58 := by exact_mod_cast w
    obtain ⟨S0, t1, t2⟩ := target_ge h w hS z (L := M.load j) (sum_nonneg fun _ _ => by positivity)
      (by norm_num at b w' ⊢; linarith) w2
    have c := (abs_le.1 (atRoot_near (Listed.lifted ρ ((gamma ρ x D)[·]!)) (fun t => S * co M.kappa t) 0 (fun t ht => by
      rw [show co M.kappa t = M.kappa ⟨t, by omega⟩ from co_val _ ⟨t, _⟩, ← kappa_get t ht]
      show |_ - S * (_ / S)| ≤ 0
      rw [mul_div_cancel₀ _ S0.ne', get_fin, sub_self, abs_zero]) z)).2
    simp only [mul_assoc S, ← mul_sum] at c
    rw [mul_left_comm 2 S, ← mul_add, ← both adj] at c
    have d : (2 ^ 16 * target ρ ((gamma ρ x D)[·]!) z + 2 ^ 48 : ℝ) ≤ atRoot (Listed.lifted ρ ((gamma ρ x D)[·]!)) z := by exact_mod_cast lifted_ge z hz
    have f : (weight (Listed.lifted ρ ((gamma ρ x D)[·]!)) : ℝ) ≤ 2 ^ 17 := by
      have : ∑ t ∈ Ico 1 128, |Listed.lifted ρ ((gamma ρ x D)[·]!) t| ≤ 127 * 364 := (sum_le_card_nsmul _ _ 364 fun t ht => by
        have := mem_Ico.1 ht
        rw [Listed.lifted, if_neg (by omega)]; exact (cut_le h w).2 t (by omega)).trans (by simp)
      rw [kappa_get 0 (by norm_num)] at k0
      exact_mod_cast show weight _ ≤ 2 ^ 17 by rw [weight]; omega
    refine ⟨le_of_mul_le_mul_left ?_ S0, le_of_mul_le_mul_left ?_ S0⟩ <;> norm_num at c d f t1 t2 ⊢ <;> linarith
  exact ⟨first h w k0, k4, adj, w1, fun j => ⟨(main j).1, by rw [div_eq_mul_one_div]; exact (Real.sqrt_le_iff.1 (main j).2).2⟩⟩

theorem shape_spec [glaze.Ext] {reciprocal root : Start} (row) {d} {rest : key.Rest} {κ g} (ans : Answers reciprocal root) (st : Starts reciprocal root)
    (F : Roomy (rowOf d) d.inverse_scale.val) (e : verdict d rest = .ok (ip κ, g)) : key.shape row d rest κ ⦃ T => Shapes reciprocal root row d rest κ T ∧
      Nonce.KeyIn (par (setOf d.format)).l (par (setOf d.format)).k (restOf T) ∧
      rest.scale.val ^ 2 * Glaze.sq (wideOf T.inverse).toList ≤ (1025 * 2 ^ 96) ^ 2 ⦄ := by
  obtain ⟨h, ⟨I0, I1, I2⟩, hω, mean, width, fits, planes⟩ := F
  rw [verdict] at e
  split_ifs at e with sz
  obtain ⟨len, s1, s2⟩ := sz
  let S : ℝ := 2 ^ 126 / d.inverse_scale.val
  have I0' : (0 : ℝ) < d.inverse_scale.val := by exact_mod_cast I0
  have I1' : (d.inverse_scale.val : ℝ) ≤ 2 ^ 108 := by exact_mod_cast I1
  have hS : |((rowOf d).scale : ℝ) / 2 ^ 64 - S| ≤ 1 / 2 ^ 10 := by
    have : |((rowOf d).scale : ℝ) * (d.inverse_scale.val : ℝ) - 2 ^ 190| * 2 ^ 10 ≤ 2 ^ 64 * (d.inverse_scale.val : ℝ) := by exact_mod_cast I2
    rw [show ((rowOf d).scale : ℝ) / 2 ^ 64 - S = (((rowOf d).scale : ℝ) * (d.inverse_scale.val : ℝ) - 2 ^ 190) / (2 ^ 64 * (d.inverse_scale.val : ℝ)) by
      simp only [S]; field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64 * (d.inverse_scale.val : ℝ)), div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have S18 : 2 ^ 18 ≤ S := by rw [le_div_iff₀ I0']; linarith
  have SI : |d.inverse_scale.val - 2 ^ 126 / S| ≤ 2 := by simp only [S]; rw [div_div_cancel₀ (by positivity)]; simp
  obtain ⟨k1, k4, adj, w1, cov⟩ := covers h (by omega) e hS
  set M := model (rowOf d) (rest.x.val.map ip) rest.scale.val (ip κ) S
  have v1 := h.variances _ (show (rowOf d).v₁ ∈ _ by simp); have v0 := h.variances _ (show (rowOf d).v₀ ∈ _ by simp); have v2 := h.variances _ (show (rowOf d).v₂ ∈ _ by simp)
  have u1 := width _ (show (rowOf d).v₁ ∈ _ by simp); have u0 := width _ (show (rowOf d).v₀ ∈ _ by simp); have u2 := width _ (show (rowOf d).v₂ ∈ _ by simp)
  simp only [rowOf, KeyCheck.rowOf] at v1 v0 v2 u1 u0 u2 fits planes
  obtain ⟨a, w, y, ea, ew, ey, ev⟩ := vars_spec d fun v hv => by
    simp only [pairs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp only [abs_lt] <;> omega
  obtain ⟨p, p', ap⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
  have ev' := ev
  simp only [ap, pairs, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at ev'
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := ev'
  obtain ⟨L, eL, hL⟩ := spec_imp_exists (format_l_spec d.format)
  let l := (par (setOf d.format)).l
  let k := (par (setOf d.format)).k
  let t (u v : R) : Nonce.Rest := ⟨rest.x.val.map ip, rest.scale.val, u, v, fraction a.val[0]!, fraction a.val[1]!, fraction y⟩
  have kl : l + k ≤ 15 ∧ 1 ≤ k := by simp only [l, k]; cases d.format <;> decide
  have ln (j) : 0 ≤ M.load j := sum_nonneg fun _ _ => by positivity
  have seen (u v) : Seen (l := l) (k := k) (t u v) M := by
    refine ⟨⟨(List.length_map ..).trans len, kl⟩, ⟨s1, by show rest.scale.val ≤ _; omega⟩, fun v hv => ?_, fun j => ⟨rfl, ?_⟩, ?_⟩
    · simp only [t, ap, fraction, List.mem_cons, List.not_mem_nil, or_false, List.getElem!_cons_zero, List.getElem!_cons_succ] at hv
      rcases hv with rfl | rfl | rfl <;> dsimp only <;> omega
    · have cast (x : ℤ) (h : 0 < x) : ((x.toNat : ℕ) : ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg h.le
      rw [← inv_inv (M.dev j ^ 2), show (M.dev j ^ 2)⁻¹ = _ from dev_sq h j, share]
      simp only [t, ap, fraction, Nonce.Rest.var, List.getElem!_cons_zero, List.getElem!_cons_succ]
      show (if j.val < l then _ else if j.val = l then _ else _ : ℝ)⁻¹ = _
      split_ifs <;> rw [cast _ (by omega), cast _ (by omega), inv_div] <;> simp only [a1, a2, b1, b2, c1, c2, rowOf, KeyCheck.rowOf]
    · have a := leaves (κ := ip κ) (S := S) h (by omega) k4
      have b : (2 * (rowOf d).half * 10 ^ 4 : ℝ) ≤ 6 * 2 ^ 64 * (rowOf d).tau := by exact_mod_cast mean
      have c : (32 : ℝ) ≤ (rowOf d).tau := by exact_mod_cast h.sizes.2.2.1
      have d0 : (0 : ℝ) ≤ (rowOf d).spread / 100 * sd M.load := mul_nonneg (div_nonneg (by exact_mod_cast h.sizes.2.2.2.2.1.trans' (by norm_num)) (by norm_num)) (Real.sqrt_nonneg _)
      change avg M.load ≤ _
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (rowOf d).tau by linarith)
      change _ * avg M.load + _ * sd M.load ≤ _ at a
      generalize (rowOf d).spread / 100 * sd M.load = z at a d0
      norm_num at a b ⊢; linarith
  have hω : 0.1252 ^ 2 ≤ M.reserve := by
    obtain ⟨⟨p1, p2⟩, -, p3, p4⟩ := h.real
    show _ ≤ max _ _
    rcases hω with c | c
    · have : (1252 ^ 2 * (rowOf d).v₁.1 : ℝ) ≤ 10 ^ 8 * (32 * (rowOf d).smooth ^ 2 * (rowOf d).v₁.2) := by exact_mod_cast c
      exact le_max_of_le_left (by rw [div_div_eq_mul_div, le_div_iff₀ p2]; linarith)
    · have : (1252 ^ 2 * (rowOf d).v₂.1 : ℝ) ≤ 10 ^ 8 * (1200 ^ 2 * (rowOf d).v₂.2) := by exact_mod_cast c
      exact le_max_of_le_right (by rw [div_div_eq_mul_div, le_div_iff₀ p4]; linarith)
  let kk := fun j => (value M.kappa j).re
  have real (j) : value M.kappa j = kk j := (Complex.conj_eq_iff_re.1 (conj_value adj j)).symm
  have ky (j) : 2⁻¹ ^ 10 ≤ kk j ∧ kk j ≤ 1 ∧ 0 ≤ M.load j ∧ 0.1252 ^ 2 ≤ 1 - M.load j / kk j ^ 2 := by
    have kp : 0 < kk j := lt_of_lt_of_le (by positivity) (cov j).1
    have := (div_le_iff₀' (pow_pos kp 2)).2 ((div_le_iff₀ (show 0 < 1 - M.reserve by linarith)).1 (cov j).2)
    exact ⟨(cov j).1, (Complex.re_le_norm _).trans (kappa_le k1 S18 j), ln j, by linarith⟩
  have C := chain st ky (fun j => by rw [← real j]; exact kappa_near' k1 SI j) (seen default default).gamma
  obtain ⟨n, en⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ rest.scale.val by omega)
  refine spec_mono (code ans ea ew ey eL en (by omega) (by omega) (fun c hc => spec_mono (Nonce.weigh_rest_any L rest.x.deref rest.x.deref a y c hL
    (by simp [t]) (by simp [t]) hc rfl rfl rfl (seen default default).weighs) fun r e => congrArg (fun z : R => (z[·] : Fin 256 → ℤ)) e)
    (kappa_loop d.inverse_scale κ (by rw [abs_le]; omega) k1) C) ?_
  rintro T ⟨x', φ', eT, h⟩
  subst eT
  set T : key.Tested := ⟨rest, κ, x', φ', a, y, row.number, (d.m0, d.b), L⟩
  have m2 (j) : kk j ^ 2 * (1 + √(1 - M.load j / kk j ^ 2)) ≤ 2 := (mul_le_mul (pow_le_one₀ (le_trans (by positivity) (ky j).1) (ky j).2.1)
    (add_le_add le_rfl (Real.sqrt_le_one.2 (sub_le_self _ (div_nonneg (ln j) (sq_nonneg _))))) (by positivity) zero_le_one).trans (by norm_num)
  have near (j) : ‖kk j * value (fun e => rest.scale.val * fn x' e / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 60 ∧
      ‖(kk j ^ 2 * (1 + √(1 - M.load j / kk j ^ 2)) : ℝ) * value (fun e => rest.scale.val * fn φ' e / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 60 := by
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2, en, Int.cast_natCast]
    exact ⟨(scaled_near' (by omega) (by omega) (le_trans (by positivity) (ky j).1) (C.inverse.2 j)).trans (by linarith only [(ky j).2.1]),
      (scaled_near' (by omega) (by omega) (by positivity) (C.rest.2.2.2 j)).trans (by linarith only [m2 j])⟩
  have sn := seen (wideOf x') (wideOf φ')
  have inv : rest.scale.val ^ 2 * Glaze.sq (wideOf x').toList ≤ (1025 * 2 ^ 96) ^ 2 :=
    stored (A := 1025) (by norm_num) fun j => of_near (lt_of_lt_of_le (by positivity) (ky j).1) (near j).1 (by linarith [(ky j).1])
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, hL⟩, ev, ?_⟩, ⟨sn.length.1, ⟨s1, by show rest.scale.val < _; omega⟩, ?_, fun v hv => ⟨(sn.vars v hv).2.1,
    (sn.vars v hv).2.2.2.1⟩, sn.rest, sn.load.trans (by have := sq_nonneg ((rest.scale.val : ℤ) : ℝ); show _ ≤ ((rest.scale.val : ℤ) : ℝ) ^ 2 / _; linarith),
    inv.trans (by norm_num), stored (A := 9 * 2 ^ 17) (by norm_num) fun j => of_near ?_ (near j).2 ?_, .inr ⟨?_, kl.2⟩⟩, inv⟩
  · have e : Nonce.weighed l k { restOf T with scale := (restOf T).scale ^ 2 } (restOf T).x =
        Nonce.weighed l k { t default default with scale := (t default default).scale ^ 2 } (t default default).x := by
      unfold Nonce.weighed Nonce.cut Nonce.part; rfl
    intro t' P
    rw [e, show t'.scale.toNat = n by show rest.scale.val.toNat = n; omega]
    exact h
  · simpa only [restOf, T, ap, fraction, List.getElem!_cons_zero, List.getElem!_cons_succ, a1, a2, b1, b2] using fits
  · have := (ky j).1; positivity
  · have := pow_le_pow_left₀ (by positivity) (ky j).1 2
    nlinarith [Real.sqrt_nonneg (1 - M.load j / kk j ^ 2), sq_nonneg (kk j)]
  · simpa only [restOf, T, fraction, c1, c2] using planes

end Refine.Glaze.Play.Steps
