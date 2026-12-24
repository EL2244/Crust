import QuantumEngine.QueryLayerForks
/-! The decomposition lemma. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine.LayerBudget

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical Flags
theorem decomp_vec {T : Type} [Fintype T] (f : Frames T E) {Pi Pb P Z : E →ₗ[ℂ] E} {p : ℝ}
    (hZ : Pi * Z = Pi) (cZ : ∀ t, Z * f.A t = f.A t * Z) (hZP : Pb * (Z * P) = Z * P)
    (hp : ∀ x, ‖Z (P x)‖ ^ 2 ≤ p * ‖x‖ ^ 2) (φ ρ : E) (v : T → E)
    (hv : Pi φ = Pi (∑ t, fr (f.A t) P (v t)) + ρ) :
    ∃ ξ, Pi φ = f.S Pi Pb ξ + ρ ∧ ‖ξ‖ ^ 2 ≤ p * ∑ t, ‖v t‖ ^ 2 / f.w t := by
  set ξ : Reg T E := WithLp.toLp 2 fun t => (((√(f.w t))⁻¹ : ℝ) : ℂ) • fr (f.A t) (Z * P) (v t) with hξ
  have e : f.S Pi Pb ξ = Pi (∑ t, fr (f.A t) P (v t)) := by
    rw [Frames.S, comp_apply, row_ap]
    nth_rw 2 [← hZ]
    rw [Module.End.mul_apply, map_sum Z]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hs : √(f.w t) ≠ 0 := (Real.sqrt_pos.2 (f.pos t)).ne'
    simp only [hξ, LinearMap.smul_apply, map_smul, smul_smul]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hs, Complex.ofReal_one, one_smul,
      ← Module.End.mul_apply, fr_mul (f.uni t), hZP, ← fr_mul (f.uni t), fr_fix (f.uni t) (cZ t)]
    rfl
  have h2 : ‖ξ‖ ^ 2 ≤ p * ∑ t, ‖v t‖ ^ 2 / f.w t := by
    rw [reg_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    simp only [hξ]
    rw [nsmul, inv_pow, Real.sq_sqrt (f.pos t).le, fr_norm (f.uni t), ← (f.uni t).adj.norm (v t)]
    have := hp ((f.A t)† (v t))
    have w0 := f.pos t
    calc _ ≤ (f.w t)⁻¹ * (p * ‖(f.A t)† (v t)‖ ^ 2) := by gcongr; exact this
      _ = _ := by ring
  exact ⟨ξ, e ▸ hv, h2⟩

variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
  {𝒜 : Lay A Pt Val} {d : ℕ} (L : Flags 𝒜 d)
namespace Labels
variable {Lab : Type} [Fintype Lab] {c : ℕ → ℝ} (Λ : Labels 𝒜 Lab c)
theorem siteV [Nonempty Val] {R g : ℝ} (hr : 0 < R) (hg : 0 < g) {z : Pt} (us : L.Use z) {S : Lab → Finset Val} (hS : ∀ l, (S l).Nonempty)
    (acc : Lab → Bas A Pt Val → Prop) (sh : A → Prop) (hz : ∀ l b, acc l b → sh b.1 → b.2 z ∈ S l) :
    ∃ ξ : Lab → _, (∀ l, pj (fun b => acc l b ∧ sh b.1) (Λ.M z l 𝒜.φ) = (fw L hr hg z).S (pj fun b => acc l b ∧ sh b.1)
      (cell z (avg (S l))) (ξ l) + pj (fun b => acc l b ∧ sh b.1) (∑ t ∈ range 𝒜.q, Λ.rest L z l t)) ∧
      ∑ l, ‖ξ l‖ ^ 2 / dens S l ≤ ((2 * d * g + √R) * ((‖pj (fun b => ¬ L.No z 𝒜.q b.1) 𝒜.φ‖ ^ 2 / √R
          + 2 * ((∑ n : Fin d, ∑ t : Fin 𝒜.q, ‖It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)‖ ^ 2) / g))
        + ‖pj (fun b => sh b.1) 𝒜.φ‖ ^ 2 / √R)) := by
  have cv : (0 : ℝ) < Fintype.card Val := by exact_mod_cast Fintype.card_pos
  have hs := Real.sqrt_pos.2 hr
  have hL : 0 < 2 * d * g + √R := by positivity
  set P : Sp A Pt Val →ₗ[ℂ] _ := cell z (avg univ) with hP
  have cP : ∀ p : A → Prop, pj (fun b : Bas A Pt Val => p b.1) * P = P * pj (fun b => p b.1) := fun p =>
    pj_cell_comm _ _ _ fun _ _ _ => Iff.rfl
  have mf : ∀ τ i x, fr ((fw L hr hg z).A τ) P (L.N z τ i x) = fr (W 𝒜 τ i) P (L.N z τ i x) := fun τ i x =>
    mix_fr (L.N_orth z τ) (L.N_W z τ) i (cP fun a => i.elim (∀ t : Fin 𝒜.q, ¬ L.Ev z τ t a) fun t => L.Ev z τ t a) x
  set v0 := pj (fun b : Bas A Pt Val => ¬ L.No z 𝒜.q b.1 ∨ sh b.1) 𝒜.φ with hv0
  set Mi : Option (Fin 𝒜.q) → Lab → Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := fun i l => fr (W (d := d) 𝒜 none i) (Λ.M z l) with hMi
  have cN : ∀ i l, Commute (L.N z none i) (Mi i l) := fun i l => fr_comm (W_uni _ _) (L.N_W z none i) (pj_comm _ _)
  have cQ : ∀ (n : Fin d) (t : Fin 𝒜.q) l, Commute (pj fun b : Bas A Pt Val => L.Qu n t b.1) (Λ.Mt z t l) := fun n t l =>
    fr_comm (uA 𝒜 t) (L.At_comm (t := t) le_rfl (L.Qu_dep _ _)) (pj_comm _ _)
  have oQ : ∀ n : Fin d, Orth fun t : Fin 𝒜.q => pj fun b : Bas A Pt Val => L.Qu n t b.1 := fun n =>
    pj_orth fun t t' b h k => Fin.ext (L.Ev_uniq (z := z) (τ := some (n, true)) h k)
  have ey : ∀ (n : Fin d) (t : Fin 𝒜.q) l, Λ.Mt z t l (L.y z n t) = pj (fun b : Bas A Pt Val => L.Qu n t b.1) (Λ.Mt z t l
      (pj (fun b => L.No z (t + 1) b.1) (It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)))) := fun n t l =>
    (LinearMap.congr_fun (cQ n t l) _).symm
  have f0 : ∀ l, fr ((fw L hr hg z).A none) P (∑ i, L.N z none i (Mi i l v0))
      = P (pj (fun b => sh b.1) (Λ.M z l (pj (fun b => L.No z 𝒜.q b.1) 𝒜.φ)))
      + ∑ t : Fin 𝒜.q, Qt 𝒜 z t (Λ.Mt z t l (pj (fun b => L.Fi z t b.1) 𝒜.φ)) := fun l => by
    rw [map_sum, Fintype.sum_option]
    simp only [mf]
    congr 1
    · simp only [hMi, M, W, Option.elim, fr, adj_one, one_mul, mul_one, N, hv0, ← Module.End.mul_apply (pj _), pj_mul, Ev,
        none_iff]
      congr 2; exact pj_congr fun b => by tauto
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [show L.N z none (some t) (Mi (some t) l v0) = Mi (some t) l (L.N z none (some t) v0) from
        LinearMap.congr_fun (cN _ l) _, hv0, ← Module.End.mul_apply (L.N _ _ _), N,
        pj_mul_of fun b h => Or.inl fun k => k t t.2 h.2]; rfl
  have f1 : ∀ l n e, fr ((fw L hr hg z).A (some (n, e))) P (∑ t : Fin 𝒜.q, Λ.Mt z t l (L.y z n t))
      = ∑ t : Fin 𝒜.q, Qt 𝒜 z (tm (some (n, e)) t) (Λ.Mt z t l (L.y z n t)) := fun l n e => by
    rw [map_sum]; exact Finset.sum_congr rfl fun t _ => by rw [ey]; exact mf (some (n, e)) (some t) _
  have h := fun l => decomp_vec (fw L hr hg z) (Pi := pj fun b => acc l b ∧ sh b.1) (P := P)
    (Z := pj fun b => b.2 z ∈ S l) (p := dens S l)
    (pj_mul_of fun b k => hz l b k.1 k.2) ((fw_diag L hr hg z).pjc fun g => g z ∈ S l) (avg_absorb _ (hS l))
    (dens_bound _ univ_nonempty _ (by simp [QuantumRewinding.dens, cv.ne'])) (Λ.M z l 𝒜.φ)
    (pj (fun b => acc l b ∧ sh b.1) (∑ t ∈ range 𝒜.q, Λ.rest L z l t))
    (fun τ => τ.elim (∑ i, L.N z none i (Mi i l v0)) fun x => if x.2 then -∑ t : Fin 𝒜.q, Λ.Mt z t l (L.y z x.1 t)
      else ∑ t : Fin 𝒜.q, Λ.Mt z t l (L.y z x.1 t)) (by
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp only [Option.elim, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, map_neg, f0, f1, tm]
      rw [Λ.tel L us l, map_add]
      congr 1
      rw [add_assoc, map_add, map_add, ← Module.End.mul_apply P (pj fun b => sh b.1), ← cP, Module.End.mul_apply,
        ← Module.End.mul_apply (pj _) (pj fun b : Bas A Pt Val => sh b.1),
        pj_mul_of (p := fun b : Bas A Pt Val => acc l b ∧ sh b.1) fun b k => k.2, Finset.sum_add_distrib,
        Finset.sum_comm]
      simp only [Finset.sum_sub_distrib (s := (univ : Finset (Fin 𝒜.q))), neg_add_eq_sub, hP])
  choose ξ h1 h2 using h
  refine ⟨ξ, h1, (Finset.sum_le_sum fun l _ => (div_le_iff₀' (QuantumRewinding.dens_pos (hS l))).2 (h2 l)).trans ?_⟩
  have n0 := ((mix_lab (L.N_orth z none) (fun i => fr_orth (W_uni _ _) (Λ.M_orth z)) cN fun _ => v0).trans
    ((L.N_orth z none).sum_le _ _)).trans
    (pj_le_or (p := fun b : Bas A Pt Val => ¬ L.No z 𝒜.q b.1 ∨ sh b.1) (fun b k => k) 𝒜.φ)
  have n1 : ∀ n : Fin d, ∑ l, ‖∑ t : Fin 𝒜.q, Λ.Mt z t l (L.y z n t)‖ ^ 2
      ≤ ∑ t : Fin 𝒜.q, ‖It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)‖ ^ 2 := fun n => by
    simp only [ey]
    exact (mix_lab (oQ n) (M := fun t : Fin 𝒜.q => Λ.Mt z t) (fun t => fr_orth (uA 𝒜 t) (Λ.M_orth z)) (cQ n) _).trans
      (Finset.sum_le_sum fun t _ => ((pj_proj _).le _).trans ((pj_proj _).le _))
  have n2 := Finset.sum_le_sum fun n (_ : n ∈ univ) => n1 n
  rw [Finset.sum_comm] at n2
  simp only [Fintype.sum_option (α := Fin d × Bool), Fintype.sum_prod_type]
  simp only [fw, Option.elim, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, norm_neg, div_div_eq_mul_div,
    div_one, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  have n3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right n0 hs.le) hL.le
  rw [add_div, ← mul_div_assoc, mul_comm] at n3
  have n4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right n2 hg.le) hL.le
  rw [← mul_div_assoc, mul_comm] at n4
  simp only [hMi]
  generalize 2 * d * g + √R = Lm at n3 n4 ⊢
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at n3 n4 ⊢
  linarith

theorem forksV [Nonempty Val] [Nonempty Pt] {rb g p : ℝ} {q qc Q : ℕ} (hr : 0 < qc + rb) (hg : 0 < g) {𝒵 : Finset Pt}
    (B : L.Bud 𝒵 q qc Q) (hq : q ≤ d * g ^ 2) (ok : Pt → Lab → Finset Val) (hok : ∀ z l, (ok z l).Nonempty)
    (ok0 : Pt → Finset Val) (h0 : ∀ z l, ok z l ⊆ ok0 z) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (acc : Pt → Lab → Bas A Pt Val → Prop) (shows : Pt → A → Prop)
    (hshow : ∀ a, ((𝒵.filter fun z => shows z a).card : ℝ) ≤ rb)
    (hz : ∀ z l b, acc z l b → shows z b.1 → b.2 z ∈ ok z l) :
    ∃ (ξ : 𝒵 → Lab → Reg (Option (Fin d × Bool)) (Sp A Pt Val)) (ϱ : 𝒵 → Lab → Sp A Pt Val),
      (∀ (z : 𝒵) l, pj (fun b => acc z l b ∧ shows z b.1) (Λ.M z l 𝒜.φ)
        = (fw L hr hg z).S (pj fun b => acc z l b ∧ shows z b.1) (cell z.1 (avg (ok z l))) (ξ z l) + ϱ z l) ∧
      ∑ z, ∑ l, ‖ξ z l‖ ^ 2 / dens (ok z) l ≤ (2 * d * g + √(qc + rb)) ^ 2 ∧
      ∑ z, ∑ l, ‖ϱ z l‖ ^ 2 ≤ (∑ t ∈ range 𝒜.q, c (t + 1)) ^ 2 * (min 1 (2 * √p + p) * Q) := by
  have hsq := Real.sqrt_pos.2 hr
  have m0 : 0 ≤ min 1 (2 * √p + p) := le_min one_pos.le (by positivity)
  choose ξ h1 h2 using fun z : 𝒵 => Λ.siteV L hr hg (B.use z z.2) (hok z) (acc z) (shows z) (hz z)
  refine ⟨ξ, _, h1, (Finset.sum_le_sum fun z _ => h2 z).trans ?_, le_trans ?_
    (Λ.rest_le L (by positivity) (asked_le L B p0 hp))⟩
  swap
  · rw [← Finset.sum_coe_sort 𝒵]
    exact Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun l _ => (pj_proj _).le_of (pj_proj _)
      (pj_mul_of' fun b k => h0 z l (hz z l b k.1 k.2)) _
  rw [← Finset.mul_sum, sq (_ + _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have cnt : ∀ (r : Pt → Bas A Pt Val → Prop) (k : ℝ), (∀ b, 𝒜.φ b ≠ 0 → ((𝒵.filter fun z => r z b).card : ℝ) ≤ k) →
      ∑ z ∈ 𝒵, ‖pj (r z) 𝒜.φ‖ ^ 2 ≤ k := fun r k h => by
    simp only [pj_norm]
    rw [Finset.sum_comm, ← mul_one k, ← 𝒜.φ_norm, reg_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : 𝒜.φ b = 0
    · simp [hb]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h b hb) (sq_nonneg _)
  have k1 := cnt (fun z b => ¬ L.No z 𝒜.q b.1) qc fun b hb => Nat.cast_le.2 (le_trans (Finset.card_le_card fun z h => by
    simpa [No] using h) (B.few b hb))
  have k3 := cnt (fun z b => shows z b.1) rb fun b _ => by convert hshow b.1
  have k2 : ∑ z ∈ 𝒵, ∑ n : Fin d, ∑ t : Fin 𝒜.q, ‖It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)‖ ^ 2 ≤ q := by
    obtain ⟨wd, w1, -, w3⟩ := B.wd
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun n _ => Finset.sum_comm.le.trans
      (Finset.sum_le_sum fun (t : Fin 𝒜.q) _ => It_sum 𝒵 t (w1 t) _)).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun t : Fin 𝒜.q => wd t * ‖pj (fun b => L.cl t b.1 = none) 𝒜.φ‖ ^ 2)
      fun t _ => ?_).trans ?_
    · rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
        ((pj_orth (p := fun (n : Fin d) (b : Bas A Pt Val) => L.Qu n t b.1)
          fun n n' b h k => Fin.ext (h.2.symm.trans k.2)).sum_le univ _)) (Nat.cast_nonneg _)
      rw [← Module.End.mul_apply, pj_mul_of fun b h => h.1]
    · rw [Fin.sum_univ_eq_sum_range fun t => wd t * ‖pj (fun b => L.cl t b.1 = none) 𝒜.φ‖ ^ 2]
      simp only [pj_norm, Finset.mul_sum]
      rw [Finset.sum_comm, ← mul_one (q : ℝ), ← 𝒜.φ_norm, reg_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : 𝒜.φ b = 0
      · simp [hb]
      simp only [mul_ite, mul_zero]
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := w3 b hb
      rw [← Nat.cast_sum]
      exact Nat.cast_le.2 (by convert this)
  rw [← Finset.sum_coe_sort 𝒵] at k1 k2 k3
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have k4 := div_le_div_of_nonneg_right (add_le_add k1 k3) hsq.le
  rw [Real.div_sqrt, add_div] at k4
  have k5 := (div_le_iff₀ hg).2 (k2.trans (hq.trans_eq (show d * g ^ 2 = d * g * g by ring)))
  linarith
end Labels

end QueryEngine.LayerBudget
