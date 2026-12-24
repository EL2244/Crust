import IncrementalProofs.CappedAcceptance
/-! The attack bound with the cap. -/
open Classical
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048
namespace IncrementalProofs
open Law Real Rev
variable {W0 Fr X Co Pi Vc Z Y H I D Ω : Type} {M : ℕ} [Fintype W0] [Fintype Fr] [Fintype X] [Fintype Co]
  [Fintype Pi] [Nonempty Pi] [Fintype Vc] [Fintype Y] [Nonempty Y] [Fintype H] [Fintype I] [Nonempty I]
  [Fintype D] [Fintype Ω] [Nonempty Ω] [NeZero M] {P : Cfg W0 Fr X Co Pi Vc Z Y H I D Ω M}
namespace Cfg
attribute [local irreducible] Law.pr Law.prod Law.unif mKL klb Rev.kl Rev.Phi in
theorem St.b_ev (t : P.St) (E : t.R → Prop) (x : X) {δ : ℝ} (hδ : 0 < δ) :
    ∑ z, (P.ld.prod t.μ1).w z * (if E (t.s.r z.2.2.2) then 0 else
        P.acc (t.tb (t.s.r z.2.2.2)) z.1 x (P.sel (t.tb (t.s.r z.2.2.2)) z.1 x))
      ≤ t.μ2.pr (fun z => ¬ E (t.s.r z.2.2.2) ∧
          (P.att (t.tb (t.s.r z.2.2.2)) z.1.2 x z.1.1).run (P.O0 (t.pj z.2.2.2)))
        + (t.akl x * log 2 / (4 * δ) + δ / 2) := by
  have sw := lin_of_sq hδ (mul_nonneg (t.sA.kl_nonneg t.μ2 (t.aT x)) (log_nonneg (by norm_num)))
    fun e he h => t.sA.swap t.μ2 (t.aT x) he h fun ρ p => ¬ E ρ.2 ∧ p
  rw [pr_prod t.μ2] at sw
  refine le_trans (le_of_eq ?_) (neg_le_sub_iff_le_add.1 (abs_le.1 sw).1)
  have e : ∀ (tb : Fr × Finset D × (D → Ω)) τ G, ex tb τ (ovr tb.2.1 tb.2.2 G) = ex tb τ G := fun tb τ G => by
    funext y; unfold ex ovr; split_ifs with a b
    · rfl
    · exact absurd (Finset.mem_union_left _ b) a
    · rfl
  refine Eq.trans ?_ (((Push.assoc P.β P.ld t.μ1).trans (Push.swap _ _)).sum fun z => (RO D Ω).pr fun G =>
    ¬ E (t.s.r z.1.2.2.2) ∧ (P.att (t.tb (t.s.r z.1.2.2.2)) z.1.1 x z.2).run
      (ovr (t.tb (t.s.r z.1.2.2.2)).2.1 (t.tb (t.s.r z.1.2.2.2)).2.2 G)).symm
  rw [sum_prod _ P.β]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  split_ifs with q
  · exact (Finset.sum_eq_zero fun v _ => by rw [pr_false _ fun _ r => r.1 q, mul_zero]).symm
  · simp only [att, Loc.bind, e, q, not_false_eq_true, true_and]; rfl

variable (P)
/-- the number of rows is revealed -/
noncomputable def rowsR : ∀ i, (P.proc i).R → ℕ
  | 0, _ => 0
  | i+1, ρ => Sum.elim (fun r => rowsR i r.1.1.2) (fun r => rowsR i r.1.2) ρ.2 + cond ρ.1 1 0
theorem rowsR_eq : ∀ i w, P.rowsR i ((P.proc i).s.r w) = P.rows i w
  | 0, _ => rfl
  | i+1, (false, z) => congrArg (· + 0) (rowsR_eq i z.2.2.2)
  | i+1, (true, z) => congrArg (· + 1) (rowsR_eq i z.2.2.2)

attribute [local irreducible] Law.pr Rev.kl St.row St.akl Cfg.acc rows in
/-- The attack bound.  val = E_c max_u acc; hs: the search loses δ; hε: the cheater (process to the cut,
stop at the cap, attack on O) wins with at most ε. -/
theorem proc_attack_cap {S p : ℕ} {δ ε val : ℝ} (hδ : 0 < δ) (h5 : δ < 1/5)
    (hM : (p + 1) / δ ^ 2 ≤ M) (hS : 0 < S) (hp : Fintype.card Pi ≤ 2 ^ (p+1))
    (h0 : P.s0.Phi P.μ0 ≤ S * (p + 1)) {x : X} (hx : x ∈ P.Fl)
    (hs : val - δ ≤ (∑ i ∈ Finset.range (S * M), let t := P.proc i; ∑ z, (P.ld.prod t.μ1).w z *
        if 3 * S < P.rows i z.2.2.2 then 0 else
          P.acc (t.tb (t.s.r z.2.2.2)) z.1 x (P.sel (t.tb (t.s.r z.2.2.2)) z.1 x)) / (S * M))
    (hε : (∑ i ∈ Finset.range (S * M), let t := P.proc i; t.μ2.pr fun z => ¬ 3 * S < P.rows i z.2.2.2 ∧
        (P.att (t.tb (t.s.r z.2.2.2)) z.1.2 x z.1.1).run (P.O0 (t.pj z.2.2.2))) / (S * M) ≤ ε) :
    val ≤ ε + 2 * δ := by
  obtain ⟨-, -, b3⟩ := budget hδ h5 hM hS (fun i => (P.proc i).Phi) (fun i => (P.proc i).row)
    (fun i => (P.proc i).akl (P.proc i).xf) h0 (kl_nonneg _ _ _)
    (fun i => by unfold St.row; exact kl_nonneg _ _ _) (fun i => by unfold St.akl; exact kl_nonneg _ _ _)
    fun i => (P.proc i).step hp
  have M0 : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have S0 : (0:ℝ) < S := by exact_mod_cast hS
  have b := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.range (S * M)) fun i _ =>
    ((P.proc i).b_ev (fun ρ => 3 * S < P.rowsR i ρ) x hδ).trans (add_le_add_right
      (c := (P.proc i).akl (P.proc i).xf * log 2 / (4 * δ) + δ / 2) (by
        have := (P.Fl.exists_max_image (P.proc i).akl P.ne).choose_spec.2 x hx
        have l2 : 0 ≤ log 2 := log_nonneg (by norm_num)
        gcongr; exact this) _)) (show (0:ℝ) ≤ S * M by positivity)
  simp only [rowsR_eq, Finset.sum_add_distrib, add_div, ← Finset.sum_div, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul] at b
  have c := const_21 b3.le
  generalize ∑ i ∈ Finset.range (S * M), (P.proc i).akl (P.proc i).xf = a at *
  have q1 : a * log 2 / (4 * δ) / (S * M) ≤ δ / 2 := by
    rw [show a * log 2 / (4 * δ) / (S * M) = a / (S * M) * log 2 / (4 * δ) by ring,
      div_le_iff₀ (by positivity)]; linarith
  have q2 : S * M * δ / 2 / (S * M) = δ / 2 := by field_simp
  have q3 : S * M * (δ / 2) / (S * M) = δ / 2 := by field_simp
  have := hs.trans (by convert b)
  dsimp only at hε
  linarith
end Cfg
#print axioms Cfg.proc_attack_cap
end IncrementalProofs
