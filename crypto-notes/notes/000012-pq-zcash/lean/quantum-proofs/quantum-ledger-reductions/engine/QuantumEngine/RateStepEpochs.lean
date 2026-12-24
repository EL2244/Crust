import QuantumEngine.RateStepPlace
/-! The rate step and Fill: epochs that multiply the penalty by 1.63. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical Supply
/-- Parameters of Fill: ν̄, the floor e₀, accuracy η, a bound ℓ on places, the first penalty μ₀, J epochs,
and the lengths of Dephase. -/
structure UP where
  (ν e0 η ℓ μ0 : ℝ)
  (J n n' R : ℕ)
structure UP.Hyp (P : UP) : Prop where
  deph : DPar P.ν P.e0 P.η P.n P.n'
  η0 : 0 < P.η
  ℓ1 : 200 ≤ P.ℓ
  ℓη : P.ℓ * P.η ≤ 1
  ημ : 1000 * P.η ≤ P.μ0
  turns : (3 / 4 : ℝ) ^ P.R ≤ 0.001
  top : 1 ≤ 1.63 ^ P.J * P.μ0
variable {Ω Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  (S : Supply E F Ω Pl Vv) (ch : Chains Pl Vv Str Dg) (H : E →ₗ[ℂ] E) (P : UP)
/-- H + V' + 2μ'ΣΘ_p, with the box parts of the places in t.  t = all places gives H', t without p gives H_p. -/
def Hs (μ : ℝ) (tb : Bx Pl Vv) (t : Finset Pl) : Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E :=
  amp (H + S.Pen μ tb - ((μ / 3 : ℝ) : ℂ) • ∑ p ∈ S.pl, S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)
    + ((μ / 3 : ℝ) : ℂ) • ∑ p ∈ t, bx p S.J (S.Th μ tb p)
/-- Empty boxes and Dephase for H'. -/
def mid (μ : ℝ) (tb : Bx Pl Vv) : Prog E (Reg (Bx Pl Vv) E) ℝ :=
  (Prog.one () emb).bind fun _ => dpU P.ν P.n P.n' P.R (Hs S H μ tb S.pl)
def epochU (μ : ℝ) (tb : Bx Pl Vv) : Prog E E (Bx Pl Vv) := (mid S H P μ tb).bind fun _ => Prog.meas (merge tb) QuantumRewinding.cmp
/-- B = √ν̄ Yι with B†B = X. -/
def root2 (ν : ℝ) (X : G →ₗ[ℂ] G) : G →ₗ[ℂ] Reg Bool G :=
  ((√ν : ℝ) : ℂ) • ((rlz (((ν⁻¹ : ℝ) : ℂ) • X)).2 ∘ₗ (rlz (((ν⁻¹ : ℝ) : ℂ) • X)).1)
def rSU (μ : ℝ) (tb : Bx Pl Vv) (e : ℝ) (p : Pl) :=
  rateS (μ / 3 * √(0.894 * P.η / (μ / 3))) (μ / 3) (2 * √P.ν + 4 + 3) (amp (ι := Bx Pl Vv) S.J ∘ₗ pin†)
    (amp (∑ m, S.Th μ tb p m)) (Dm e (root2 P.ν (Hs S H μ tb (S.pl.erase p))))
/-- The second stage: Test for SS† on a(·)/√5. -/
def rTU (μ : ℝ) (tb : Bx Pl Vv) (e : ℝ) (p : Pl) : Reg (Bx Pl Vv) F →ₗ[ℂ] Reg (Bx Pl Vv) F :=
  avec† ∘ₗ tstStd ((μ / 3 * √(0.894 * P.η / (μ / 3)) ^ 2 / (2 * √P.ν + 4 + 3)) ^ 2)
    (rSU S H P μ tb e p ∘ₗ (rSU S H P μ tb e p)†) ∘ₗ avec
def fillU : ℕ → ℝ → Bx Pl Vv → Prog E E (Bx Pl Vv)
  | 0, _, tb => Prog.one tb 1
  | k + 1, μ, tb => if μ < 1 then (epochU S H P μ tb).bind fun t => fillU k (1.63 * μ) t else Prog.one tb 1
/-- The game of epoch j and link l. -/
def gameU (l : ℕ) : ℕ → ℝ → Bx Pl Vv → Game E (Reg (Bx Pl Vv) F) Str Dg
  | 0, μ, tb => if μ < 1 then (mid S H P μ tb).bind fun e => lastU S ch l μ tb (rTU S H P μ tb e) else Prog.stop
  | j + 1, μ, tb => if μ < 1 then (epochU S H P μ tb).bind fun t => gameU l j (1.63 * μ) t else Prog.stop

theorem root2_gram {X : G →ₗ[ℂ] G} {ν : ℝ} (hν : 0 < ν) (h : Pos X) (le : ∀ x, ev X x ≤ ν * ‖x‖ ^ 2) :
    (root2 ν X)† ∘ₗ root2 ν X = X := by
  obtain ⟨-, b, c, d⟩ := rlz_div hν h le
  refine eq_of_ev (pos_gram' _).sym h.sym fun x => ?_
  rw [ev_gram', root2, LinearMap.smul_apply, nsmul, Real.sq_sqrt hν.le, comp_apply, ← b.ev_eq, ← ev_conj, c, ← ev_smul, d]
variable {S H P} {μ : ℝ} (tb : Bx Pl Vv)
theorem ev_Hs (t : Finset Pl) (Ξ : Reg (Bx Pl Vv) E) : ev (Hs S H μ tb t) Ξ = ∑ β, (ev H (Ξ β) + S.inact μ tb (Ξ β))
    + μ / 3 * (2 * ∑ p ∈ S.pl, ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ + ∑ p ∈ t, ev (bx p S.J (S.Th μ tb p)) Ξ) := by
  simp only [Hs, ev_add, ev_sub, ev_smul, ev_sum t, ev_sum S.pl, ev_amp, pen_eq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := S.pl)]; ring
theorem tot_le (Ξ : Reg (Bx Pl Vv) E) : ∑ β, S.inact μ tb (Ξ β)
    + μ * ∑ p ∈ S.pl, ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ ≤ ‖Ξ‖ ^ 2 := by
  simp only [ev_amp]
  rw [Finset.sum_comm, reg_norm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun β _ => ?_
  have := S.pen_le μ tb one_pos.le (fun _ _ => min_le_left _ _) (Ξ β)
  rwa [pen_eq, one_mul] at this
theorem tot_nonneg (p : Pl) (Ξ : Reg (Bx Pl Vv) E) : 0 ≤ ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ := by
  rw [ev_tot p (S.Th_orth μ tb p)]; positivity
theorem Hs_comm (p : Pl) (a b : Option Vv) : Commute (mv p a b) (Hs S H μ tb (S.pl.erase p)) :=
  Commute.add_right (LinearMap.ext fun ξ => mv_amp p a b _ ξ)
    (Commute.smul_right (Commute.sum_right _ _ _ fun p' hp => bx_comm p' (Finset.ne_of_mem_erase hp).symm a b) _)
theorem Hs_erase {p : Pl} (hp : p ∈ S.pl) :
    Hs S H μ tb S.pl = Hs S H μ tb (S.pl.erase p) + ((μ / 3 : ℝ) : ℂ) • bx p S.J (S.Th μ tb p) := by
  rw [Hs, Hs, ← Finset.sum_erase_add _ (fun p => bx p S.J (S.Th μ tb p)) hp, smul_add, add_assoc]
theorem ev_Hs_emb (x : E) : ev (Hs S H μ tb S.pl) (emb x) = ev (H + S.Pen μ tb) x := by
  have z : ∀ p m, mv p none (some m) (emb x : Reg (Bx Pl Vv) E) = 0 := fun p m => by
    ext1 β
    rw [mv_ap, emb_ap, if_neg (c := Function.update β p (some m) = _) fun e => by simpa using congrFun e p]
    simp
  have : ∀ p, ev (bx p S.J (S.Th μ tb p)) (emb x) = ev (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J) x := fun p => by
    rw [← emb_sum (Pl := Pl) (Vv := Vv) _ (ev_zero' (S.J† ∘ₗ _ ∘ₗ S.J)), ← ev_amp, ev_tot p (S.Th_orth μ tb p),
      ev_bx p (S.Th_orth μ tb p), ev_cpl p (S.Th_orth μ tb p), psi']
    simp [z]
  rw [Hs, ev_add, ev_smul, ev_sum, ev_amp, emb_sum _ (ev_zero' _), ev_sub, ev_smul, ev_sum]
  simp [this]
theorem Hs_lift {𝒦 : Submodule ℂ E} (h1 : ∀ v ∈ 𝒦, H v ∈ 𝒦) (h2 : ∀ ω ∈ S.s, ∀ v ∈ 𝒦, S.Vc ω v ∈ 𝒦) :
    ∀ Ξ ∈ S.lift 𝒦, Hs S H μ tb S.pl Ξ ∈ S.lift 𝒦 := by
  intro Ξ hΞ
  have am : ∀ A : E →ₗ[ℂ] E, (∀ v ∈ 𝒦, A v ∈ 𝒦) → ∀ Ξ ∈ S.lift 𝒦, amp A Ξ ∈ S.lift 𝒦 := fun A h Ξ k β =>
    ⟨h _ (k β).1, fun n => by rw [amp_ap, (k β).2 n, map_zero]⟩
  have th : ∀ p, ∀ v ∈ 𝒦, (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J) v ∈ 𝒦 := fun p v hv => by
    simp only [Th, comp_apply, LinearMap.sum_apply, map_sum]
    exact 𝒦.sum_mem fun m _ => 𝒦.sum_mem fun ω hω => h2 ω (mem_filter.1 (mem_filter.1 (mem_filter.1 hω).1).1).1 v hv
  have pe : ∀ v ∈ 𝒦, (H + S.Pen μ tb) v ∈ 𝒦 := fun v hv => by
    rw [LinearMap.add_apply, Pen, LinearMap.sum_apply]
    exact 𝒦.add_mem (h1 v hv) (𝒦.sum_mem fun ω hω => 𝒦.smul_mem _ (h2 ω hω v hv))
  have cp := (S.lift 𝒦).smul_mem (((7 / 3 : ℝ)) : ℂ) ((S.lift 𝒦).sub_mem (S.Hp_lift h1 h2 μ tb Ξ hΞ) (am _ pe Ξ hΞ))
  rw [Hp, LinearMap.add_apply, add_sub_cancel_left, LinearMap.smul_apply, smul_smul, ← Complex.ofReal_mul,
    show 7 / 3 * (μ / 7) = μ / 3 by ring] at cp
  simp only [Hs, bx, sum_add_distrib, LinearMap.add_apply, LinearMap.smul_apply, smul_add]
  refine Submodule.add_mem _ (am _ (fun v hv => 𝒦.sub_mem (pe v hv) (𝒦.smul_mem _ ?_)) Ξ hΞ)
    (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) cp)
  · rw [LinearMap.sum_apply]; exact 𝒦.sum_mem fun p _ => th p v hv
  · rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun p _ => am _ (th p) _ fun β => ?_
    rw [mv_ap]; split_ifs with e
    · rw [← e, Function.update_eq_self]; exact hΞ β
    · exact ⟨𝒦.zero_mem, fun _ => rfl⟩
theorem epochU_ex (f : Bx Pl Vv → E → ℝ) (x : E) : (epochU S H P μ tb).ex f x
    = (dpU P.ν P.n P.n' P.R (Hs S H μ tb S.pl)).ex (fun _ Ξ => ∑ β, f (merge tb β) (Ξ β)) (emb x) := by
  simp only [epochU, mid, Prog.ex_bind, Prog.ex_one, Prog.ex_meas]; rfl
theorem epochU_wt (x : E) : (epochU S H P μ tb).wt x = (dpU P.ν P.n P.n' P.R (Hs S H μ tb S.pl)).wt (emb x) := by
  simp only [Prog.wt, epochU_ex, ← reg_norm]

variable (S H P) in
/-- e₀ ≼ H ≼ ν̄ − 2, at most ℓ places. -/
structure UOk : Prop where
  par : P.Hyp
  pos : Pos H
  lo : ∀ x, P.e0 * ‖x‖ ^ 2 ≤ ev H x
  le : ∀ x, ev H x ≤ (P.ν - 2) * ‖x‖ ^ 2
  places : (S.pl.card : ℝ) ≤ P.ℓ
variable (o : UOk S H P) {ch} {h : ℕ → Str → Dg} {k : ℕ}
include o
theorem UOk.μ0 : 0 < P.μ0 := by linarith [o.par.η0, o.par.ημ]
theorem UOk.range (hμ : 0 ≤ μ) {t : Finset Pl} (ht : t ⊆ S.pl) : Pos (Hs S H μ tb t) ∧
    (∀ Ξ, P.e0 * ‖Ξ‖ ^ 2 ≤ ev (Hs S H μ tb t) Ξ) ∧ ∀ Ξ, ev (Hs S H μ tb t) Ξ ≤ P.ν * ‖Ξ‖ ^ 2 := by
  have b : ∀ Ξ, ∑ β, ev H (Ξ β) ≤ ev (Hs S H μ tb t) Ξ ∧ ev (Hs S H μ tb t) Ξ ≤ ∑ β, ev H (Ξ β) + 2 * ‖Ξ‖ ^ 2 := fun Ξ => by
    have a1 := sum_le_sum fun p (_ : p ∈ t) => (bx_range p (J := S.J) (S.Th_orth μ tb p) Ξ).1
    have a2 := sum_le_sum fun p (_ : p ∈ t) => (bx_range p (J := S.J) (S.Th_orth μ tb p) Ξ).2
    have a3 := sum_le_sum_of_subset_of_nonneg ht fun p _ _ => tot_nonneg (S := S) (μ := μ) tb p Ξ
    have a4 := sum_nonneg fun p (_ : p ∈ S.pl) => tot_nonneg (S := S) (μ := μ) tb p Ξ
    have a5 := tot_le (S := S) (μ := μ) tb Ξ
    have a6 := sum_nonneg fun β (_ : β ∈ univ) => S.inact_nonneg μ tb (Ξ β)
    rw [sum_neg_distrib] at a1
    rw [← mul_sum] at a2
    rw [ev_Hs, sum_add_distrib]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a1 hμ, mul_le_mul_of_nonneg_left a2 hμ,
      mul_le_mul_of_nonneg_left a3 hμ, mul_nonneg hμ a4]
  refine ⟨⟨(amp_sym ((o.pos.add (S.pen_pos μ tb hμ)).sym.sub (sym_rsmul (Pos.sum _ fun p _ =>
    ((S.Th_orth μ tb p).sum univ).pos.conj _).sym _))).add (sym_rsmul (Finset.sum_induction _ IsSymmetric
    (fun _ _ => IsSymmetric.add) IsSymmetric.zero fun p _ => bx_sym p (S.Th_orth μ tb p)) _),
    fun Ξ => (sum_nonneg fun β _ => o.pos.nonneg _).trans (b Ξ).1⟩, fun Ξ => le_trans ?_ (b Ξ).1, fun Ξ => (b Ξ).2.trans ?_⟩
  · rw [reg_norm, mul_sum]; exact sum_le_sum fun β _ => o.lo _
  · have := sum_le_sum fun β (_ : β ∈ univ) => o.le (Ξ β)
    rw [← mul_sum, ← reg_norm] at this; linarith
theorem UOk.du (hμ : 0 ≤ μ) : DU (Hs S H μ tb S.pl) (2 * P.η + (3 / 4) ^ P.R) P.η (dpU P.ν P.n P.n' P.R (Hs S H μ tb S.pl)) :=
  have r := o.range tb hμ subset_rfl
  dpU_ok _ o.par.deph r.1 r.2.1 r.2.2
theorem UOk.hist (m0 : P.μ0 ≤ μ) (m1 : μ < 1) {e : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1) (Ξ : Reg (Bx Pl Vv) E) :
    ∑ β, ev (H + S.Pen (1.63 * μ) (merge tb β)) (Ξ β) ≤ (1 + 0.894 * P.η * P.ℓ / 4) * ev (Hs S H μ tb S.pl) Ξ
      + 0.894 * P.η * (P.ℓ + 1 / 12) * ‖Ξ‖ ^ 2 + P.ℓ / (0.894 * P.η) * ‖(e : ℂ) • Ξ - Hs S H μ tb S.pl Ξ‖ ^ 2
      + 5 / 3 / 1.0274 * (μ * ∑ p ∈ S.pl, (ev (rTU S H P μ tb e p) (psi p S.J (S.Th μ tb p) Ξ)
        - ∑ m, ev (rTU S H P μ tb e p) (amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ)))) := by
  have η0 := o.par.η0
  have hμ : 0 < μ := o.μ0.trans_le m0
  have ν0 : 0 < P.ν := by linarith [o.par.deph.ν2]
  have s0 : 0 < √(0.894 * P.η / (μ / 3)) := Real.sqrt_pos.2 (by positivity)
  have s2 : √(0.894 * P.η / (μ / 3)) ^ 2 = 0.894 * P.η / (μ / 3) := Real.sq_sqrt (by positivity)
  have s3 : 0.894 * P.η / (μ / 3) ≤ 0.0027 := by rw [div_le_iff₀ (by positivity)]; linarith [o.par.ημ]
  have one : ∀ p ∈ S.pl, 1.63 * μ * ‖psi p S.J (S.Th μ tb p) Ξ‖ ^ 2
      ≤ μ / 3 * (2 * ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ + ev (bx p S.J (S.Th μ tb p)) Ξ)
      + 0.894 * P.η / 12 * (μ * ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ)
      + (0.894 * P.η * (‖Ξ‖ ^ 2 + ev (Hs S H μ tb S.pl) Ξ / 4) + ‖(e : ℂ) • Ξ - Hs S H μ tb S.pl Ξ‖ ^ 2 / (0.894 * P.η))
      + 5 / 3 / 1.0274 * (μ * (ev (rTU S H P μ tb e p) (psi p S.J (S.Th μ tb p) Ξ)
        - ∑ m, ev (rTU S H P μ tb e p) (amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ)))) := fun p hp => by
    have r := o.range tb hμ.le (erase_subset p S.pl)
    have g := root2_gram ν0 r.1 r.2.2
    have t := placeU p (J := S.J) (S.Th_orth μ tb p) (μ' := μ / 3) (ν'' := 2 * √P.ν + 4 + 3) (e := e) (by positivity) s0
      (by positivity) (s2.trans_le s3) (B := root2 P.ν (Hs S H μ tb (S.pl.erase p))) (fun a b => by rw [g]; exact Hs_comm tb p a b)
      (Ξ := Ξ) (ϱ := (e : ℂ) • Ξ - Hs S H μ tb S.pl Ξ) (by
        rw [g, Hs_erase tb hp, LinearMap.add_apply, LinearMap.smul_apply]; abel) rfl
      (tstStd_near_ridge (by positivity) (Pos.gram _) (gram_le_one (rateS_con (by linarith [Real.sqrt_nonneg P.ν]) (by positivity)
        (by linarith) s0.le (Real.sqrt_le_one.2 (by linarith)) (fun x => (amp_le S.con _).trans (by
          rw [show x = pr x.fst x.snd from rfl, pin_adj, pr_norm]; exact le_add_of_nonneg_right (sq_nonneg _)))
        (tot_proj (S.Th_orth μ tb p)) (Dm_sym _ _) (Dm_le e0 e1 (Real.sqrt_pos.2 ν0) fun x => by
          rw [← ev_gram', g, Real.sq_sqrt ν0.le]; exact r.2.2 x))))
    change _ ≤ _ + _ * (ev (rTU S H P μ tb e p) _ - ∑ m, ev (rTU S H P μ tb e p) _) at t
    have q : ev (Hs S H μ tb (S.pl.erase p)) Ξ
        ≤ ev (Hs S H μ tb S.pl) Ξ + μ / 3 * ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ := by
      rw [Hs_erase tb hp, ev_add, ev_smul]
      linarith [mul_le_mul_of_nonneg_left (bx_range p (J := S.J) (S.Th_orth μ tb p) Ξ).1 (show 0 ≤ μ / 3 by positivity)]
    rw [g, mul_pow, s2] at t
    have t2 := mul_le_mul_of_nonneg_left t (show 0 ≤ μ / 3 by positivity)
    have e1 : ∀ x r : ℝ, μ / 3 * (0.894 * P.η / (μ / 3) * x + r / ((μ / 3) ^ 2 * (0.894 * P.η / (μ / 3))))
        = 0.894 * P.η * x + r / (0.894 * P.η) := fun x r => by field_simp
    rw [mul_add, mul_add, e1] at t2
    linarith [mul_le_mul_of_nonneg_left q η0.le]
  have pl := sum_le_sum one
  have a : ∀ p, ‖psi p S.J (S.Th μ tb p) Ξ‖ ^ 2
      = ∑ β, if β p = none then ev (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J) (Ξ β) else 0 := fun p => by
    rw [psi, ← mv_amp, ← mv_amp, mv_norm_self]
    simp only [ev_conj, ((S.Th_orth μ tb p).sum univ).ev_eq, amp_ap]
  have m := Finset.sum_le_sum fun β (_ : β ∈ univ) => S.pen_merge μ tb (1.63 * μ) β (Ξ β)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at m
  simp only [← a] at m
  have p0 := (o.range tb hμ.le subset_rfl).1.nonneg Ξ
  have c := mul_le_mul_of_nonneg_right o.places (show 0 ≤ 0.894 * P.η * (‖Ξ‖ ^ 2 + ev (Hs S H μ tb S.pl) Ξ / 4)
    + ‖(e : ℂ) • Ξ - Hs S H μ tb S.pl Ξ‖ ^ 2 / (0.894 * P.η) by positivity)
  have d := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (sum_nonneg fun β (_ : β ∈ univ) =>
    S.inact_nonneg μ tb (Ξ β))).trans (tot_le (S := S) (μ := μ) tb Ξ)) η0.le
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at pl
  simp only [← mul_sum, sum_add_distrib (s := S.pl)] at pl
  have v := ev_Hs (S := S) (H := H) (μ := μ) tb S.pl Ξ
  rw [sum_add_distrib] at v
  simp only [ev_add, Finset.sum_add_distrib (s := univ)]
  rw [div_mul_eq_mul_div P.ℓ, mul_div_assoc P.ℓ]
  linarith
/-- The rate step, for each input. -/
theorem UOk.epoch (hc : S.IsChains ch h k) (m0 : P.μ0 ≤ μ) (m1 : μ < 1) (x : E) :
    (‖x‖ ^ 2 - (epochU S H P μ tb).wt x) + (epochU S H P μ tb).ex (fun t y => ev (H + S.Pen (1.63 * μ) t) y) x
      ≤ ev (H + S.Pen μ tb) x + (2.25 * P.ℓ * P.η + (3 / 4) ^ P.R) * ‖x‖ ^ 2
        + 5 / 3 / 1.0274 * ∑ l ∈ Finset.range k, Game.diff (gameU S ch H P l 0 μ tb) x := by
  have hμ : 0 < μ := o.μ0.trans_le m0
  have η0 := o.par.η0
  have d := o.du tb hμ.le
  have t := Prog.ex_mono (dpU P.ν P.n P.n' P.R (Hs S H μ tb S.pl)) (emb x)
    (f := fun _ Ξ => ∑ β, ev (H + S.Pen (1.63 * μ) (merge tb β)) (Ξ β))
    (g := fun e Ξ => (1 + 0.894 * P.η * P.ℓ / 4) * ev (Hs S H μ tb S.pl) Ξ
      + 0.894 * P.η * (P.ℓ + 1 / 12) * ‖Ξ‖ ^ 2 + P.ℓ / (0.894 * P.η) * ‖(e : ℂ) • Ξ - Hs S H μ tb S.pl Ξ‖ ^ 2
      + 5 / 3 / 1.0274 * ∑ l ∈ Finset.range k, Game.diff (lastU S ch l μ tb (rTU S H P μ tb e)) Ξ) fun a => by
      simp only [← lastU_diff hc hμ.le]
      by_cases z : (dpU P.ν P.n P.n' P.R (Hs S H μ tb S.pl)).K a (emb x) = 0
      · simp [z, psi]
      · exact o.hist tb m0 m1 (d.out a _ z).1 (d.out a _ z).2 _
  simp only [Prog.ex_plus, Prog.ex_cmul, Prog.ex_sum] at t
  have d1 := d.wt_le (emb x)
  have d2 := d.en (emb x)
  have d3 := d.cap (emb x)
  have d4 := d.res (emb x)
  rw [emb_norm] at d1 d2 d3 d4
  rw [ev_Hs_emb] at d2 d4
  simp only [gameU, if_pos m1, mid, Game.diff_after, Prog.ex_bind, Prog.ex_one]
  rw [epochU_wt, epochU_ex, Prog.ex_sum]
  simp only [Prog.wt] at d1 d2 d3 ⊢
  have l1 := o.par.ℓ1
  have lη : 0 ≤ P.ℓ * P.η := by positivity
  have N0 := sq_nonneg ‖x‖
  have a1 := mul_le_mul_of_nonneg_left d1 (show 0 ≤ 0.894 * P.η * (P.ℓ + 1 / 12) by positivity)
  have a2 := mul_le_mul_of_nonneg_left d4 (show 0 ≤ P.ℓ / (0.894 * P.η) by positivity)
  rw [show ∀ y, P.ℓ / (0.894 * P.η) * (P.η ^ 2 / 2 * y) = 250 / 447 * (P.ℓ * P.η) * y from fun y => by field_simp; ring] at a2
  have a3 := mul_le_mul_of_nonneg_left d2 (show 0 ≤ 1 - 250 / 447 * (P.ℓ * P.η) by linarith [o.par.ℓη])
  have a4 := mul_le_mul_of_nonneg_left d3 (show 0 ≤ 250 / 447 * (P.ℓ * P.η) by positivity)
  have a5 := mul_le_mul_of_nonneg_left (show (dpU P.ν P.n P.n' P.R (Hs S H μ tb S.pl)).ex
    (fun _ y => ev (Hs S H μ tb S.pl) y) (emb x) ≤ 1.003 * ‖x‖ ^ 2 by
      linarith [mul_le_mul_of_nonneg_right (show 2 * P.η + (3 / 4) ^ P.R ≤ 0.003 by linarith [o.par.turns, o.par.ημ]) N0]) lη
  have a6 := mul_le_mul_of_nonneg_right l1 (mul_nonneg η0.le N0)
  have a7 := mul_nonneg lη N0
  linarith
theorem UOk.inv {𝒦 : Submodule ℂ E} (h1 : ∀ v ∈ 𝒦, H v ∈ 𝒦) (h2 : ∀ ω ∈ S.s, ∀ v ∈ 𝒦, S.Vc ω v ∈ 𝒦) (k : ℕ) :
    ∀ μ tb, 0 < μ → ∀ h, ∀ v ∈ 𝒦, (fillU S H P k μ tb).K h v ∈ 𝒦 ∧
      (S.ent tb → (fillU S H P k μ tb).K h v ≠ 0 → S.ent ((fillU S H P k μ tb).out h)) := by
  induction k with
  | zero => exact fun _ _ _ _ v hv => ⟨hv, fun e _ => e⟩
  | succ k ih =>
    intro μ tb hμ
    by_cases l : μ < 1
    · rw [fillU, if_pos l]
      rintro ⟨⟨⟨_, a⟩, β⟩, b⟩ v hv
      have m := (o.du tb hμ.le).inv _ (Hs_lift tb h1 h2) a _ (S.emb_lift hv) β
      have i := ih (1.63 * μ) (merge tb β) (by positivity) b _ m.1
      refine ⟨i.1, fun e ne => i.2 (fun p x hx => ?_) ne⟩
      have eβ : S.ent β := by
        by_contra n
        exact ne ((congrArg ((fillU S H P k (1.63 * μ) (merge tb β)).K b) (m.2 n)).trans (map_zero _))
      rcases Option.or_eq_some_iff.1 hx with hx | hx
      exacts [e p x hx, eβ p x hx.2]
    · rw [fillU, if_neg l]
      exact fun _ v hv => ⟨hv, fun e _ => e⟩
theorem UOk.epoch_wt (hμ : 0 < μ) (tb : Bx Pl Vv) (x : E) : (epochU S H P μ tb).wt x ≤ ‖x‖ ^ 2 := by
  rw [epochU_wt, ← emb_norm (Pl := Pl) (Vv := Vv)]; exact (o.du tb hμ.le).wt_le _
theorem UOk.wt (k : ℕ) : ∀ μ tb x, 0 < μ → (fillU S H P k μ tb).wt x ≤ ‖x‖ ^ 2 := by
  induction k with
  | zero => intro μ tb x _; simp [fillU, Prog.wt]
  | succ k ih =>
    intro μ tb x hμ
    rw [fillU]
    split_ifs
    · rw [Prog.wt, Prog.ex_bind]
      exact le_trans (Prog.ex_mono _ _ fun a => ih _ _ _ (by positivity)) (o.epoch_wt hμ tb x)
    · simp [Prog.wt]
theorem UOk.valid (hc : S.IsChains ch h k) (l j : ℕ) : ∀ μ tb, 0 < μ → Game.Valid (h l) (gameU S ch H P l j μ tb) := by
  induction j with
  | zero =>
    intro μ tb hμ; rw [gameU]; split_ifs
    · refine Game.Valid.after _ (fun x => ?_) fun e => lastU_valid hc l hμ.le tb (fun p => Pos.conj _ test_pos)
        fun p => avec_eff _ _
      rw [mid, Prog.wt, Prog.ex_bind, Prog.ex_one, ← emb_norm (Pl := Pl) (Vv := Vv)]; exact (o.du tb hμ.le).wt_le _
    · exact Game.valid_stop _
  | succ j ih =>
    intro μ tb hμ; rw [gameU]; split_ifs
    exacts [Game.Valid.after _ (o.epoch_wt hμ tb) fun t => ih _ t (by positivity), Game.valid_stop _]
theorem UOk.bound (hc : S.IsChains ch h k) (J : ℕ) : ∀ μ tb x, P.μ0 ≤ μ → 1 ≤ 1.63 ^ J * μ →
    (‖x‖ ^ 2 - (fillU S H P J μ tb).wt x) + (fillU S H P J μ tb).ex
      (fun t y => ev (H + ∑ ω ∈ S.s, S.Vc ω - ∑ ω ∈ S.s.filter (S.full t), S.Vc ω) y) x
      ≤ ev (H + S.Pen μ tb) x + J * (2.25 * P.ℓ * P.η + (3 / 4) ^ P.R) * ‖x‖ ^ 2
        + 5 / 3 / 1.0274 * ∑ j ∈ Finset.range J, ∑ l ∈ Finset.range k, Game.diff (gameU S ch H P l j μ tb) x := by
  have κ0 : 0 ≤ 2.25 * P.ℓ * P.η + (3 / 4) ^ P.R := by have := o.par.η0; have := o.par.ℓ1; positivity
  induction J with
  | zero =>
    intro μ tb x _ h
    simp [fillU, Prog.wt, S.pen_top μ tb (by simpa using h), add_sub_assoc]
  | succ J ih =>
    intro μ tb x hμ h
    have μ0' : 0 < μ := o.μ0.trans_le hμ
    rw [fillU]
    split_ifs with l
    · have e := o.epoch tb hc hμ l x
      have w := o.epoch_wt μ0' tb x
      have t := Prog.ex_mono_on (epochU S H P μ tb) x ⊤ (fun _ => trivial) fun t y _ =>
        ih (1.63 * μ) t y (by linarith) (by rw [← mul_assoc, ← pow_succ]; exact h)
      have g : ∀ j l', Game.diff (gameU S ch H P l' (j + 1) μ tb) x
          = (epochU S H P μ tb).ex (fun t y => Game.diff (gameU S ch H P l' j (1.63 * μ) t) y) x := fun j l' => by
        rw [gameU, if_pos l, Game.diff_after]
      simp only [Prog.ex_plus, Prog.ex_minus, Prog.ex_cmul, Prog.ex_sum, Prog.wt] at t e w
      simp only [Prog.wt, Prog.ex_bind, Finset.sum_range_succ' _ J, g]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left w (mul_nonneg (Nat.cast_nonneg J) κ0)]
    · have z : ∀ j l', Game.diff (gameU S ch H P l' j μ tb) x = 0 := fun j l' => by
        cases j <;> rw [gameU, if_neg l, Game.diff_stop]
      simp only [Prog.wt, Prog.ex_one, S.pen_top μ tb (not_lt.1 l), z, add_sub_assoc, Module.End.one_apply]
      have : 0 ≤ ((J + 1 : ℕ) : ℝ) * (2.25 * P.ℓ * P.η + (3 / 4) ^ P.R) * ‖x‖ ^ 2 := by positivity
      simp only [Finset.sum_const_zero]; linarith
/-- Fill from the empty table; each ω opens at most t places. -/
theorem UOk.spec (hc : S.IsChains ch h k) {t : ℝ} (t0 : 0 ≤ t) (hop : ∀ ω ∈ S.s, ((S.opens ω).card : ℝ) ≤ t) :
    FillSpec H S.Vc S.s S.full (P.μ0 * t + P.J * (2.25 * P.ℓ * P.η + (3 / 4) ^ P.R)) (fillU S H P P.J P.μ0 fun _ => none)
      fun x => 5 / 3 / 1.0274 * ∑ j ∈ Finset.range P.J, ∑ l ∈ Finset.range k,
        Game.diff (gameU S ch H P l j P.μ0 fun _ => none) x := by
  refine ⟨fun x => ?_, fun x => o.wt _ _ _ x o.μ0, fun 𝒦 h1 h2 h v hv => (o.inv h1 h2 _ _ _ o.μ0 h v hv).1⟩
  have b := o.bound hc P.J _ (fun _ => none) x le_rfl o.par.top
  have p := S.pen_le P.μ0 (fun _ => none) (mul_nonneg o.μ0.le t0) (fun ω hω => (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (le_trans (by exact_mod_cast Finset.card_filter_le _ _) (hop ω hω)) o.μ0.le)) x
  rw [ev_add] at b
  linarith

end QueryEngine
