import QuantumEngine.UnreadClockModel
/-! The theorem on the clock with no read (Val false), the mean over keys and the bound B. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

open Classical QueryEngine.LayerBudget
set_option synthInstance.maxSize 1024
attribute [local irreducible] Nest.prj Nest.H Nest.form Nest.prjT Nest.HT Nest.JT Nest.jT Eng.keptV
variable {σ : Sig} {Key : Type} [Fintype Key]
/-- 𝐄Γ'/e on the clock; the least value over a is (√(1.002 𝐄Γ) + √(x n))²/e. -/
def NumU.mainC (ν : NumU) (a x B : ℝ) : ℝ :=
  (1.002 * (1 + a) * (B + ν.n * ∑ i ∈ range ν.r, ν.cm i * (ν.Cd + i * ν.Ch)) + (1 + 1 / a) * x * ν.n) / ν.Q.e
structure RestC (π : Key → ℝ) (ν : NumU) (a x : ℝ) (I : Key → OneC σ) (bad : ∀ κ, (I κ).M.U → Prop)
    (p₀ : ∀ κ, Prog ℂ ((I κ).Big ν.r) (I κ).M.U) : Prop where
  ok : ∀ κ, (I κ).Ok ν.r ν.n ν.t ν.lb ν.cm ν.P x
  ha : ∀ κ, (I κ).a = a
  x0 : 0 ≤ x
  lam : ∀ κ, (I κ).lam = ν.Q.lam
  W : ∀ κ u, pj ((I κ).M.occ u) (I κ).φ ≠ 0 → ¬ bad κ u → (I κ).M.W u
  hb : ∑ κ, π κ * ((I κ).inst.b (bad κ) / ν.n) ≤ ν.Xb
  n0 : 0 < ν.n
  par : ν.Q.Hyp ν.P
  δ1 : ν.Q.δ < 1
  c0 : 0 < ν.Q.c0 ν.P ν.t
  entry : AdvIn π (fun κ => (I κ).inst) ν.cm ν.r ν.n ν.Cd ν.Ch
  fill : |∑ κ, π κ * (grid ν.P.J ν.lb (((I κ).eng ν.r).gameV ν.P (p₀ κ))).diff 1| ≤ ν.Cf
  find : ∑ κ, π κ * (((I κ).eng ν.r).findV ν.P (p₀ κ)).pr
    (fun o => (I κ).M.CoT o.1 o.2.1 o.2.2 ∨ (I κ).M.CoB o.1 o.2.1 o.2.2) 1 ≤ ν.Xc
abbrev Eng.sigV {E F U Ω Pl Vv Str Dg O : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype U] (M : Eng E F U Ω Pl Vv Str Dg O)
    (P : UP) (Q : EU) (n : ℝ) : ℝ := ‖M.keptV P Q n‖ ^ 2
def OneC.Gam (I : OneC σ) (n : ℕ) (x : ℝ) : ℝ := 1.002 * (1 + I.a) * I.inst.P.Gam I.φ + (1 + 1 / I.a) * x * n
theorem OneC.Ok.gam {I : OneC σ} {r n t lb cm P x} (o : I.Ok r n t lb cm P x) (x0 : 0 ≤ x) (Θ : I.M.U → Prop) :
    (∑ u, if Θ u then 1.002 * (1 + I.a) * ev (I.ops.Fs u) (pj (I.M.occ u) I.φ)
      + (1 + 1 / I.a) * x * ‖pj (I.M.occ u) I.φ‖ ^ 2 else 0) ≤ I.Gam n x := by
  have a0 := o.a0
  have w := o.wt
  simp only [o.ψ_norm] at w
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left w (by positivity)))
  rw [Ops.Gam, mul_sum, mul_sum]
  refine le_trans (sum_le_sum fun u _ => ?_) sum_add_distrib.le
  split_ifs
  · exact le_rfl
  · exact add_nonneg (mul_nonneg (by positivity) ((o.ops.Fs_pos u).nonneg _)) (by positivity)
theorem OneC.Ok.Gam0 {I : OneC σ} {r n t lb cm P x} (o : I.Ok r n t lb cm P x) (x0 : 0 ≤ x) : 0 ≤ I.Gam n x :=
  le_trans (by simp) (o.gam x0 fun _ => False)
theorem OneC.fit {r t : ℕ} {cm : ℕ → ℝ} {P : UP} (c : ∀ i, 0 < cm i) (h : P.Hyp) :
    ∃ Φ : FPar, ∀ (I : OneC σ) n lb x, I.Ok r n t lb cm P x → I.inst.Ok cm Φ r n t lb 0 := by
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨n, C, p⟩ := fillPar_ex (ν := ∑ i ∈ range r, cm i) (ζ := 1) (N := P.ℓ + t + 1) (N' := t + 1)
    (sum_nonneg fun i _ => (c i).le) one_pos le_rfl (by linarith) (by linarith [h.ℓ1])
  exact ⟨⟨_, _, _, _, _, n, C⟩, fun I _ _ _ o => ⟨o.hyp, o.ops, ⟨p, (zero_add _).le, o.places.trans (by
    show _ ≤ P.ℓ + t + 1; linarith), by show _ ≤ (t : ℝ) + 1; linarith⟩, o.unit, le_rfl, o.sy⟩⟩
theorem OneC.Ok.programs {I : OneC σ} {r n t lb cm P x} (o : I.Ok r n t lb cm P x) {Q : EU} (hQ : Q.Hyp P) (n0 : 0 < n) :
    ((I.inst.P.entryD cm r n).Valid I.M.hd ∧ (I.inst.P.entryH cm r n).Valid I.M.h) ∧
    ∀ p₀, p₀ = (I.eng r).priorV P Q n ∨ p₀ = (I.eng r).priorOneCopy P Q n →
      (grid P.J lb ((I.eng r).gameV P p₀)).Valid I.M.h ∧ ∀ c, ((I.eng r).findV P p₀).wt c ≤ ‖c‖ ^ 2 := by
  obtain ⟨Φ, f⟩ := OneC.fit (σ := σ) (r := r) (t := t) o.cm0 o.par
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  refine ⟨(f _ _ _ _ o).entry_valid, fun p₀ e => ?_⟩
  have w : ∀ c, p₀.wt c ≤ ‖c‖ ^ 2 := by
    rcases e with rfl | rfl
    exacts [(o.eng.prior hQ n1 o.wt (by positivity) fun s => gain_le hQ.m0 s (o.eng.kept_le hQ n1 o.wt) _).1,
      (o.eng.prior1 hQ n1 o.wt).1]
  exact ⟨grid_valid (o.eng.valid w), fun c => (o.eng.find_wt c).trans (w c)⟩
namespace RestC
variable {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : NumU} {a x : ℝ} {I : Key → OneC σ}
  {bad : ∀ κ, (I κ).M.U → Prop}
  {B : ℝ} (f1 : ∀ κ, (I κ).inst.P.F1 (I κ).φ ≤ B)
section any
variable {p₀ : ∀ κ, Prog ℂ ((I κ).Big ν.r) (I κ).M.U} (h : RestC π ν a x I bad p₀)
include h
theorem n1 : (0 : ℝ) < ν.n := by exact_mod_cast h.n0
theorem cov (κ u) (ne : ((I κ).eng ν.r).ψ u ≠ 0) (d : ¬ bad κ u) : ((I κ).eng ν.r).Cover 0 u :=
  (h.ok κ).cover (h.W κ u ((h.ok κ).occurs ne) d)
theorem low (κ) (Θ' : (I κ).M.U → Prop) : (1 - ν.Q.δ) * ((I κ).inst.b Θ' - (I κ).Gam ν.n x / ν.Q.e)
    ≤ ν.n * (1 + ν.Q.e / ν.Q.lam) * ((I κ).eng ν.r).sigV ν.P ν.Q ν.n := by
  have k := (h.ok κ).eng.low h.par h.n1 Θ' _ fun u _ => h.lam κ ▸ (h.ok κ).start u
  have := h.n1; have := h.par.e0; have := h.par.lam
  rw [← mul_div_assoc, div_le_iff₀' (by positivity), (h.ok κ).b_eq] at k
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right ((h.ok κ).gam h.x0 _) h.par.e0.le) _)
    (sub_pos.2 h.δ1).le) k
include π0 π1
theorem mean {W : Key → ℝ} {cap : ℝ} (c0 : 0 ≤ cap) (a' : ∀ κ, ν.Q.c0 ν.P ν.t * W κ
    ≤ ((I κ).eng ν.r).hashV ν.P (p₀ κ) ν.lb 1 + cap * (((I κ).eng ν.r).b (bad κ) / ν.n + ν.Q.δ)) :
    ν.Q.c0 ν.P ν.t * ∑ κ, π κ * W κ ≤ ν.hash + cap * (ν.Xb + ν.Q.δ) := by
  obtain ⟨b1, b2⟩ := mean_grid (J := ν.P.J) (lb := ν.lb) h.fill
  have c : ∑ κ, π κ * (((I κ).eng ν.r).findV ν.P (p₀ κ)).pr (fun o => ((I κ).eng ν.r).Co o.1 o.2.1 o.2.2) 1 ≤ ν.Xc := h.find
  have d := mul_le_mul_of_nonneg_left h.hb c0
  have k := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (a' κ) (π0 κ)
  simp only [fun κ => (h.ok κ).b_eq, Eng.hashV, grid_diff, mul_add (π _), sum_add_distrib, mul_left_comm (π _), ← mul_sum,
    ← sum_mul, π1, one_mul] at k
  rw [NumU.hash]
  linarith
include f1
theorem main : (∑ κ, π κ * (I κ).Gam ν.n x) / ν.Q.e ≤ ν.mainC a x B := by
  obtain ⟨k0⟩ : Nonempty Key := by
    by_contra c; rw [not_nonempty_iff] at c; simp at π1
  obtain ⟨Φ, f⟩ := OneC.fit (σ := σ) (r := ν.r) (t := ν.t) (h.ok k0).cm0 (h.ok k0).par
  have a0 := h.ha k0 ▸ (h.ok k0).a0
  refine div_le_div_of_nonneg_right ?_ h.par.e0.le
  simp only [OneC.Gam, h.ha, mul_add (π _), sum_add_distrib, mul_left_comm (π _) (1.002 * (1 + a)), ← mul_sum, ← sum_mul, π1, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (gam_mean (fun κ => f _ _ _ _ (h.ok κ)) π0 π1 h.n0 f1 h.entry) (by positivity)) le_rfl
end any
include π0 π1
section amp
variable (h : RestC π ν a x I bad fun κ => ((I κ).eng ν.r).priorV ν.P ν.Q ν.n) (hC : 1 ≤ ν.Q.C) {y : ℝ}
  (hy : ν.n * (1 + ν.Q.e / ν.Q.lam) ≤ y) (a1 : ν.a y ≤ 1 / 4)
include h hC hy a1
theorem core : ∑ κ, π κ * min 1 (y * ((I κ).eng ν.r).sigV ν.P ν.Q ν.n) ≤ ν.ph y := by
  have := h.n1; have := h.par.e0; have := h.par.lam
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have m1 : (1 : ℝ) ≤ ν.Q.m := by exact_mod_cast h.par.m0
  have a0 : 0 < ν.a y := div_pos (by nlinarith) (by positivity)
  have e : ν.a y * y = (4 * ν.Q.m ^ 2 - 1) / 3 := by rw [NumU.a]; field_simp
  have l := fun κ => (h.ok κ).eng.kept_le h.par h.n1 (h.ok κ).wt
  rw [NumU.ph, le_div_iff₀' (mul_pos h.c0 (sub_pos.2 (pow_lt_one₀ (by nlinarith) (by nlinarith) (by omega)))), mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h.c0.le) (h.mean π0 π1 (by positivity) fun κ =>
    ((h.ok κ).eng.prior h.par h.n1 (h.ok κ).wt (by positivity) (gain_lin h.par.m0 (l κ) e _)).2 _ (h.cov κ))
  rw [mul_sum]
  refine sum_le_sum fun κ _ => ?_
  rw [mul_left_comm, (h.ok κ).eng.amp_wt h.par h.n1 (h.ok κ).wt]
  exact mul_le_mul_of_nonneg_left (gain_conc h.par.m0 (l κ) e _ (sq_nonneg _) y0 a1) (π0 κ)
omit π0 π1 hC a1 in
theorem key (κ) (Θ' : (I κ).M.U → Prop) : (I κ).inst.p Θ'
    ≤ (I κ).Gam ν.n x / ν.Q.e + min 1 (y * ((I κ).eng ν.r).sigV ν.P ν.Q ν.n) / (1 - ν.Q.δ) := by
  have d0 : 0 ≤ ν.Q.δ := le_trans (by positivity) h.par.err
  have d1 := sub_pos.2 h.δ1
  rw [← sub_le_iff_le_add', le_div_iff₀' d1]
  have e0 := div_nonneg ((h.ok κ).Gam0 h.x0) h.par.e0.le
  have p1 : (I κ).inst.p Θ' ≤ 1 := ((pj_proj _).le _).trans_eq (h.ok κ).unit
  have pb : (I κ).inst.p Θ' ≤ (I κ).inst.b Θ' := Ops.p_le (P := (I κ).inst.P) (Φ := ⟨0, 0, 0, 0, 0, 0, 0⟩) _ _
  exact le_min ((mul_le_mul_of_nonneg_left ((sub_le_self _ e0).trans p1) d1.le).trans (by linarith))
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right pb _) d1.le).trans ((h.low κ _).trans
      (mul_le_mul_of_nonneg_right hy (sq_nonneg _))))
include f1
theorem bound (Θ : ∀ κ, (I κ).M.U → Prop) : ∑ κ, π κ * (I κ).inst.p (Θ κ) ≤ ν.mainC a x B + ν.ph y / (1 - ν.Q.δ) := by
  refine le_trans ?_ (add_le_add (h.main π0 π1 f1) (div_le_div_of_nonneg_right (h.core π0 π1 hC hy a1) (sub_pos.2 h.δ1).le))
  rw [sum_div, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun κ _ => ?_
  rw [mul_div_assoc, mul_div_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h.key hy κ _) (π0 κ)
theorem fixed [Unique Key] (Θ : ∀ κ, (I κ).M.U → Prop) (small : ν.ph y < 1) : (I default).inst.b (Θ default)
    ≤ ν.mainC a x B + ν.n * (1 + ν.Q.e / ν.Q.lam) * ν.ph y / y / (1 - ν.Q.δ) := by
  have b := h.core π0 π1 hC hy a1
  have g := h.main π0 π1 f1
  have := h.n1; have := h.par.e0; have := h.par.lam
  rw [Fintype.sum_unique] at π1 b g
  rw [π1, one_mul] at b g
  refine le_trans ?_ (add_le_add g le_rfl)
  rw [← sub_le_iff_le_add', le_div_iff₀' (sub_pos.2 h.δ1), mul_div_assoc]
  refine (h.low default _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [le_div_iff₀' (lt_of_lt_of_le (by positivity) hy)]
  exact (min_le_iff.1 b).resolve_left (not_le.2 small)
end amp
end RestC
theorem OneC.Ok.f1_bound {I : OneC σ} {r n t lb cm P x} (o : I.Ok r n t lb cm P x) [Nonempty σ.Val] {q qc Q : ℕ} {ϖ : ℕ → ℕ} {rb : ℝ}
    (hR : I.R = qc + rb) {c : ℕ → ℝ} (Λ : Labels I.𝒜 I.M.Lab c) (hl : Λ.lab = I.M.lab) {𝒵 : Finset σ.Pt}
    (few : I.L.Bud 𝒵 q qc Q) (hw : ∀ t a, (𝒵 ∩ I.𝒜.asks t a).card ≤ ϖ t) (hd : q ≤ I.d * I.g ^ 2) {kn : ℕ}
    (hk : ∀ j, (univ.filter fun s => I.sg.v s = j).card ≤ kn) (hz : ∀ z a, I.M.shows z a → z ∈ 𝒵)
    (hs : ∀ a, ((univ.filter fun z => I.M.shows z a).card : ℝ) ≤ rb) (Sr : σ.Pt → Finset σ.Val)
    (sub : ∀ z Z, I.M.ok Z (I.M.lvl z) ⊆ Sr z) (S8 : ∀ z ∈ 𝒵, dens Sr z ≤ 1 / 8) {θ qh μ μ' : ℝ} (θ0 : 0 ≤ θ)
    (hθ : ∀ Z i, I.α Z i * I.τβ Z i * dens (I.M.ok Z) i ≤ θ)
    (hq : ∑ j, ((min q (∑ s ∈ range (I.sg.tj j), ϖ s) : ℕ) : ℝ) ≤ (I.sg.n + 1) * qh) (hq2 : q ≤ 2 * qh)
    (m : Mu 𝒵 Sr I.M.shows qh qc (fun z Z => I.α Z (I.M.lvl z)) μ)
    (m' : Mu 𝒵 Sr I.M.shows qh qc (fun z Z => I.α Z (I.M.lvl z) * I.τ Z (I.M.lvl z) * I.ν) μ') :
    I.inst.P.F1 I.φ ≤ 1.0274 * (θ * (2 * I.d * I.g + √(qc + rb)) ^ 2 + 4.05 * (I.sg.n + 1) ^ 2 * μ' ^ 2 / I.ν
      + (I.sg.n + 1) * kn * (∑ s ∈ range I.𝒜.q, c (s + 1) ^ 2) * (2 * μ ^ 2)) := by
  have h := o.hyp
  have α0 : ∀ Z i, 0 ≤ I.α Z i := fun Z i => zero_le_one.trans (o.α1 Z i).le
  obtain ⟨M, 𝒜, d, L, sg, R, g, wt, ν, e0, lam, a, α, G, τ, τβ⟩ := I
  obtain rfl : R = qc + rb := hR
  have kk := clock_forks_sites L sg Λ few hw wt hd (fun z Z => M.ok Z (M.lvl z)) (fun _ _ => h.ok_ne _ _) Sr sub S8 M.site M.shows
    (fun z Z b k => ⟨k.2, by
      have q := h.only _ _ _ k.1 k.2
      have := h.zero _ _ _ k.1 _ q.1
      rwa [Data.coin, q.2] at this⟩)
    (fun a => le_trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn Subtype.val (fun β h => by simpa using h)
      Subtype.val_injective.injOn)) (hs a)) (fun z Z => α Z (M.lvl z)) (fun z Z => τ Z (M.lvl z)) (fun z Z => τβ Z (M.lvl z))
    (fun _ _ => α0 _ _) (fun _ _ => o.τ0 _ _) (fun _ _ => o.τβ0 _ _) θ0 o.ν0 (fun z _ Z => hθ _ _) hk hq hq2 m m'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left kk (by norm_num))
  rw [Ops.F1, ← Finset.sum_subset (subset_univ 𝒵) fun z _ n => Finset.sum_eq_zero fun Z _ => by
    rw [pj_false fun b k => n (hz _ _ k.1.2)]; simp, ← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Z _ => ?_
  rw [mul_left_comm, ← pj_mul, Module.End.mul_apply]
  unfold Labels.M
  rw [hl]
  refine mul_le_mul_of_nonneg_left ((o.ft β Z _).2.1.trans (mul_le_mul (by norm_num) (le_of_eq ?_)
    ((Line.filt_pos _ _ _ (o.τ0 _ _)).nonneg _) (by norm_num))) (α0 _ _)
  simp only [cfilt, Line.ev_filt, (pj_proj _).ap]

end QueryEngine
