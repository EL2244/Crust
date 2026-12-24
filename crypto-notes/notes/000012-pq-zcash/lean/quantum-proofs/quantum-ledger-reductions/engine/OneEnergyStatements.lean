import QuantumEngine.OneEnergyKeyMean
/-! One energy, no nesting: cover, start, programs, dephasing, epoch and cut, and the bound nest_theorem. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
open QueryEngine Classical
noncomputable section
namespace EngineResults
set_option synthInstance.maxSize 1024
attribute [local irreducible] Nest.prj Nest.H Nest.J Nest.j Nest.form
variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section one
variable {σ : Sig} {I : One σ} {r n t lb : ℕ} {cm : ℕ → ℝ} {P : UP} (o : I.Ok r n t lb cm P)
include o
/-- The energy is the stated form on 𝓔_u, lies between e₀ and ν̄ − 2, and j is an isometry into 𝓔_u. -/
theorem nest_energy (u : I.M.U) : (∀ x ∈ (I.nest r u).sp, ev (I.nest r u).H x = I.ν * ev (I.X0 u) x.fst
      + ∑ i, (I.ν * ‖(1 - (I.nest r u).P i) (x.snd i)‖ ^ 2 + I.G u.2.2 i * ‖x.snd i‖ ^ 2) + I.e0 * ‖x‖ ^ 2) ∧
    (∀ x, P.e0 * ‖x‖ ^ 2 ≤ ev (I.nest r u).H x ∧ ev (I.nest r u).H x ≤ (P.ν - 2) * ‖x‖ ^ 2) ∧
    ∀ χ, pj (I.M.has u) χ = χ → (I.nest r u).j χ ∈ (I.nest r u).sp ∧ ‖(I.nest r u).j χ‖ ^ 2 = ‖χ‖ ^ 2 :=
  ⟨fun x m => by rw [Nest.ev_H, Nest.prj_fix m, (o.nest u).ev_form]; rfl, fun x => ⟨(o.eng.fill u).lo x, (o.eng.fill u).le x⟩,
    fun _ h => ⟨(o.nest u).j_mem h, (o.nest u).j_norm h⟩⟩
/-- Cover, for tables whose entries are chains of the supply. -/
theorem nest_cover {u : I.M.U} (w : I.M.W u) (tb : Bx I.M.Pl I.M.Vv) (ent : (I.M.supply u).ent tb) :
    ∀ x ∈ (I.nest r u).sp, ‖x‖ ^ 2 ≤ ev ((I.nest r u).H + ((I.eng r).s u).S.Pen 1 tb) x
      + ∑ b, if I.M.CoT u tb b ∨ I.M.CoB u tb b then ‖pj (fun b' => b' = b) x.fst‖ ^ 2 else 0 := fun x m => by
  have := o.cover w tb ent x m
  rw [FillIn.after, add_sub_assoc, ← Supply.pen_top _ 1 tb le_rfl, zero_mul, add_zero] at this
  refine this.trans_eq (congrArg₂ (· + ·) rfl (sum_congr rfl fun b _ => ?_))
  rw [One.Fd_norm]; exact if_congr Iff.rfl rfl rfl
/-- Start with Cut: the weight flagged by Cut, Γ' = 1.002 Γ + ν x_Θ; and the two bounds on x_Θ. -/
theorem nest_start {Q : EU} (hQ : Q.Hyp P) (l : I.lam = Q.lam) (n0 : 0 < n) (Θ : I.M.U → Prop) :
    (1 - Q.δ) * ((I.inst.b Θ - I.Gam Θ / Q.e) / (n * (1 + Q.e / Q.lam))) ≤ ‖(I.eng r).keptV P Q n‖ ^ 2 ∧
    ((∀ u, Θ u → I.M.valid u = ∅) → I.xT Θ = 0) ∧ (I.S.o → ∀ hit : I.M.U × (Fin σ.k → σ.K) → Prop,
      (∀ u, Θ u → ∀ Ω ∈ I.M.valid u, hit (u, Ω)) → I.xT Θ ≤ n * (I.S.peek n).pr hit I.φ) := by
  have := hQ.e0; have := hQ.lam
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (sub_nonneg.2 hQ.δ1))
    (o.eng.low hQ (by exact_mod_cast n0) Θ _ fun u _ => l ▸ o.start u), o.xT_zero, fun c => o.xT_le c n0 Θ⟩
  rw [o.b_eq]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (o.gam Θ) hQ.e0.le) _
/-- The entry games, the game of Fill and Find are valid after both starts. -/
theorem nest_programs {Q : EU} (hQ : Q.Hyp P) (n0 : 0 < n) :
    ((I.inst.P.entryD cm r n).Valid I.M.hd ∧ (I.inst.P.entryH cm r n).Valid I.M.h) ∧
    ∀ p₀, p₀ = (I.eng r).priorV P Q n ∨ p₀ = (I.eng r).priorOneCopy P Q n →
      (grid P.J lb ((I.eng r).gameV P p₀)).Valid I.M.h ∧ ∀ c, ((I.eng r).findV P p₀).wt c ≤ ‖c‖ ^ 2 := o.programs hQ n0
end one

/-- Dephase on the plane of the eigenvalue λ = ν̄σ ≥ e₀, from the vector with coordinates x, of weight
pln σ x.  R + 1 measurements; (3/4)^99 < 2^(−40).  Returning histories have 0 ≤ e' ≤ 1. -/
theorem nest_dephase {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) {ν e0 η : ℝ} {n n' : ℕ} (R : ℕ)
    (p : DPar ν e0 η n n') : (∀ h y, (dph ι Y ν n n' R).K h y ≠ 0 → 0 ≤ (dph ι Y ν n n' R).out h ∧ (dph ι Y ν n n' R).out h ≤ 1) ∧
    ∃ r : (dph ι Y ν n n' R).H → ℝ → ℂ × ℂ → ℂ, (∀ h (σ : ℝ) v, (ι† ∘ₗ Y ∘ₗ ι) v = (σ : ℂ) • v → ∀ x : ℂ × ℂ,
      (dph ι Y ν n n' R).K h (x.1 • (1 - Y) (ι v) + x.2 • Y (ι v)) = r h σ x • v) ∧
    ∀ σ, 0 ≤ σ → σ ≤ 1 → e0 ≤ ν * σ → ∀ x, ∑ h, ‖r h σ x‖ ^ 2 ≤ pln σ x ∧
      pln σ x - ∑ h, ‖r h σ x‖ ^ 2 + ν * σ * ∑ h, ‖r h σ x‖ ^ 2 ≤ (min (ν * σ) 1 + (2 * η + (3 / 4) ^ R)) * pln σ x ∧
      ∑ h, ‖r h σ x‖ ^ 2 * ((dph ι Y ν n n' R).out h - ν * σ) ^ 2 ≤ η ^ 2 * (1 + ν * σ) / 2 * pln σ x :=
  ⟨dph_out (by linarith [p.ν2]) n n' R, dph_spec hι hY R p.ν2 p.two p.win p.η1 p.back⟩
/-- Epoch, for every input x, with ℓη ≤ 1.
5/(3·1.0274) < 1.63; the games are collapsing games. -/
theorem nest_epoch {Ω Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
    {S : Supply E F Ω Pl Vv} {ch : Chains Pl Vv Str Dg} {H : E →ₗ[ℂ] E} {P : UP} (o : UOk S H P) {h : ℕ → Str → Dg} {k : ℕ}
    (hc : S.IsChains ch h k) {μ : ℝ} (m0 : P.μ0 ≤ μ) (m1 : μ < 1) (tb : Bx Pl Vv) :
    (∀ l, Game.Valid (h l) (gameU S ch H P l 0 μ tb)) ∧ ∀ x,
    (‖x‖ ^ 2 - (epochU S H P μ tb).wt x) + (epochU S H P μ tb).ex (fun t y => ev (H + S.Pen (1.63 * μ) t) y) x
      ≤ ev (H + S.Pen μ tb) x + (2.25 * P.ℓ * P.η + (3 / 4) ^ P.R) * ‖x‖ ^ 2
        + 5 / 3 / 1.0274 * ∑ l ∈ range k, Game.diff (gameU S ch H P l 0 μ tb) x :=
  ⟨fun l => o.valid hc l 0 μ tb (o.μ0.trans_le m0), o.epoch tb hc m0 m1⟩
/-- Cut.  The window has N + N₁ + 1 terms, N ≤ 8(N₁ + 1); the estimation is an isometry and the flag's
effect is the function share of ι†Yι. -/
theorem nest_cut {Q : EU} {P : UP} (h : Q.Hyp P) {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) :
    (∀ x, ‖Q.est ι Y x‖ ^ 2 = ‖x‖ ^ 2) ∧ ∃ f : ℝ → ℝ,
      IsFn (ι† ∘ₗ Y ∘ₗ ι) (fun σ => f σ) ((Q.est ι Y)† ∘ₗ flag ((Q.θ1 + Q.θ2) / 2) Q.n ∘ₗ Q.est ι Y) ∧ ∀ σ, 0 ≤ σ → σ ≤ 1 →
      0 ≤ f σ ∧ (σ ≤ Real.sin Q.θ1 ^ 2 → 1 - 36 * Real.exp (-(Q.N * (Q.θ2 - Q.θ1))) ≤ f σ) ∧
      (Real.sin Q.θ2 ^ 2 ≤ σ → f σ ≤ 36 * Real.exp (-(Q.N * (Q.θ2 - Q.θ1)))) :=
  ⟨EU.est_norm h hι hY, _, EU.kept_fn hι hY, fun _ => share_spec h.θ0 h.θ12 h.θ2 h.dir h.len h.two⟩
/-- The chosen α_i, G_i: G + λ₀ = (1+λ₀)α + [i=1]/α and α(G+λ₀)/ν = (√ε + √((1+λ₀)/ν))² + [i=1]/ν. -/
theorem nest_weights {ν ε lam x α G : ℝ} (ν0 : 0 < ν) (ε0 : 0 < ε) (l0 : 0 < lam) (hα : α = 1 + √(ν * ε / (1 + lam)))
    (hG : G = 1 + ν * ε / (α - 1) + x / α) : 1 < α ∧ α * (G + lam) / ν = (√ε + √((1 + lam) / ν)) ^ 2 + x / ν :=
  weightsU ν0 ε0 l0 hα hG

section keys
variable {σ : Sig} {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : NumU}
  {I : Key → One σ} {Θ bad : ∀ κ, (I κ).M.U → Prop} {B : ℝ} (f1 : ∀ κ, (I κ).inst.P.F1 (I κ).φ ≤ B)
include π0 π1 f1
/-- The one-energy bound with a linear Amp: p ≤ 𝐄Γ'/e + p_h/(1−δ), y ≥ n(1 + e/λ₀), with δ_W and unamplified hits. -/
theorem nest_theorem (h : RestU π ν I Θ bad fun κ => ((I κ).eng ν.r).priorV ν.P ν.Q ν.n) (hC : 1 ≤ ν.Q.C) {y : ℝ}
    (hy : ν.n * (1 + ν.Q.e / ν.Q.lam) ≤ y) (a1 : ν.a y ≤ 1 / 4) :
    ∑ κ, π κ * (I κ).inst.p (Θ κ) ≤ ν.main B + ν.ph y / (1 - ν.Q.δ) := h.bound π0 π1 f1 hC hy a1
/-- Hits with Peek under Amp: Θ' has only hits as valid words (take Θ empty and xT = 0 in h); y' = νn/e. -/
theorem nest_hits (h : RestU π ν I Θ bad fun κ => ((I κ).eng ν.r).priorV ν.P ν.Q ν.n) (hC : 1 ≤ ν.Q.C) {y : ℝ}
    (hy : ν.n * (1 + ν.Q.e / ν.Q.lam) ≤ y) (a1 : ν.a y ≤ 1 / 4) (Θ' : ∀ κ, (I κ).M.U → Prop) (c : ∀ κ, (I κ).S.o)
    {νm b Xh : ℝ} (ν0 : 0 < νm) (t1 : ∀ κ, (I κ).ν ≤ νm) (hit : ∀ κ, (I κ).M.U × (Fin σ.k → σ.K) → Prop)
    (hh : ∀ κ u, Θ' κ u → ∀ Ω ∈ (I κ).M.valid u, hit κ (u, Ω)) {m : ℕ} (hm : 0 < m)
    (e : b = (4 * m ^ 2 - 1) / (3 * (νm * ν.n / ν.Q.e))) (b1 : b ≤ 1 / 4)
    (hX : ∑ κ, π κ * ((I κ).S.peekA ν.n (I κ).φ (hit κ) m).pr (hit κ) 1 ≤ Xh) :
    ∑ κ, π κ * (I κ).inst.p (Θ' κ) ≤ ν.main B + Xh / (b * (1 - 1.1 * b)) + ν.ph y / (1 - ν.Q.δ) :=
  h.hits π0 π1 f1 hC hy a1 Θ' c ν0 t1 hit hh hm e b1 hX
/-- No key. -/
theorem nest_fixed [Unique Key] (h : RestU π ν I Θ bad fun κ => ((I κ).eng ν.r).priorV ν.P ν.Q ν.n) (hC : 1 ≤ ν.Q.C) {y : ℝ}
    (hy : ν.n * (1 + ν.Q.e / ν.Q.lam) ≤ y) (a1 : ν.a y ≤ 1 / 4) (small : ν.ph y < 1) : (I default).inst.b (Θ default)
      ≤ ν.main B + ν.n * (1 + ν.Q.e / ν.Q.lam) * ν.ph y / y / (1 - ν.Q.δ) := h.fixed π0 π1 f1 hC hy a1 small
/-- One copy of the state, no Amp. -/
theorem nest_advice (h : RestU π ν I Θ bad fun κ => ((I κ).eng ν.r).priorOneCopy ν.P ν.Q ν.n) : ∑ κ, π κ * (I κ).inst.b (Θ κ)
    ≤ ν.main B + ν.n * (1 + ν.Q.e / ν.Q.lam) * (ν.hash + ν.Xb + ν.Q.δ) / (ν.Q.c0 ν.P ν.t * (1 - ν.Q.δ)) := h.advice π0 π1 f1
end keys
/-- In the two-oracle model with 1.0274; 1.002 · 1.0274 < 1.03. -/
theorem nest_F1 {W X Y Pt K Rs Pl : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
    [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
    [Nonempty Y] [LinearOrder X] [Nonempty Rs] {pl : X → Pl} {𝒯 : Two W X Y Pt (Vl K k Rs)} {Γ : ℕ} {β : Bg} {U : Use 𝒯 pl Γ β}
    {ν e0 lam e cb : ℝ} {α G : U.M.Lab → ℕ → ℝ} (p : U.Pay α e cb) {r n t lb : ℕ} {cm : ℕ → ℝ} {P : UP}
    (o : (U.one ν e0 lam α G).Ok r n t lb cm P) :
    (U.one ν e0 lam α G).inst.P.F1 𝒯.comp.φ ≤ 1.0274 * (β.Lam ^ 2 * e + cb * β.res Γ (Fintype.card Y)) := p.f1_pay_bound o

end EngineResults
