import QuantumEngine.ClockInstances
/-! The clock: mass, forks, bad coins, the read, the effect of Test, and the nested engine on the clock. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
open QueryEngine QueryEngine.LayerBudget
noncomputable section
namespace EngineResults
open Classical

section cells
variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]
  {𝒜 : Lay A Pt Val} {d : ℕ} (L : Flags 𝒜 d) (sg : Seg 𝒜.q) {𝒵 : Finset Pt} {q qc Q : ℕ} {ϖ : ℕ → ℕ}
  (B : L.Bud 𝒵 q qc Q) (hw : ∀ t a, (𝒵 ∩ 𝒜.asks t a).card ≤ ϖ t)
include B hw in
/-- Mass.  Layer t has width ϖ t; asked z t = X_t φ; S z holds the values with the zero bits; A1, A2 bound π√ς and πς. -/
theorem clock_mass (S : Pt → Finset Val) (a : Pt → ℝ) (a0 : ∀ z, 0 ≤ a z) {A1 A2 : ℝ} (n1 : 0 ≤ A1) (n2 : 0 ≤ A2)
    (h1 : ∀ z ∈ 𝒵, a z * √(dens S z) ≤ A1) (h2 : ∀ z ∈ 𝒵, a z * dens S z ≤ A2) {t : ℕ} (ht : t ≤ 𝒜.q) :
    ∑ z : 𝒵, a z * ‖pj (fun b => b.2 z ∈ S z) (asked L z t)‖ ^ 2
      ≤ (√(2 * ((min q (∑ s ∈ range t, ϖ s) : ℕ) : ℝ) * A1) + √(qc * A2)) ^ 2 := mass L B hw S a a0 n1 n2 h1 h2 ht
include B hw in
/-- Forks.  W = n + 1 vertices, k steps a vertex, Λ = 2dg + √(q_c + R), A3 = nΣα_i;
the label moves by c t in step t.  With τ = δ_c/4.05W²μ², c² = p̄ and T_A ≤ Wk this is Λ²ε̄ + δ_c + 2p̄(Wkμ)². -/
theorem clock_fork_bound {Lab : Type} [Fintype Lab] {c : ℕ → ℝ} (Λ : Labels 𝒜 Lab c) {rb g : ℝ} (hR : Wts (qc + rb) g)
    (hd : q ≤ d * g ^ 2) (ok : Pt → Lab → Finset Val) (hok : ∀ z l, (ok z l).Nonempty) (S : Pt → Finset Val)
    (sub : ∀ z l, ok z l ⊆ S z) (S8 : ∀ z ∈ 𝒵, dens S z ≤ 1 / 8) (p : Pt → Lab → Bas A Pt Val → Prop) (sh : Pt → A → Prop)
    (hp : ∀ z l b, p z l b → sh z b.1 ∧ b.2 z ∈ ok z l) (hshow : ∀ x, ((univ.filter fun z : 𝒵 => sh z x).card : ℝ) ≤ rb)
    (α τβ : Pt → Lab → ℝ) (a : Pt → ℝ) (α0 : ∀ z l, 0 ≤ α z l) (αa : ∀ z l, α z l ≤ a z) (a0 : ∀ z, 0 ≤ a z)
    (hτ : ∀ z l, 0 < τβ z l) {A1 A2 A3 θ τ qh μ : ℝ} (n1 : 0 ≤ A1) (n2 : 0 ≤ A2) (n3 : 0 ≤ A3) (θ0 : 0 ≤ θ) (t0 : 0 < τ)
    (h1 : ∀ z ∈ 𝒵, a z * √(dens S z) ≤ A1) (h2 : ∀ z ∈ 𝒵, a z * dens S z ≤ A2)
    (h3 : ∀ x, (∑ z : 𝒵, if sh z x then a z else 0) ≤ A3) (hθ : ∀ z ∈ 𝒵, ∀ l, α z l * τβ z l * dens (ok z) l ≤ θ)
    {k : ℕ} (hk : ∀ j, (univ.filter fun s => sg.v s = j).card ≤ k)
    (hq : ∑ j, ((min q (∑ s ∈ range (sg.tj j), ϖ s) : ℕ) : ℝ) ≤ (sg.n + 1) * qh) (hq2 : q ≤ 2 * qh)
    (hμ : √(2 * qh * A1) + √(qc * A2) + √A3 ≤ μ) :
    ∑ z : 𝒵, ∑ l, α z l * ev (cfilt L sg hR (p z l) z (ok z l) τ (τβ z l)) (Λ.M z l 𝒜.φ)
      ≤ θ * (2 * d * g + √(qc + rb)) ^ 2 + 4.05 * τ * (sg.n + 1) ^ 2 * μ ^ 2
        + (sg.n + 1) * k * (∑ s ∈ range 𝒜.q, c (s + 1) ^ 2) * (2 * μ ^ 2) :=
  clock_forks_core L sg Λ B hw hR hd ok hok S sub S8 p sh hp hshow α τβ a α0 αa a0 hτ n1 n2 n3 θ0 t0 h1 h2 h3 hθ hk hq hq2 hμ
/-- The uniform line.  A step is lam layers, the first of width ϖ, the others idle; k = 2h, T_A = mk, T = ek
in such steps.  A vertex has lam·k layers, k of them first ones, and q̂ = min(q, q − q²/2ϖT + ϖk) serves. -/
theorem clock_line {T h m e q ϖ lam : ℕ} (l0 : 0 < lam) (h0 : 0 < h) (hT : T = m * (2 * (lam * h))) (me : m ≤ e) (w0 : 0 < ϖ)
    (hq : q ≤ ϖ * (e * (2 * h))) :
    (∀ j, (univ.filter fun s => (useg (mul_pos l0 h0) hT me).v s = j).card ≤ 2 * (lam * h) ∧
      (univ.filter fun s => (useg (mul_pos l0 h0) hT me).v s = j ∧ s.1 % lam = 0).card ≤ 2 * h) ∧
    ∑ j, ((min q (∑ s ∈ range ((useg (mul_pos l0 h0) hT me).tj j), if s % lam = 0 then ϖ else 0) : ℕ) : ℝ)
      ≤ (e + 1) * min (q : ℝ) (q - q ^ 2 / (2 * (ϖ * (e * (2 * h)))) + ϖ * (2 * h)) ∧
    (q : ℝ) ≤ 2 * min (q : ℝ) (q - q ^ 2 / (2 * (ϖ * (e * (2 * h)))) + ϖ * (2 * h)) :=
  ⟨fun j => ⟨useg_card _ hT me j, block_card l0 _ hT me j⟩, le_of_eq_of_le (sum_congr rfl fun j _ => by
    rw [← block_width l0 ϖ (j * (2 * h) + h), show lam * (j * (2 * h) + h) = j * (2 * (lam * h)) + lam * h by ring]; rfl) (useg_qhat h0 w0 hq).1,
    (useg_qhat h0 w0 hq).2⟩
variable {R g : ℝ} (hR : Wts R g) (p : Bas A Pt Val → Prop) (z : Pt) {S : Finset Val} (hS : S.Nonempty) {τ τβ : ℝ}
  (t0 : 0 < τ) (hτ : 0 < τβ)
include hS t0 hτ
omit [Nonempty Val] in
/-- Bad coins, for a set D that may depend on the other cells. -/
theorem clock_bad_form (D : (Pt → Val) → Finset Val) (own : ∀ g v, D (Function.update g z v) = D g) {ε : ℝ} (e0 : 0 ≤ ε)
    (h : ∀ g, ((S ∩ D g).card : ℝ) ≤ ε * S.card) :
    pj (fun b => b.2 z ∈ D b.2) * pj p ≼ ((1 + ε / τβ : ℝ) : ℂ) • cfilt L sg hR p z S τ τβ :=
  bad_event_bound L sg hR p z S (fun g => g z ∈ D g) e0 t0 hτ (dens_ctrl z hS D own e0 h)
omit [Nonempty Val] in
/-- The effect: under the weight bound, Test cut at x = exp(−ϰ) lies between F_β and c_ϰ F_β, under Π_β, and is
diagonal in the other cells. -/
theorem clock_effect {k : ℕ} (hk : Marks L sg k)
    (w : 200 * τ * (sg.n + 1) * (√R + k * g) ≤ (2 * d * g + √R) * τβ) {μ x : ℝ} {n : ℕ} (t : TestA τ μ x n) :
    (∀ χ, ev (cfilt L sg hR p z S τ τβ) χ ≤ ev (cft L sg hR p z S τ τβ μ n) χ ∧
      ev (cft L sg hR p z S τ τβ μ n) χ ≤ ((1 + x) / (1 - x)) ^ 2 * ev (cfilt L sg hR p z S τ τβ) χ ∧
      ev (cft L sg hR p z S τ τβ μ n) χ ≤ ‖pj p χ‖ ^ 2) ∧ ∀ z' ≠ z, ∀ v, Commute (cv z' v) (cft L sg hR p z S τ τβ μ n) :=
  ⟨cft_ok L sg hR hk t0 hτ w p z hS t, fun _ ne => cft_cv L sg hR hk t0 hτ w p z hS μ n ne⟩
end cells

/-- The read.  [p] = Π_u ≼ [p'] = Π_β, c = c_ϰ, σ = 4.05 τ W²; X₀ = Σ w ι†Mk†Mk ι over the marks,
1 − ridge τ_β X₀ = X₀(X₀ + τ_β)⁻¹. -/
theorem clock_read_bound {A Pt Rs K : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Rs] [DecidableEq Rs]
    [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {kk : ℕ} {𝒜 : Lay A Pt (Vl K kk Rs)} {d : ℕ} (L : Flags 𝒜 d)
    (sg : Seg 𝒜.q) {R g : ℝ} (hR : Wts R g) {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) (hK : 4 ≤ Fintype.card K)
    (y : Bas A Pt (Vl K kk Rs) → K) {p p' : Bas A Pt (Vl K kk Rs) → Prop} (hpq : ∀ b, p b → p' b) (z : Pt)
    (valid : Finset (Fin kk → K)) {S : Finset (Vl K kk Rs)} (hS : S.Nonempty) (hSa : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S)
    {k : ℕ} (hk : Marks L sg k) {τ τβ μ x : ℝ} {n : ℕ} (t0 : 0 < τ) (hτ : 0 < τβ)
    (w : 200 * τ * (sg.n + 1) * (√R + k * g) ≤ (2 * d * g + √R) * τβ) (t : TestA τ μ x n)
    (hσ : 4.05 * τ * (sg.n + 1) ^ 2 ≤ 1) :
    Pos (cE L sg hR ψ y p z valid τ τβ μ n) ∧ (∀ χ, ev (cE L sg hR ψ y p z valid τ τβ μ n) χ ≤ ‖pj p χ‖ ^ 2) ∧
    (∀ z' ≠ z, ∀ v, Commute (cv z' v) (cE L sg hR ψ y p z valid τ τβ μ n)) ∧ cE L sg hR ψ y p z ∅ τ τβ μ n = 0 ∧
    (∀ χ, ev (cE L sg hR ψ y p z valid τ τβ μ n) χ
      ≤ (∑ m, (sg.line d hR).w m * ‖markQ L ψ z valid m (iota0 ψ y p χ)‖ ^ 2) / τβ) ∧
    (∀ χ, ev (cE L sg hR ψ y p z valid τ τβ μ n) χ
      ≤ ev (1 - ridge τβ ((sg.line d hR).X0 (iota0 ψ y p) (markQ L ψ z valid))) (pj p χ)) ∧
    ∀ y0 : (Pt → Vl K kk Rs) → K, (∀ c a, y0 (Function.update c z (a, (c z).2)) = y0 c) → ∀ Ω ∈ valid,
      pj (fun b => y b = (b.2 z).1 ⬝ᵥ Ω + y0 b.2) * pj p ≼
        (((((1 + x) / (1 - x)) ^ 2)⁻¹ : ℝ) : ℂ) • cE L sg hR ψ y p z valid τ τβ μ n + pj p * cfilt L sg hR p' z S τ τβ * pj p
        + ((1 - (((1 + x) / (1 - x)) ^ 2)⁻¹ + 5 / (Fintype.card K - 1) + 3 * √(4.05 * τ * (sg.n + 1) ^ 2) : ℝ) : ℂ) • pj p :=
  ⟨cE_pos L sg hR y p z valid hψ hk t0 hτ w t, cE_le L sg hR y p z valid _ _ _ _,
    fun _ ne => cE_cv L sg hR y p z valid hψ hk t0 hτ w μ n ne, cE_empty L sg hR y p z hψ hk t0 hτ w t,
    cE_peek L sg hR y p z valid hψ hk t0 hτ w t, cE_X0 L sg hR y p z valid hψ hk t0 hτ w t,
    fun y0 h0 _ hΩ => detector_bound L sg hR y z hψ hk t0 hτ w t hK hσ hpq y0 h0 hS hSa hΩ⟩
/-- Peek on the clock is a program, and e_Θ ≤ n Pr[hit]/τ₁. -/
theorem clock_peek {σ : Sig} {M : QueryEngine.Data σ} {𝒜 : Lay σ.A σ.Pt σ.Val} {d : ℕ} {S : Clk M 𝒜.q} {L : Flags 𝒜 d} {R g : ℝ}
    {hR : Wts R g} {k : ℕ} {θ : ℝ} {cm : ℕ → ℝ} (s : S.Hyp L hR k θ cm) {r n t lb : ℕ} (h : M.Hyp r n t lb) (c : S.o)
    (n0 : 0 < n) {τ1 : ℝ} (t0 : 0 < τ1) (t1 : ∀ Z, τ1 ≤ S.τβ Z 0) (Θ : M.U → Prop) (hit : M.U × (Fin σ.k → σ.K) → Prop)
    (hh : ∀ u, Θ u → ∀ Ω ∈ M.valid u, hit (u, Ω)) (φ : σ.Hs) :
    (S.peek L hR n).wt φ ≤ ‖φ‖ ^ 2 ∧ (S.ops L hR).eT φ Θ ≤ n * (S.peek L hR n).pr hit φ / τ1 :=
  ⟨s.peek_wt h c φ, s.eT_le h c n0 t0 t1 Θ hit hh φ⟩
/-- main_bound on the clock, in the two-oracle model: the term bounded in f1_bound_free becomes c_ϰ(Λ²ε̄ + δ_c + 2p̄(Wkμ)²).
ks = 2ϖk layers a vertex give p̄ = 64ϖ²Γ/N. -/
theorem clock_main_bound {W X Y Pt K Rs Pl Key : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
    [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
    [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key] {π : Key → ℝ} (π0 : ∀ κ, 0 ≤ π κ) (π1 : ∑ κ, π κ = 1)
    {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {pl : X → Pl} {ν : QueryEngine.Num} (U : ∀ κ, UseC (𝒯 κ) pl ν.Γ ν.β) {c : CNum}
    (o : ∀ κ, (U κ).Ok c ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb) {Θ bad : ∀ κ, (U κ).M.U → Prop}
    (h : Rest π ν (fun κ => (U κ).inst) Θ bad) :
    ∑ κ, π κ * (U κ).inst.p (Θ κ) ≤ ν.from (c.ca * (ν.β.Lam ^ 2 * c.e + c.δc
      + 2 * (16 * ν.Γ / Fintype.card Y) * (c.Wv * c.ks * c.μ) ^ 2)) :=
  h.bound π0 π1 (fun κ => (o κ).inst) fun κ => (o κ).F1
/-- charged_bound on the clock.  σ' bounds σ(1/3 + 1/W).  With e₁' = c_ϰ(1+a)e₁ the two main terms are
c_ϰ((1+a)EΓ + (1+1/a)σ'nΣα_i)/e₁', whose least value over a is c_ϰ(√EΓ + √(σ'nΣα_i))²/e₁'. -/
theorem clock_charged_bound {W X Y Pt K Rs Pl Key : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y]
    [Fintype Pt] [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs]
    [DecidableEq Y] [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key] {π : Key → ℝ} (π0 : ∀ κ, 0 ≤ π κ)
    (π1 : ∑ κ, π κ = 1) {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {pl : X → Pl} {ν ν' : QueryEngine.Num} {U : ∀ κ, UseC (𝒯 κ) pl ν.Γ ν.β}
    {c : CNum} (o : ∀ κ, (U κ).Ok c ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb) {Θ bad bad' : ∀ κ, (U κ).M.U → Prop}
    (h : Rest π ν (fun κ => (U κ).inst) Θ bad) {C : ∀ κ, ChargeC (U κ)} (hC : ∀ κ, (C κ).Ok ν') (hr : ν'.r = ν.r)
    (ht : ν'.t = ν.t) (hl : ν'.lb = ν.lb) (h' : Second π ν' (fun κ => (C κ).inst) bad') {a σ' : ℝ} (a0 : 0 < a)
    (hσ : ∀ κ, 4.05 * (U κ).S.τ * c.Wv ^ 2 * (1 / 3 + 1 / c.Wv) ≤ σ') (he : c.ca * (1 + a) * ν.P.e1 ≤ ν'.P.e1) :
    (∀ κ, (C κ).inst.Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) ∧
    ∑ κ, π κ * ‖pj (fun b => ∃ u, (U κ).M.occ u b ∧ (Θ κ u ∨ (C κ).N u.1 u.2.2 b)) (𝒯 κ).comp.φ‖ ^ 2
      ≤ ν.from (c.F1 ν.β ν.Γ (Fintype.card Y))
        + c.ca * (1 + 1 / a) * σ' * (∑ i ∈ range ν.r, ν.cm i) * ν.n / ν'.P.e1 + ν'.second :=
  ⟨ChargeC.inst_ok o hC hr ht hl, onceC π0 π1 o hC hr ht hl h h' a0 hσ he⟩
/-- The same with a linear Amp. -/
theorem clock_main_bound_lin {W X Y Pt K Rs Pl Key : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
    [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
    [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key] {π : Key → ℝ} (π0 : ∀ κ, 0 ≤ π κ) (π1 : ∑ κ, π κ = 1)
    {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {pl : X → Pl} {ν : QueryEngine.Num} (U : ∀ κ, UseC (𝒯 κ) pl ν.Γ ν.β) {c : CNum}
    (o : ∀ κ, (U κ).Ok c ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb) {Θ bad : ∀ κ, (U κ).M.U → Prop}
    {y : ℝ} (h : RestL π ν y (fun κ => (U κ).inst) Θ bad) :
    ∑ κ, π κ * (U κ).inst.p (Θ κ) ≤ ν.main (c.ca * (ν.β.Lam ^ 2 * c.e + c.δc
      + 2 * (16 * ν.Γ / Fintype.card Y) * (c.Wv * c.ks * c.μ) ^ 2)) + ν.ph y / (1 - ν.P.δ) ^ 2 :=
  h.bound π0 π1 (fun κ => (o κ).inst) fun κ => (o κ).F1
/-- The same with a linear Amp. -/
theorem clock_charged_bound_lin {W X Y Pt K Rs Pl Key : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y]
    [Fintype Pt] [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs]
    [DecidableEq Y] [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key] {π : Key → ℝ} (π0 : ∀ κ, 0 ≤ π κ)
    (π1 : ∑ κ, π κ = 1) {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {pl : X → Pl} {ν ν' : QueryEngine.Num} {U : ∀ κ, UseC (𝒯 κ) pl ν.Γ ν.β}
    {c : CNum} (o : ∀ κ, (U κ).Ok c ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb) {Θ bad bad' : ∀ κ, (U κ).M.U → Prop}
    {y y' : ℝ} (h : RestL π ν y (fun κ => (U κ).inst) Θ bad) {C : ∀ κ, ChargeC (U κ)} (hC : ∀ κ, (C κ).Ok ν') (hr : ν'.r = ν.r)
    (ht : ν'.t = ν.t) (hl : ν'.lb = ν.lb) (h' : SecondL π ν' y' (fun κ => (C κ).inst) bad') {a σ' : ℝ} (a0 : 0 < a)
    (hσ : ∀ κ, 4.05 * (U κ).S.τ * c.Wv ^ 2 * (1 / 3 + 1 / c.Wv) ≤ σ') (he : c.ca * (1 + a) * ν.P.e1 ≤ ν'.P.e1) :
    (∀ κ, (C κ).inst.Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) ∧
    ∑ κ, π κ * ‖pj (fun b => ∃ u, (U κ).M.occ u b ∧ (Θ κ u ∨ (C κ).N u.1 u.2.2 b)) (𝒯 κ).comp.φ‖ ^ 2
      ≤ ν.main (c.F1 ν.β ν.Γ (Fintype.card Y)) + ν.ph y / (1 - ν.P.δ) ^ 2
        + c.ca * (1 + 1 / a) * σ' * (∑ i ∈ range ν.r, ν.cm i) * ν.n / ν'.P.e1 + ν'.ph y' / (1 - ν'.P.δ) ^ 2 :=
  ⟨ChargeC.inst_ok o hC hr ht hl, onceCL π0 π1 o hC hr ht hl h h' a0 hσ he⟩

section toys
variable {X Y K Rs : Type} {k : ℕ} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
  (x : X) (r0 : Rs) {S : Option X → Finset (Vl K k Rs)} {ε : ℝ}
/-- Non-vacuity of clock_main_bound: a named label, zero bits, bad sets, reads on with no valid word, Θ everything. -/
theorem clock_instance (ε0 : 0 < ε) (ε1 : ε ≤ 1) (hK : 256 ≤ Fintype.card K) (hR : 8 ≤ Fintype.card Rs)
    (sub : ∀ Z, ∀ v ∈ S Z, v.2 = r0) (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Fin k → K)) :
    ∃ (ν : QueryEngine.Num) (U : Unit → UseC (toy (Y := Y) (Val := Vl K k Rs) x) (fun _ => ()) ν.Γ ν.β) (c : CNum), ν.Γ = 1 ∧ (U ()).S.o ∧
    (U ()).Ok c ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb ∧ Rest (fun _ => 1) ν (fun κ => (U κ).inst) (fun _ _ => True) (fun _ _ => False) ∧
    (∀ S0 : Finset (Vl K k Rs), (∀ Z, S0 ⊆ S Z) →
      (toy (Y := Y) x).Pr (fun w g => g w.1 ∈ S0) ≤ (U ()).inst.p fun _ => True) ∧
    ν.from (c.F1 ν.β ν.Γ (Fintype.card Y)) ≤ 1 / 4 + 20 * ε + 26400 / Fintype.card Y :=
  ClockToy.works x r0 ε0 ε1 hK hR sub hS
/-- Non-vacuity of key_finder_bound with n = 4, m = 1: one key a label, valid iff the point names no call. -/
theorem key_instance {Ky : Type} [Fintype Ky] [Nonempty Ky] (k0 : Ky) (ε0 : 0 < ε)
    (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Vl K k Rs)) : ∃ (Φ : FPar) (j m' : ℕ), Φ.ζ = 1 / 10 ∧
    (NamedToy.U Y x S ε).inst.Ok (fun _ => 2) Φ 1 4 1 1 0 ∧ tq Ky j ^ 2 ≤ 1 ∧ (Fintype.card Ky : ℝ) ≤ 2 * m' ^ 2 ∧
    (NamedToy.U Y x S ε).inst.P.F1 (NamedToy.U Y x S ε).inst.φ ≤ 52 * ε + 264 / Fintype.card Y ∧
    AdvIn (fun _ : Unit => 1) (fun _ => (NamedToy.U Y x S ε).inst) (fun _ => 2) 1 4 0 0 ∧
    (∀ u, (NamedToy.U Y x S ε).inst.M.valid u = ∅) ∧ (NamedToy.U Y x S ε).inst.WK (ClockToy.D k0) ∧
    AdvK (fun _ : Unit => 1) (fun _ => (NamedToy.U Y x S ε).inst) (fun _ => ClockToy.D k0) Φ 4 1 j 1 m' 0 0 ∧
    ∀ u, (NamedToy.U Y x S ε).inst.ΘK (ClockToy.D k0) u ↔ u.2.2 ≠ none :=
  ClockToy.keyed x k0 ε0 hS
end toys

end EngineResults
