import QuantumRewinding.ClockOracleRead
/-! The clock in precise form, and the choice of parameters for the rounded form. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace LoggedPcdResults
open Classical

section cells
variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
  (𝒜 : Adv A Pt Val) {rb : ℝ} (hr : 0 < rb) (n : ℕ) (v : Fin (𝒜.q + 1) → Fin (n + 1))

/-- Realisation.  v t is the vertex of time t, p = 2^(−b), bb = 2^(b̄/2).  The marks weigh at most 1/5, and 1/10 at n. -/
theorem clock_error_weights (q1 : 1 ≤ 𝒜.q) (r1 : 1 ≤ rb) (hn : 2 * √𝒜.q + √rb ≤ n)
    (top : ∀ t, v t = Fin.last n ↔ t = Fin.last 𝒜.q)
    (seg : ∀ j, ((univ.filter fun t => v t = j).card : ℝ) ≤ 2 * 𝒜.q / n + 2) {p ϖ bb q' : ℝ} (p1 : p ≤ 1) (ϖ0 : 0 < ϖ)
    (ϖ1 : ϖ ≤ 1) (b1 : 1 ≤ bb) (hq : 𝒜.q + 8 * bb * rb ≤ q') (j : Fin (n + 1)) :
    g0 p ϖ (2 * 𝒜.q + √rb) n q' * (𝒜.clock hr n v).load j ≤ if j = Fin.last n then 1 / 10 else 1 / 5 :=
  load_le q1 r1 (𝒜.clock hr n v) (fun _ => rfl) hn top seg p1 ϖ0 ϖ1 b1 hq j
/-- If the marks weigh at most 1/2 then X_g = ι₀†Yι₀, and Test gives F̃_β between F_β and 1.03 F_β, diagonal in the
other cells. -/
theorem clock_error_test (p : Bas A Pt Val → Prop) (z : Pt) {S : Finset Val} (hS : S.Nonempty) {g τβ μ : ℝ} {n' : ℕ}
    (hg : 0 < g) (hτ : 0 < τβ) (l : ∀ j, g * (𝒜.clock hr n v).load j ≤ 1 / 2) (t : TestPar (g * τβ / (n + 1)) μ n') :
    let Ft := (𝒜.clock hr n v).ft g (fun t => fr ((𝒜.frames hr).A t) (cell z (avg S))) (pj p) μ n'
    (∀ χ, ev (𝒜.cfilt hr n v p z S g τβ) χ ≤ ev Ft χ ∧ ev Ft χ ≤ 1.03 * ev (𝒜.cfilt hr n v p z S g τβ) χ ∧
      ev Ft χ ≤ ‖pj p χ‖ ^ 2) ∧ ∀ z' ≠ z, ∀ u, Commute (cv z' u) Ft :=
  have i : PIso (pj p) := piso_of (Θ := pj p) (by rw [sym_adj (pj_proj p).sym]; exact (pj_proj p).idem) (pj_proj p).idem
  have m := fun t => fr_proj ((𝒜.frames hr).uni t) (avg_proj z hS)
  have b := (𝒜.clock hr n v).ft_bounds i m hg.le l (by positivity) t
  ⟨fun χ => ⟨(b χ).1, (b χ).2, (𝒜.clock hr n v).ft_le i m hg.le l t.pos.le χ⟩, fun z' ne u =>
    (𝒜.clock hr n v).ft_comm (pj_proj _).sym (pj_proj _).sym (pj_comm _ _) fun t =>
      fr_comm ((𝒜.frames hr).uni t) (Frames.Diag.cv (𝒜.frames_comm hr) z' u t) (cv_cell ne u _)⟩
/-- Forks with the clock. -/
theorem clock_error_forks {τ0 ϖ q' bb : ℝ} (r1 : 1 ≤ rb) (hτ : 0 < τ0) (hϖ : 0 < ϖ) (mono : Monotone v)
    (ok : Pt → Finset Val) (hok : ∀ z, (ok z).Nonempty) (b1 : 1 ≤ bb) (hb : ∀ z, 1 ≤ bb * √(dens ok z))
    (hq : 𝒜.q + 8 * bb * rb ≤ q') {Site : Type} [Fintype Site] (pt : Site → Pt) (s : Pt → ℝ)
    (hs : ∀ z, ((univ.filter fun β => pt β = z).card : ℝ) ≤ s z)
    (acc : Bas A Pt Val → Prop) (shows : Site → A → Prop)
    (hshow : ∀ a, ((univ.filter fun β => shows β a).card : ℝ) ≤ rb)
    (hz : ∀ β b, acc b → shows β b.1 → b.2 (pt β) ∈ ok (pt β)) :
    ∑ β, ev (𝒜.cfilt hr n v (fun b => acc b ∧ shows β b.1) (pt β) (ok (pt β))
      (g0 (dens ok (pt β)) ϖ (2 * 𝒜.q + √rb) n q') (τ0 / (dens ok (pt β) * s (pt β)))) 𝒜.φ
      ≤ (1 + ϖ) * τ0 * (2 * 𝒜.q + √rb) ^ 2 :=
  clock_forks 𝒜 hr r1 hτ hϖ n mono ok hok b1 hb hq pt s hs acc shows hshow hz
theorem clock_error_bad (z : Pt) {S : Finset Val} (hS : S.Nonempty) (D : Finset Val) {ε g τβ : ℝ} (hg : 0 < g) (hτ : 0 < τβ)
    (h : ((S ∩ D).card : ℝ) ≤ ε * S.card) (p : Bas A Pt Val → Prop) :
    pj (fun b => b.2 z ∈ D) * pj p ≼ ((1 + ε / τβ : ℝ) : ℂ) • 𝒜.cfilt hr n v p z S g τβ :=
  clock_bad 𝒜 hr n v z hS D hg hτ h p
end cells

/-- The read with the clock, τ = gτ_β/(n+1): the V_Ω are orthogonal projectors, the read is an isometry on the image of
Π_λ = [p], its effects are diagonal in the other cells, and the inequality holds with η = 6η' + 5/κ + 5(n+1)√τ. -/
theorem clock_error_read {A Pt Rs K : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Rs] [DecidableEq Rs]
    [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {k : ℕ} (𝒜 : Adv A Pt (Vl K k Rs)) {rb : ℝ} (hr : 0 < rb) (n : ℕ)
    (v : Fin (𝒜.q + 1) → Fin (n + 1)) {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) (hK : 4 ≤ Fintype.card K)
    (y : Bas A Pt (Vl K k Rs) → K) {p q : Bas A Pt (Vl K k Rs) → Prop} (hpq : ∀ b, p b → q b) (z : Pt)
    {S : Finset (Vl K k Rs)} (hS : S.Nonempty) (hSa : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S) (valid : Finset (Fin k → K))
    {g τβ η' μ : ℝ} {n' m k' : ℕ} (hg : 0 < g) (l : ∀ j, g * (𝒜.clock hr n v).load j ≤ 1 / 2)
    (r : ReadPar τβ (g * τβ / (n + 1)) η' μ n' m k') (hn : 4 * (n + 1) * √(g * τβ / (n + 1)) ≤ 1) :
    let c := 𝒜.clock hr n v
    let Q := Qt (𝒜.frames hr) ψ z
    let E := c.eff g valid Q (iota0 ψ y p) η' μ n' m k'
    c.IsSupply g valid Q (iota0 ψ y p) η' μ n' m k' (pj p) ∧
    (∀ z' ≠ z, ∀ u Ω, Commute (cv z' u) (E Ω)) ∧
    ∀ Ω ∈ valid, pj (fun b => y b = (b.2 z).1 ⬝ᵥ Ω) * pj p ≼ ∑ Ω ∈ valid, E Ω
      + pj p * 𝒜.cfilt hr n v q z S g τβ * pj p
      + ((6 * η' + 5 / (Fintype.card K - 1) + 5 * (n + 1) * √(g * τβ / (n + 1)) : ℝ) : ℂ) • pj p :=
  have d : (𝒜.frames hr).Diag := 𝒜.frames_comm hr
  ⟨(𝒜.clock hr n v).isSupply valid (iota_piso y p) (Qt_orth d hψ z) hg l r (iota_norm y p),
    fun z' ne u => (𝒜.clock hr n v).eff_comm g valid η' μ n' m k' (Q := Qt (𝒜.frames hr) ψ z)
      (ι := iota0 ψ y p) (D := cv z' u) (D' := blk fun _ => cv z' u) (pj_proj _).sym (blk_sym fun _ => (pj_proj _).sym)
      (iota_inter y p _) (Qt_comm d ne u),
    fun _ hΩ => clock_read d hψ hK (𝒜.clock hr n v) y hpq z hS hSa hΩ hg l r hn⟩
theorem clock_error_read_par {τβ τ η' : ℝ} (a : 0 < τβ) (b : 0 < τ) (c : τ ≤ η') (d : η' ≤ 1 / 8) :
    ∃ μ n m k, ReadPar τβ τ η' μ n m k := readPar_ex a b c d

/-- The parameters τ₀ = δ/10Λ², η' = δ/36d, q' ≥ 1250 d² 2^(b̄/2)/δ meet the side conditions at read sites. -/
theorem clock_error_side {δ d Λ p s bb q' : ℝ} {n : ℕ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) (d1 : 1 ≤ d) (Λ0 : 0 < Λ) (p0 : 0 < p)
    (s1 : 1 ≤ s) (hb : 1 ≤ bb * √p) (hq : 1250 * d ^ 2 * bb / δ ≤ q') {τ : ℝ}
    (hτ : τ = g0 p 1 Λ n q' * (δ / (10 * Λ ^ 2) / (p * s)) / (n + 1)) :
    5 * d * ((n + 1) * √τ) ≤ δ / 100 ∧ 4 * (n + 1) * √τ ≤ 1 ∧ τ ≤ δ / (36 * d) ∧ δ / (36 * d) ≤ 1 / 8 :=
  clock_side δ0 δ1 d1 Λ0 p0 s1 hb hq hτ
/-- The sum of the terms: B = Λ², x = (n+1)√τ. -/
theorem clock_error_sum {δ d B ε κ x : ℝ} (δ0 : 0 < δ) (d0 : 0 < d) (B0 : 0 < B) (ε0 : 0 ≤ ε) (hx : 5 * d * x ≤ δ / 100) :
    (1 + ε / (δ / (10 * B))) * (1.03 * ((1 + 1 / 32) * (δ / (10 * B)) * B)) + 1.03 * ((1 + 1) * (δ / (10 * B)) * B)
      ≤ 1.07 * B * (ε + 3 * (δ / (10 * B))) ∧
    1.07 * B * (ε + 3 * (δ / (10 * B))) + δ / 4 + d * (6 * (δ / (36 * d)) + 5 / κ + 5 * x + δ / 4 / d)
      ≤ 1.07 * B * ε + 0.998 * δ + 5 * d / κ := clock_sum δ0 d0 B0 ε0 hx
/-- The rounded form of main_extraction_bound from the right side of its bound: B = Λ², e = (3/4)^C, κ = |K| − 2. -/
theorem error_term_rounded {δ B ε κ ζ' e : ℝ} {d : ℕ} (δ0 : 0 < δ) (B0 : 0 < B)
    (h : d ≠ 0 → ζ' = δ / (3 * d) ∧ e ≤ δ / (30 * d)) :
    1.03 * B * (ε + 2 * (δ / (7 * B))) + δ / 3 + d * (e + 2 / κ + ζ') ≤ 1.03 * B * ε + δ + 2 * d / κ := rounded_term δ0 B0 h

end LoggedPcdResults
