import QuantumEngine.SetFlagsInstance
import QuantumEngine.Decomposition
/-! Budgets in the mean, and widths set by the flags (free times).
Definitions used: Mean, Split, Names, Coins, It, fw, Wide, Fl, Lists, tcl, tfl. -/
open Finset hiding dens
open QuantumRewinding hiding Flags
open QueryEngine QueryEngine.LayerBudget Classical
noncomputable section
namespace EngineResults
/-- label_drift with q and Q read as means, and jumps that depend on the flag. -/
theorem label_drift_free {A Pt Val Lab : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Fintype Lab]
    {𝒜 : Lay A Pt Val} {d : ℕ} (L : Flags 𝒜 d) {c : ℕ → ℝ} (Λ : Labels 𝒜 Lab c)
    [Nonempty Val] {rb e g p q Q : ℝ} {qc : ℕ} (hr : 0 < qc + rb) (hg : 0 < g) (e0 : 0 ≤ e) {𝒵 : Finset Pt}
    (B : L.Mean 𝒵 q qc Q) {cn : ℕ → ℝ} {cq : ℝ} (s : Λ.Split L cn cq) (hq : q ≤ d * g ^ 2) (ok : Pt → Lab → Finset Val) (hok : ∀ z l, (ok z l).Nonempty)
    (ok0 : Pt → Finset Val) (h0 : ∀ z l, ok z l ⊆ ok0 z) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (acc : Pt → Lab → Bas A Pt Val → Prop) (shows : Pt → A → Prop)
    (hshow : ∀ a, ((𝒵.filter fun z => shows z a).card : ℝ) ≤ rb)
    (hz : ∀ z l b, acc z l b → shows z b.1 → b.2 z ∈ ok z l)
    {τ w : Pt → Lab → ℝ} {cb : ℝ} (t0 : ∀ z l, 0 < τ z l) (w0 : ∀ z l, 0 ≤ w z l) (w1 : ∀ z l, w z l ≤ cb) (c0 : 0 ≤ cb)
    (he : ∀ z l, w z l * (τ z l * dens (ok z) l) ≤ e) :
    ∑ z ∈ 𝒵, ∑ l, w z l * ev ((fw L hr hg z).filt (pj fun b => acc z l b ∧ shows z b.1) (cell z (avg (ok z l))) (τ z l))
      (Λ.M z l 𝒜.φ) ≤ e * (2 * d * g + √(qc + rb)) ^ 2
        + cb * ((∑ t ∈ range 𝒜.q, cn t + d * cq) ^ 2 * (min 1 (2 * √p + p) * Q)) :=
  Λ.forksF L hr hg e0 B s hq ok hok ok0 h0 p0 hp acc shows hshow hz t0 w0 w1 c0 he
/-- The decomposition, with dens = 2^(−b). -/
theorem flagDecomposition {A Pt Val Lab : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Fintype Lab]
    {𝒜 : Lay A Pt Val} {d : ℕ} (L : Flags 𝒜 d) {c : ℕ → ℝ} (Λ : Labels 𝒜 Lab c)
    [Nonempty Val] [Nonempty Pt] {rb g p : ℝ} {q qc Q : ℕ} (hr : 0 < qc + rb) (hg : 0 < g) {𝒵 : Finset Pt}
    (B : L.Bud 𝒵 q qc Q) (hq : q ≤ d * g ^ 2) (ok : Pt → Lab → Finset Val) (hok : ∀ z l, (ok z l).Nonempty)
    (ok0 : Pt → Finset Val) (h0 : ∀ z l, ok z l ⊆ ok0 z) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (acc : Pt → Lab → Bas A Pt Val → Prop) (shows : Pt → A → Prop)
    (hshow : ∀ a, ((𝒵.filter fun z => shows z a).card : ℝ) ≤ rb)
    (hz : ∀ z l b, acc z l b → shows z b.1 → b.2 z ∈ ok z l) :
    ∃ (ξ : 𝒵 → Lab → Reg (Option (Fin d × Bool)) (Sp A Pt Val)) (ϱ : 𝒵 → Lab → Sp A Pt Val),
      (∀ (z : 𝒵) l, pj (fun b => acc z l b ∧ shows z b.1) (Λ.M z l 𝒜.φ)
        = (fw L hr hg z).S (pj fun b => acc z l b ∧ shows z b.1) (cell z.1 (avg (ok z l))) (ξ z l) + ϱ z l) ∧
      ∑ z, ∑ l, ‖ξ z l‖ ^ 2 / dens (ok z) l ≤ (2 * d * g + √(qc + rb)) ^ 2 ∧
      ∑ z, ∑ l, ‖ϱ z l‖ ^ 2 ≤ (∑ t ∈ range 𝒜.q, c (t + 1)) ^ 2 * (min 1 (2 * √p + p) * Q) :=
  Λ.forksV L hr hg B hq ok hok ok0 h0 p0 hp acc shows hshow hz
/-- The bound that main_bound_lin, charged_bound_sum and decider_bound take as hypothesis, so that they apply. -/
theorem f1_bound_free {σ : Sig} {M : QueryEngine.Data σ} {𝒜 : LayerBudget.Lay σ.A σ.Pt σ.Val} {d qc : ℕ} (L : LayerBudget.Flags 𝒜 d) {rb g q Q : ℝ}
    (hr : 0 < qc + rb) (hg : 0 < g) [Nonempty σ.Rs] {S : Std M} {e cb p : ℝ} {cm : ℕ → ℝ} (s : (S.on L hr hg).Hyp e cm) {r n t lb : ℕ}
    (h : M.Hyp r n t lb) (hc : ∀ i, cm i ≤ cb) {c : ℕ → ℝ} (Λ : LayerBudget.Labels 𝒜 M.Lab c) (hl : Λ.lab = M.lab)
    {𝒵 : Finset σ.Pt} (B : L.Mean 𝒵 q qc Q) {cn : ℕ → ℝ} {cq : ℝ} (sp : Λ.Split L cn cq)
    (hq : q ≤ d * g ^ 2) (hz : ∀ z a, M.shows z a → z ∈ 𝒵)
    (hs : ∀ a, ((univ.filter fun z => M.shows z a).card : ℝ) ≤ rb) (ok0 : Finset σ.Val) (h0 : ∀ Z i, M.ok Z i ⊆ ok0)
    (p0 : 0 ≤ p) (hp : (ok0.card : ℝ) ≤ p * Fintype.card σ.Val) :
    (S.on L hr hg).ops.F1 𝒜.φ ≤ 1.03 * ((2 * d * g + √(qc + rb)) ^ 2 * e
      + cb * ((∑ t ∈ range 𝒜.q, cn t + d * cq) ^ 2 * (min 1 (2 * √p + p) * Q))) :=
  s.F1F L hr hg h hc Λ hl B sp hq hz hs ok0 h0 p0 hp
variable {W X Y Pt Val Pl Lab : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val] [LinearOrder X] [Fintype Lab] {pl : X → Pl}
  {Γ : ℕ} (R : Reading pl Y Pt Val Lab Γ) {𝒯 : Wide W X Y Pt Val}
theorem free_budget {d k qc : ℕ} {wd : ℕ → ℕ} {f : 𝒯.Fl d} {𝒵 : Finset Pt} (h : f.Coins 𝒵 k wd qc) :
    f.flags.Mean 𝒵 (d * k) qc (d * k + ∑ t ∈ range 𝒯.q, wd t) := h.mean
theorem free_jumps {d k : ℕ} {wd : ℕ → ℕ} {f : 𝒯.Fl d} (h : f.Names k wd) :
    ∃ (c : ℕ → ℝ) (Λ : LayerBudget.Labels 𝒯.comp Lab c), Λ.lab = R.val ∧
      Λ.Split f.flags (fun t => 2 * (wd t * (2 * √(Γ / Fintype.card Y)))) (2 * (k * (2 * √(Γ / Fintype.card Y)))) ∧
      ∀ lam L, R.Lists lam L →
        Λ.Split f.flags (fun t => 2 * √(10 * L * wd t / Fintype.card Y)) (2 * √(10 * L * k / Fintype.card Y)) :=
  R.split h
/-- sound_bound at free times. -/
theorem sound_bound_free {d qc kc kn : ℕ} {wc wn : ℕ → ℕ} {f : 𝒯.Fl d} (hn : f.Names kn wn) {rb ϵ k g p cq : ℝ} {c cn : ℕ → ℝ}
    (Λ : LayerBudget.Labels 𝒯.comp Lab c) (e : Λ.lab = R.val) (sp : Λ.Split f.flags cn cq)
    (hr : 0 < qc + rb) (hg : 0 < g) (hϵ : 0 ≤ ϵ) {𝒵 : Finset Pt} (B : f.Coins 𝒵 kc wc qc)
    (hq : d * kc ≤ d * g ^ 2) (shows : Pt → W → Prop) (hshow : ∀ w, ((𝒵.filter fun z => shows z w).card : ℝ) ≤ rb)
    (ok0 : Pt → Finset Val) (ne : ∀ z, (ok0 z).Nonempty) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (Bad : Pt → Lab → Finset Val) (sub : ∀ z l, Bad z l ⊆ ok0 z) (hB : ∀ z l, ((Bad z l).card : ℝ) ≤ ϵ * Fintype.card Val)
    (log : W → DB X Y) (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k) (tr : 𝒯.True' log)
    (acc : W → (Pt → Val) → Prop) (good : B2 W X Y Pt Val → Prop)
    (RB : ∀ b, acc b.1.1 b.2 → Cons pl (log b.1.1) b.1.2 →
      (∀ z ∈ 𝒵, shows z b.1.1 → b.2 z ∉ Bad z (R.val z b)) → good b) :
    𝒯.Pr acc - ‖pj (fun b => acc b.1.1 b.2 ∧ Cons pl (log b.1.1) b.1.2 ∧ good b) 𝒯.comp.φ‖ ^ 2
      ≤ ((2 * d * g + √(qc + rb)) * √ϵ + √((∑ t ∈ range 𝒯.q, cn t + d * cq) ^ 2
        * (min 1 (2 * √p + p) * (d * kc + ∑ t ∈ range 𝒯.q, wc t)))) ^ 2
        + (2 * k + 16 * (∑ t ∈ range 𝒯.q, √(wn t) + d * √kn) ^ 2 * (d * kn + ∑ t ∈ range 𝒯.q, wn t : ℕ)) / Fintype.card Y :=
  kappaF R hn Λ e sp hr hg hϵ B hq shows hshow ok0 ne p0 hp Bad sub hB log hk tr acc good RB
/-- Non-vacuity: a run whose second coin query is classical on any set P of addresses meets Bud, Coins and Names. -/
theorem instance_flags (x : X) (P : Option Y → Prop) {d : ℕ} (hd : d = 2 ∨ d = 1 ∧ ∀ y, P y) : (tfl (Val := Val) x P hd).Bud univ d 1 2 ∧
    ∃ f : (toy (Y := Y) (Val := Val) x).wide.Fl d, f.cl = tcl P ∧ f.Coins univ 1 (fun _ => 1) 1 ∧ f.Names 1 fun _ => 1 :=
  tfl_works x P hd

end EngineResults
