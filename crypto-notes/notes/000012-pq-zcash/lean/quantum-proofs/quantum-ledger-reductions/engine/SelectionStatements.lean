import QuantumEngine.TwoRoundInstance
/-! From the lemmas on forks and bad challenges (label_drift, bad_set_frames), through the entry and cover lemmas, to Theorem Q
(main_bound, with main_bound_plain and one_key_win). F1 is the filter term on the program's final state.
Rounds are numbered from 0.  Definitions used: Lay, Flags, Bud, fw, Labels, Sig, Data, Hyp, SY, W, Ops, occ, entry,
Gam, Std, ops, F1, eng, eT, peek, draw, grid, entryD, entryH, Inst, AdvIn, AdvRun, Bg, sig2, Use, Seal, kap, Num, Rest, Full, charge, once, Charge, Second, Pnt, Form, Fmt, Eng. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding QueryEngine Classical
noncomputable section
namespace EngineResults

section forks
variable {A Pt Val Lab : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Fintype Lab]
/-- For labels that each step U_t moves by at most c t.  Sites (z, l), z ∈ 𝒵, any
Π_(z,l) under Sh_z and the zero bits, any τ and weights w with w τ 2^(−b) ≤ e; the state is M_l φ.
Single queries: g = 1, d = q.  No common zero bits: ok0 = univ, p = 1. -/
theorem label_drift [Nonempty Val] {𝒜 : LayerBudget.Lay A Pt Val} {d q qc Q : ℕ} (L : LayerBudget.Flags 𝒜 d) {c : ℕ → ℝ} (Λ : LayerBudget.Labels 𝒜 Lab c)
    {rb e g p : ℝ} (hr : 0 < qc + rb) (hg : 0 < g) (e0 : 0 ≤ e) {𝒵 : Finset Pt}
    (B : L.Bud 𝒵 q qc Q) (hq : q ≤ d * g ^ 2) (ok : Pt → Lab → Finset Val) (hok : ∀ z l, (ok z l).Nonempty)
    (ok0 : Pt → Finset Val) (h0 : ∀ z l, ok z l ⊆ ok0 z) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (acc : Pt → Lab → Bas A Pt Val → Prop) (shows : Pt → A → Prop)
    (hshow : ∀ a, ((𝒵.filter fun z => shows z a).card : ℝ) ≤ rb)
    (hz : ∀ z l b, acc z l b → shows z b.1 → b.2 z ∈ ok z l)
    {τ w : Pt → Lab → ℝ} {cb : ℝ} (t0 : ∀ z l, 0 < τ z l) (w0 : ∀ z l, 0 ≤ w z l) (w1 : ∀ z l, w z l ≤ cb) (c0 : 0 ≤ cb)
    (he : ∀ z l, w z l * (τ z l * dens (ok z) l) ≤ e) :
    (∀ z, (LayerBudget.fw L hr hg z).Diag) ∧
    ∑ z ∈ 𝒵, ∑ l, w z l * ev ((LayerBudget.fw L hr hg z).filt (pj fun b => acc z l b ∧ shows z b.1) (cell z (avg (ok z l))) (τ z l))
      (pj (fun b => Λ.lab z b = l) 𝒜.φ) ≤ e * (2 * d * g + √(qc + rb)) ^ 2
        + cb * ((∑ t ∈ range 𝒜.q, c (t + 1)) ^ 2 * (min 1 (2 * √p + p) * Q)) :=
  ⟨LayerBudget.fw_diag L hr hg, Λ.forks L hr hg e0 B hq ok hok ok0 h0 p0 hp acc shows hshow hz t0 w0 w1 c0 he⟩
theorem bad_set_frames {T : Type} [Fintype T] {f : Frames T (Sp A Pt Val)} (hf : f.Diag) (z : Pt) {S : Finset Val} (hS : S.Nonempty)
    (D : (Pt → Val) → Finset Val) (own : ∀ g v, D (Function.update g z v) = D g) {ε τ : ℝ} (e0 : 0 ≤ ε) (hτ : 0 < τ)
    (h : ∀ g, ((S ∩ D g).card : ℝ) ≤ ε * S.card) (p : Bas A Pt Val → Prop) :
    pj (fun b => b.2 z ∈ D b.2) * pj p ≼ ((1 + ε / τ : ℝ) : ℂ) • f.filt (pj p) (cell z (avg S)) τ :=
  bad_ctrl hf z hS D own e0 hτ h p
end forks

section model
variable {σ : Sig} {M : Data σ} {r n t lb : ℕ} (h : M.Hyp r n t lb) {cm : ℕ → ℝ}
include h
/-- Test at the sites and the rejected Test on valid words meet the interface. -/
theorem interface {S : Std M} {e : ℝ} (s : S.Hyp e cm) : S.ops.Ok cm := s.ok h
/-- The interface: Peek. -/
theorem engine_peek {S : Std M} {e : ℝ} (s : S.Hyp e cm) (c : S.o) (n0 : 0 < n) {τ1 : ℝ} (t0 : 0 < τ1)
    (t1 : ∀ Z, τ1 ≤ S.τ Z 0) (Θ : M.U → Prop) (hit : M.U × (Fin σ.k → σ.K) → Prop)
    (hh : ∀ u, Θ u → ∀ Ω ∈ M.valid u, hit (u, Ω)) (φ : σ.Hs) :
    (S.peek n).wt φ ≤ ‖φ‖ ^ 2 ∧ S.ops.eT φ Θ ≤ n * (S.peek n).pr hit φ / τ1 :=
  ⟨s.peek_wt h c φ, s.eT_le h c n0 t0 t1 Θ hit hh φ⟩
/-- The cover, for tables of real chains. -/
theorem chain_cover {P : Ops M} (o : P.Ok cm) {u : M.U} (sy : M.valid u ≠ ∅ → M.SY) (w : M.W u) {tb : Bx M.Pl M.Vv}
    (ent : (M.supply u).ent tb) {y : σ.Hs} (hy : pj (M.has u) y = y) :
    ‖y‖ ^ 2 ≤ ev (P.H u + ∑ ω ∈ (M.supply u).s, (M.supply u).Vc ω
        - ∑ ω ∈ (M.supply u).s.filter ((M.supply u).full tb), (M.supply u).Vc ω) y
      + ‖pj (fun b => M.CoT u tb b ∨ M.CoB u tb b) y‖ ^ 2 + P.η * ‖y‖ ^ 2 := o.cover h sy w ent hy
omit h
/-- The choices of τ: 2^b τ₀ (for main_bound_plain) and (2^b ε̄ − ε)/(1 + [i = 0]·x) (for main_bound); and the Fill with ν = x + Σ c_i. -/
theorem parameters (S : Std M) (ne : ∀ Z i, (M.ok Z i).Nonempty) :
    (∀ τ0 εh, ¬ S.o → 0 < τ0 → (∀ Z i, M.eps Z i * dens (M.ok Z) i ≤ εh) → (∀ Z i, S.τ Z i = τ0 / dens (M.ok Z) i) →
      ∀ Z i, 0 < S.τ Z i ∧ S.ops.c Z i * (S.τ Z i * dens (M.ok Z) i) ≤ εh + τ0 ∧ S.ops.c Z i ≤ 1 + εh / τ0) ∧
    (∀ e, (∀ Z i, M.eps Z i * dens (M.ok Z) i < e) →
      (∀ Z i, S.τ Z i = (e / dens (M.ok Z) i - M.eps Z i) / (1 + if i = 0 then S.ops.x else 0)) →
      ∀ Z i, 0 < S.τ Z i ∧ S.ops.c Z i * (S.τ Z i * dens (M.ok Z) i) = e) ∧
    ∀ (P : Ops M) ζ, P.Ok cm → 0 < ζ → ζ ≤ 1 → 1 ≤ t → t ≤ Fintype.card M.Pl →
      ∃ Φ : FPar, P.Fit Φ cm r t ∧ Φ.ν = P.x + ∑ i ∈ range r, cm i ∧ Φ.ζ = ζ ∧ Φ.N = Fintype.card M.Pl ∧ Φ.N' = t ∧
        Φ.J = ⌈Real.logb (5 / 4) (2 * t / ζ)⌉₊ :=
  ⟨fun _ _ a b => tau_flat S a b ne, fun _ => tau_round S ne, fun P _ o => fit_ex P o r⟩
/-- All programs have weight at most 1, and all games are collapsing games for the named hashes. -/
theorem programs {I : Inst σ} {Φ : FPar} {η : ℝ} (o : I.Ok cm Φ r n t lb η) (n0 : 0 < n) (r0 : 0 < r) {Q : EP}
    (hQ : Q.Hyp) (hν : Q.ν = Φ.ν) :
    ((I.P.entryD cm r n).Valid I.M.hd ∧ (I.P.entryH cm r n).Valid I.M.h) ∧
    ∀ p₀, p₀ = I.plain Φ n ∨ p₀ = I.amp Φ Q n ∨ p₀ = I.once Φ Q n →
      (grid Φ.J lb ((I.P.eng Φ I.φ).game p₀)).Valid I.M.h ∧ ∀ c, ((I.P.eng Φ I.φ).find p₀).wt c ≤ ‖c‖ ^ 2 :=
  ⟨o.entry_valid, by
    rintro _ (rfl | rfl | rfl)
    exacts [(o.after (o.plain_wt n0)).imp_left grid_valid, (o.after fun c => (o.starts n0 r0 hQ hν c).1).imp_left grid_valid,
      (o.after fun c => (o.starts n0 r0 hQ hν c).2).imp_left grid_valid]⟩
theorem p_le_b (I : Inst σ) (Θ : I.M.U → Prop) : I.p Θ ≤ I.b Θ := Ops.p_le (P := I.P) (Φ := ⟨0, 0, 0, 0, 0, 0, 0⟩) _ _
/-- The main bound for any filters and reads that meet the interface and whose filter term F1 is at most B for every key; a clock may supply them. -/
theorem main_bound_interface {Key : Type} [Fintype Key] {π : Key → ℝ} {I : Key → Inst σ} {Φ : FPar} {η : ℝ}
    (o : ∀ k, (I k).Ok cm Φ r n t lb η) (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) (n0 : 0 < n) (r0 : 0 < r)
    {B Cd Ch Cf X eT ω0 : ℝ} (f1 : ∀ k, (I k).P.F1 (I k).φ ≤ B) (w : ∀ k, (I k).W) {Q : EP} (hQ : Q.Hyp) (hν : Q.ν = Φ.ν)
    (c0 : 0 < 1 - Q.e2 - (η + Φ.ζ)) (hC : 1 ≤ Q.C) (ω : 0 ≤ ω0) (hm : 1 ≤ 2 * ((1 - Q.δ) ^ 2 * (ω0 / n)) * Q.m ^ 2)
    (hδ : 4 * Q.C * Q.m ^ 2 * Q.ν * Q.δ ^ 2 ≤ (1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C) * ω0)
    (Θ : ∀ k, (I k).M.U → Prop) (he : ∑ k, π k * (I k).P.eT (I k).φ (Θ k) ≤ eT)
    (a : AdvIn π I cm r n Cd Ch) (c : AdvRun π I Φ lb (fun k => (I k).amp Φ Q n) Cf X) :
    ∑ k, π k * (I k).p (Θ k) ≤ (B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) + eT) / Q.e1 + ω0
      + (ω0 + (Φ.J / 2 * (lb * Cf) + X) / ((1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C))) :=
  main_amp_bound o π0 π1 n0 f1 a hQ hν r0 w c0 he hC ω hm hδ c
end model

section two
variable {W X Y Pt K Rs Pl Key : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key]
/-- The closed forms: Λ for single queries and for layers; res and κ for a budget Q on each of two oracles. -/
theorem budget_closed_forms (β : Bg) (Γ N : ℕ) (ϵ : ℝ) :
    (β.g = 1 → β.d = β.q → β.Lam = 2 * β.q + √(β.qc + β.rb)) ∧
    (β.g = √(β.q / β.d) → β.Lam = 2 * √(β.d * β.q) + √(β.qc + β.rb)) ∧
    (β.Qn = 2 * β.Q → β.res Γ N ≤ 64 * Γ * β.Q ^ 3 / N ∧ β.res Γ N ≤ 64 * β.Q ^ 2 * (Γ / N) * ((2 * √β.p + β.p) * β.Q) ∧
      kap β Γ N ϵ ≤ (β.Lam * √ϵ + √(64 * Γ * β.Q ^ 3 / N)) ^ 2 + (4 * β.Q + 29 * β.Q ^ 3) / N) := by
  refine ⟨fun a b => by rw [Bg.Lam, a, b, mul_one], fun a => ?_, fun a => ?_⟩
  · rw [Bg.Lam, a, mul_assoc, ← Real.sqrt_sq (Nat.cast_nonneg β.d), ← Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg β.d)]
    congr 3
    rcases eq_or_ne (β.d : ℝ) 0 with z | z
    · simp [z]
    · field_simp
  · have p := β.p0
    have g := β.hg
    have r : β.res Γ N ≤ 64 * Γ * β.Q ^ 3 / N := by
      rw [Bg.res, a, show 64 * Γ * (β.Q : ℝ) ^ 3 = 16 * Γ * ((2 * β.Q : ℕ) : ℝ) ^ 2 * (1 * β.Q) by push_cast; ring]
      gcongr; exact min_le_left _ _
    refine ⟨r, ?_, ?_⟩
    · rw [Bg.res, a, show 64 * (β.Q : ℝ) ^ 2 * (Γ / N) * ((2 * √β.p + β.p) * β.Q)
        = 16 * Γ * ((2 * β.Q : ℕ) : ℝ) ^ 2 * ((2 * √β.p + β.p) * β.Q) / N by push_cast; ring]
      gcongr; exact min_le_right _ _
    · have L : 0 ≤ β.Lam := by rw [Bg.Lam]; positivity
      have c : (0 : ℝ) ≤ β.Q ^ 3 := by positivity
      rw [kap, a]
      gcongr ((_ + √?_) ^ 2 + ?_ / _)
      push_cast; nlinarith
/-- 1.03(Λ²ε̄ + c̄·res) + nΣ c_i(Clp(h_d) + i·Clp(h)). -/
def GamB (β : Bg) (Γ N r n : ℕ) (e cb Cd Ch : ℝ) (cm : ℕ → ℝ) : ℝ :=
  1.03 * (β.Lam ^ 2 * e + cb * β.res Γ N) + n * ∑ i ∈ range r, cm i * (Cd + i * Ch)
variable {π : Key → ℝ} (π0 : ∀ κ, 0 ≤ π κ) (π1 : ∑ κ, π κ = 1) {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {pl : X → Pl}
  {Γ : ℕ} {β : Bg} {U : ∀ κ, Use (𝒯 κ) pl Γ β} {e cb η : ℝ} {cm : ℕ → ℝ} {Φ : FPar}
  {r n t lb : ℕ} (o : ∀ κ, (U κ).Ok e cb η cm Φ r n t lb) (n0 : 0 < n) {Cd Ch Cf Xc : ℝ}
  (a : AdvIn π (fun κ => (U κ).inst) cm r n Cd Ch) (Θ : ∀ κ, (U κ).M.U → Prop)
include π0 π1 o n0 a
/-- The weighted mean of Gam and the entry bound. -/
theorem f1_entry_bound : ∑ κ, π κ * (U κ).inst.P.Gam (𝒯 κ).comp.φ
    ≤ GamB β Γ (Fintype.card Y) r n e cb Cd Ch cm :=
  gam_mean (fun κ => (o κ).inst) π0 π1 n0 (fun κ => (o κ).F1) a
/-- With τ = 2^b τ₀ take e = ε̂ + τ₀ and cb = cm i = α (parameters). -/
theorem main_bound_plain (hη : η = 0) (no : ∀ κ, ¬ (U κ).o) (w : ∀ κ u, Θ κ u → (U κ).M.W u)
    (c : AdvRun π (fun κ => (U κ).inst) Φ lb (fun κ => (U κ).inst.plain Φ n) Cf Xc) :
    ∑ κ, π κ * (U κ).inst.b (Θ κ)
      ≤ GamB β Γ (Fintype.card Y) r n e cb Cd Ch cm + n * (Φ.ζ + (Φ.J / 2 * (lb * Cf) + Xc)) :=
  (main_amp_no_read (fun κ => (o κ).inst) π0 π1 n0 (fun κ => (o κ).F1) a hη (fun κ => (o κ).none (no κ)) Θ w c).trans_eq
    (by rw [GamB]; ring)
variable (r0 : 0 < r) (w : ∀ κ, (U κ).inst.W) {P : EP} (hP : P.Hyp) (hν : P.ν = Φ.ν) (c0 : 0 < 1 - P.e2 - (η + Φ.ζ))
  {eT : ℝ} (he : ∑ κ, π κ * (U κ).inst.P.eT (𝒯 κ).comp.φ (Θ κ) ≤ eT)
include r0 w hP hν c0 he
/-- eT bounds the mean of e_Θ (e_theta). -/
theorem main_bound {ω0 : ℝ} (hC : 1 ≤ P.C) (ω : 0 ≤ ω0) (hm : 1 ≤ 2 * ((1 - P.δ) ^ 2 * (ω0 / n)) * P.m ^ 2)
    (hδ : 4 * P.C * P.m ^ 2 * P.ν * P.δ ^ 2 ≤ (1 - P.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ P.C) * ω0)
    (c : AdvRun π (fun κ => (U κ).inst) Φ lb (fun κ => (U κ).inst.amp Φ P n) Cf Xc) :
    ∑ κ, π κ * (U κ).inst.p (Θ κ) ≤ (GamB β Γ (Fintype.card Y) r n e cb Cd Ch cm + eT) / P.e1 + ω0
      + (ω0 + (Φ.J / 2 * (lb * Cf) + Xc) / ((1 - P.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ P.C))) :=
  main_amp_bound (fun κ => (o κ).inst) π0 π1 n0 (fun κ => (o κ).F1) a hP hν r0 w c0 he hC ω hm hδ c
/-- With no key the last bracket is not paid if it is below 1, and b obeys the bound. -/
theorem main_bound_fixed [Unique Key] {ω0 : ℝ} (hm : 1 ≤ 2 * ((1 - P.δ) ^ 2 * (ω0 / n)) * P.m ^ 2)
    (hδ : 4 * P.C * P.m ^ 2 * P.ν * P.δ ^ 2 ≤ (1 - P.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ P.C) * ω0)
    (c : AdvRun π (fun κ => (U κ).inst) Φ lb (fun κ => (U κ).inst.amp Φ P n) Cf Xc)
    (small : Φ.J / 2 * (lb * Cf) + Xc < (1 - P.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ P.C) * (1 - ω0)) :
    (U default).inst.b (Θ default) ≤ (GamB β Γ (Fintype.card Y) r n e cb Cd Ch cm + eT) / P.e1 + ω0 :=
  main_amp_bound_fixed (fun κ => (o κ).inst) π0 π1 n0 (fun κ => (o κ).F1) a hP hν r0 w c0 he hm hδ c small
/-- Quantum advice: one copy, no Amp. -/
theorem main_bound_advice (c : AdvRun π (fun κ => (U κ).inst) Φ lb (fun κ => (U κ).inst.once Φ P n) Cf Xc) :
    (1 - P.e2 - (η + Φ.ζ)) * (1 - P.δ) ^ 2 * (∑ κ, π κ * (U κ).inst.b (Θ κ)
      - (GamB β Γ (Fintype.card Y) r n e cb Cd Ch cm + eT) / P.e1)
      ≤ n * (Φ.J / 2 * (lb * Cf) + Xc + P.ν * P.δ ^ 2) :=
  main_amp_bound_advice (fun κ => (o κ).inst) π0 π1 n0 (fun κ => (o κ).F1) a hP hν r0 w c0 he c
omit r0 w hP hν c0 he a π1
/-- e_Θ is 0 if no label of Θ has a valid word; else its mean is at most n Col(h_c)/τ₁. -/
theorem e_theta : ((∀ κ u, Θ κ u → (U κ).M.valid u = ∅) → ∑ κ, π κ * (U κ).inst.P.eT (𝒯 κ).comp.φ (Θ κ) ≤ 0) ∧
    ∀ (τ1 Xh : ℝ) (hit : ∀ κ, (U κ).M.U × (Fin k → K) → Prop), (∀ κ, (U κ).o) → 0 < τ1 → (∀ κ Z, τ1 ≤ (U κ).τ Z 0) →
      (∀ κ u, Θ κ u → ∀ Ω ∈ (U κ).M.valid u, hit κ (u, Ω)) →
      ∑ κ, π κ * ((U κ).std.peek n).pr (hit κ) (𝒯 κ).comp.φ ≤ Xh →
      ∑ κ, π κ * (U κ).inst.P.eT (𝒯 κ).comp.φ (Θ κ) ≤ n * Xh / τ1 := by
  refine ⟨fun v => (sum_eq_zero fun κ _ => by rw [(o κ).inst.ops.eT_zero _ (v κ), mul_zero]).le,
    fun τ1 Xh hit c t0 t1 hh x => ?_⟩
  refine (sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left
    ((o κ).std.eT_le (o κ).hyp (c κ) n0 t0 (t1 κ) (Θ κ) (hit κ) (hh κ) _) (π0 κ)).trans ?_
  simp only [← mul_div_assoc, mul_left_comm (π _), ← sum_div, ← mul_sum]
  gcongr
omit π0 o n0
/-- For one key: the chance of Win in the real run with random functions.  The bracket is the left
side of sound_bound when P is Cons ∧ good. -/
theorem one_key_win {𝒯 : Two W X Y Pt (Vl K k Rs)} {ι : Type} (s : Finset ι) (I : ι → Inst (sig2 W X Y Pt K Rs k))
    (hφ : ∀ i, (I i).φ = 𝒯.comp.φ) (Θ : ∀ i, (I i).M.U → Prop) (win acc : W → (Pt → Vl K k Rs) → Prop)
    (wa : ∀ w g, win w g → acc w g) (P short : B2 W X Y Pt (Vl K k Rs) → Prop)
    (force : ∀ b, win b.1.1 b.2 → P b → ¬ short b → ∃ i ∈ s, ∃ u, Θ i u ∧ (I i).M.occ u b) :
    𝒯.Pr win ≤ ‖pj short 𝒯.comp.φ‖ ^ 2 + (𝒯.Pr acc - ‖pj (fun b => acc b.1.1 b.2 ∧ P b) 𝒯.comp.φ‖ ^ 2)
      + ∑ i ∈ s, (I i).p (Θ i) := by
  simp only [Inst.p, hφ]
  exact split s win acc wa P short _ force
include π0 π1 in
/-- Whole, mean over keys: Pr[Win] ≤ Pr[Short] + κ + Σ over the uses of the bound of main_bound.
W may fail on bad labels; 4Cm² times their chance joins Hash. -/
theorem win_bound_case {ϵ Sh : ℝ} (S : ∀ κ, Seal (𝒯 κ) pl Γ β) (hS : ∀ κ, (S κ).Ok ϵ)
    {ι : Type} (s : Finset ι) (ν : ι → QueryEngine.Num) (U : ∀ i κ, Use (𝒯 κ) pl (ν i).Γ (ν i).β)
    (Θ bad : ∀ i κ, (U i κ).M.U → Prop) (h : ∀ i ∈ s, Full π (ν i) (U i) (Θ i) (bad i))
    (win : Key → W → (Pt → Vl K k Rs) → Prop)
    (wa : ∀ κ w g, win κ w g → (S κ).acc w g) (short : Key → B2 W X Y Pt (Vl K k Rs) → Prop)
    (hs : ∑ κ, π κ * ‖pj (short κ) (𝒯 κ).comp.φ‖ ^ 2 ≤ Sh)
    (force : ∀ κ b, win κ b.1.1 b.2 → (S κ).Pi b → ¬ short κ b → ∃ i ∈ s, ∃ u, Θ i κ u ∧ (U i κ).M.occ u b) :
    ∑ κ, π κ * (𝒯 κ).Pr (win κ) ≤ Sh + kap β Γ (Fintype.card Y) ϵ + ∑ i ∈ s, (ν i).bound (Fintype.card Y) :=
  top π0 π1 S hS s ν U Θ bad h win wa short hs force
include π0 π1 in
/-- The same with any bounds p i on any events e i of the final state. -/
theorem win_bound_events {ϵ Sh : ℝ} (S : ∀ κ, Seal (𝒯 κ) pl Γ β) (hS : ∀ κ, (S κ).Ok ϵ)
    {ι : Type} (s : Finset ι) (e : ι → Key → B2 W X Y Pt (Vl K k Rs) → Prop) (p : ι → ℝ)
    (h : ∀ i ∈ s, ∑ κ, π κ * ‖pj (e i κ) (𝒯 κ).comp.φ‖ ^ 2 ≤ p i) (win : Key → W → (Pt → Vl K k Rs) → Prop)
    (wa : ∀ κ w g, win κ w g → (S κ).acc w g) (short : Key → B2 W X Y Pt (Vl K k Rs) → Prop)
    (hs : ∑ κ, π κ * ‖pj (short κ) (𝒯 κ).comp.φ‖ ^ 2 ≤ Sh)
    (force : ∀ κ b, win κ b.1.1 b.2 → (S κ).Pi b → ¬ short κ b → ∃ i ∈ s, e i κ b) :
    ∑ κ, π κ * (𝒯 κ).Pr (win κ) ≤ Sh + kap β Γ (Fintype.card Y) ϵ + ∑ i ∈ s, p i :=
  top0 π0 π1 S hS s e p h win wa short hs force
include π0 π1 in
/-- A selected label in Θ or a charged form; the main term and the entry games are paid once.
The first part says that the second use is an instance, so its programs are valid (theorem programs). -/
theorem charged_bound {ν ν' : QueryEngine.Num} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} {Θ bad bad' : ∀ κ, (U κ).M.U → Prop}
    (h : Full π ν U Θ bad) {C : ∀ κ, Charge (U κ)} (c : ∀ κ, (C κ).Ok ν') (hr : ν'.r = ν.r) (ht : ν'.t = ν.t)
    (hl : ν'.lb = ν.lb) (h' : Second π ν' (fun κ => (C κ).inst) bad') (he : 1.03 * ν.P.e1 ≤ ν'.P.e1) :
    (∀ κ, (C κ).inst.Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) ∧
    ∑ κ, π κ * ‖pj (fun b => ∃ u, (U κ).M.occ u b ∧ (Θ κ u ∨ (C κ).N u.1 u.2.2 b)) (𝒯 κ).comp.φ‖ ^ 2
      ≤ ν.bound (Fintype.card Y) + ν'.second :=
  ⟨Charge.inst_ok h c hr ht hl, once π0 π1 h c hr ht hl h' he⟩
/-- Search: a run names a point whose value is marked with chance at most Λ²δ. -/
theorem search {Val : Type} [Fintype Val] [DecidableEq Val] [Nonempty Val] {𝒯 : Two W X Y Pt Val} (f : 𝒯.Fl β.d)
    {𝒵 : Finset Pt} (B : f.Bud 𝒵 β.q β.qc β.Q) (names : Pt → W → Prop)
    (hn : ∀ w, ((𝒵.filter fun z => names z w).card : ℝ) ≤ β.rb) (D : Pt → (Pt → Val) → Finset Val)
    (own : ∀ z g v, D z (Function.update g z v) = D z g) {δ : ℝ} (δ0 : 0 ≤ δ)
    (hD : ∀ z g, ((D z g).card : ℝ) ≤ δ * Fintype.card Val) :
    𝒯.Pr (fun w g => ∃ z ∈ 𝒵, names z w ∧ g z ∈ D z g) ≤ β.Lam ^ 2 * δ := QueryEngine.search f B names hn D own δ0 hD
/-- Non-vacuity: all hypotheses of the main bound hold for the data Toy.M with reads on, a form is selected surely, and the bound is ≤ 1/2. -/
theorem main_instance (Ω : Fin 1 → K) (hK : 16 ≤ Fintype.card K) :
    ∃ (ν : QueryEngine.Num) (U : Unit → Use (Toy.T Ω) (fun _ => ()) ν.Γ ν.β), (U ()).o ∧ (U ()).M = Toy.M Ω ∧
    Full (𝒯 := fun _ => Toy.T Ω) (fun _ => 1) ν U (fun κ u => (U κ).M.valid u = ∅) (fun _ _ => False) ∧
    (U ()).inst.p (fun _ => True) = 1 ∧ ν.bound 1 ≤ 1 / 2 := Toy.works Ω hK
end two

/-- The points (ty, x, i, d_0 … d_i, link) of the compiler give the clauses lvl_fst, lvl_below, pt0, shown, zero,
links, only, count of Data.Hyp, the digest of a point, and the number of points shown. -/
theorem points {A Val St Dg Lk Oth : Type} [Fintype St] [Fintype Dg] [Fintype Lk] [Fintype Oth] {r n : ℕ}
    (F : Fmt A Val St Dg Lk Oth r n) :
    (∀ z, Fmt.lvl (F.fst z) = 0) ∧ (∀ z v, ∀ j < Fmt.lvl z, Fmt.lvl (F.below z j v) = j) ∧
    (∀ z rd ok b f, F.Loc z rd ok b f → (hr : rd ≤ r + 1) → F.pt z 0 b.1 = z ∧ ∀ i, (hi : i < rd) →
      (F.shows (F.pt z i b.1) b.1 ∧ F.fst (F.pt z i b.1) = z ∧ Fmt.lvl (F.pt z i b.1) = i) ∧ b.2 (F.pt z i b.1) ∈ ok i ∧
      (∀ j, j + 1 < i → F.pt z (j + 1) b.1 = F.below (F.pt z i b.1) (j + 1) (b.2 (F.pt z j b.1))) ∧
      F.dig (F.pt z i b.1) = f.ds ⟨i, by omega⟩) ∧
    (∀ z rd ok b f, F.Loc (F.fst z) rd ok b f → F.shows z b.1 → Fmt.lvl z < rd ∧ F.pt (F.fst z) (Fmt.lvl z) b.1 = z) ∧
    (∀ (p : Pnt St Dg Lk Oth r → Prop) a, (∀ z, p z → ∃ f, (∃ j, F.frm a j = some f) ∧ F.point f 0 = z) →
      (univ.filter p).card ≤ n) ∧
    ∀ a, (univ.filter fun z => F.shows z a).card ≤ n * (r + 1) :=
  ⟨F.lvl_fst, F.lvl_below, fun _ _ _ _ _ l => l.facts, fun _ _ _ _ _ l => l.only, Fmt.count, Fmt.count_shown⟩

end EngineResults
