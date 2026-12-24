import QuantumRewinding.EffectIndependence
import QuantumEngine.CentredFill
import QuantumEngine.RandomFunctionGames
import QuantumEngine.TagsBadCoin
import QuantumEngine.ManySessionEntry
import QuantumEngine.LoggedRepeats
/-! Parameter choices and counts of turns, centring, the bridge to the collapsing games of game_gap_bound, the strata bound, sessions, and the logged run. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace EngineResults
open QueryEngine Classical

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section counts
open Real
/-- Test uses the powers 0, …, n − 1 of Rot, and n − 1 < 2.5/arsinh √τ. -/
theorem count_test {τ : ℝ} (hτ : 0 < τ) : ((tpar τ).2 : ℝ) - 1 < 2.5 / arsinh √τ :=
  tpar_calls hτ
/-- Centred at n/2, no power exceeds K₀ − 2. -/
theorem count_test_centred {τ τ0 : ℝ} (h0 : 0 < τ0) (h : τ0 ≤ τ) : (tpar τ).2 / 2 ≤ ⌈1.25 / arsinh √τ0⌉₊ :=
  tpar_half h0 h
/-- Fill with the chosen J, n (or more) and C; the Test of a fill game, uncentred. -/
theorem count_fill {ν ζ N N' : ℝ} (hν : 0 ≤ ν) (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) (N1 : 1 ≤ N') (NN : N' ≤ N) {J n C : ℕ}
    (hJ : J = ⌈logb (5 / 4) (2 * N' / ζ)⌉₊) (hn : ⌈28 * π * (ν + 2) * J * N / ζ⌉₊ ≤ n) (hC : C = ⌈logb (4 / 3) (6 * J / ζ)⌉₊) :
    FillPar ν ζ N N' J n C ∧ ((tpar ((ζ / (4 * J * N) / 7 / (ν + 3)) ^ 2)).2 : ℝ) - 1 < 70 * (ν + 3) * J * N / ζ + 0.01 :=
  fill_choice hν ζ0 ζ1 N1 NN hJ hn hC
/-- b ≤ 1/4 in the amplification bound. -/
theorem count_amp {y : ℝ} (y0 : 0 < y) (m : ℕ) : (4 * m ^ 2 - 1) / (3 * y) ≤ 1 / 4 ↔ m ≤ √(3 * y + 4) / 4 :=
  amp_choice y0 m
/-- The chosen parameters meet the hypotheses of dephasing and epochs; accuracy; turns of the returns, of J centred windows, and
of the Test of a fill game.  n lies between π√ν/η and (1 + 2⁻⁹)(π√ν/η + 1). -/
theorem count_flat_fill {ν ℓ t ζ ζ1 : ℝ} (hν : 2 ^ 40 ≤ ν) (hℓ : 200 ≤ ℓ) (ζ0 : 0 < ζ) (ζ2 : ζ ≤ 1) (z0 : 0 < ζ1) (zt : ζ1 < t)
    {P : UP} (pν : P.ν = ν) (pe : P.e0 = 1 / 2 ^ 10) (pℓ : P.ℓ = ℓ) (pJ : P.J = ⌈logb 1.63 (t / ζ1)⌉₊)
    (pμ : P.μ0 = (1.63 ^ P.J)⁻¹) (pη : P.η = ζ / (2.25 * P.J * ℓ)) (small : 1000 * P.η ≤ P.μ0)
    (n0 : π * √ν / P.η ≤ P.n) (n1 : P.n ≤ (1 + 1 / 2 ^ 9) * (π * √ν / P.η + 1)) (pn : P.n' = ⌈32 * √ν⌉₊) (pR : P.R = 100) :
    P.Hyp ∧ P.μ0 * t + P.J * (2.25 * P.ℓ * P.η + (3 / 4) ^ P.R) ≤ ζ1 + ζ + P.J / 2 ^ 40 ∧
    P.R * (P.n' + 1) ≤ 2 ^ 12 * √ν ∧ P.J * (P.n / 2) ≤ 3.55 * P.J ^ 2 * ℓ / ζ * √ν ∧
    ((tpar ((0.894 * P.η / (2 * √ν + 7)) ^ 2)).2 : ℝ) - 1 < (5.6 * √ν + 20) / P.η ∧
    (5.6 * √ν + 20) / P.η ≤ 12.7 * P.J * ℓ / ζ * √ν :=
  up_choice hν hℓ ζ0 ζ2 z0 zt pν pe pℓ pJ pμ pη small n0 n1 pn pR
/-- Cut and the Dephase of the entry: the centred window has powers up to 9N/16. -/
theorem count_flat_entry {P : UP} (h : P.Hyp) {e e2 lam δ : ℝ} (z : 0 ≤ P.e0) (e0 : 0 < e) (l0 : 0 < lam) (e12 : e + P.e0 < e2)
    (eν : e2 ≤ P.ν) (δ0 : 0 < δ) (δ1 : δ ≤ 1) {m : ℕ} (m0 : 0 < m) (C : ℕ) :
    ∃ Q : EU, Q.Hyp P ∧ Q.e = e ∧ Q.e2 = e2 ∧ Q.lam = lam ∧ Q.δ = δ ∧ Q.m = m ∧ Q.C = C ∧ Q.η = 1 / 2 ^ 11 ∧
      16 ∣ Q.N ∧ 16 * ((Q.N + Q.N1) / 2) = 9 * Q.N ∧ Q.n = 9 * (Q.N / 8 + 1) ∧
      Q.N ≤ 16 + √P.ν * log (36 / δ) / (√e2 - √(e + P.e0)) ∧ Q.nD / 2 ≤ 2 ^ 12 * √P.ν :=
  eu_choice h z e0 l0 e12 eν δ0 δ1 m0 C
end counts
section centre
variable {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F}
/-- Rot^(−j) = R Rot^j R for either reflection R. -/
theorem centre_inverse (hι : PIso ι) (hY : Proj Y) (j : ℕ) :
    ((Rot ι Y)†) ^ j = (2 * (ι ∘ₗ ι†) - 1) * Rot ι Y ^ j * (2 * (ι ∘ₗ ι†) - 1) ∧
    ((Rot ι Y)†) ^ j = (1 - 2 * Y) * Rot ι Y ^ j * (1 - 2 * Y) :=
  rot_inv hι hY j
/-- Centred powers. -/
theorem centre_powers {R : F →ₗ[ℂ] F} (u : Uni R) (k j : ℕ) : (R†) ^ k * R ^ j = if k ≤ j then R ^ (j - k) else (R†) ^ (k - j) :=
  centred u k j
/-- A unitary after Test, such as Rot^(−k), keeps its effect. -/
theorem centre_test {U : F →ₗ[ℂ] F} (u : Uni U) (μ : ℝ) (n : ℕ) :
    ι† ∘ₗ ((U * testK (Rot ι Y) μ n)† * (U * testK (Rot ι Y) μ n)) ∘ₗ ι = test ι Y μ n :=
  test_centre u μ n
/-- The same for Cut, for any window. -/
theorem centre_cut {U : F →ₗ[ℂ] F} (u : Uni U) (w : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    (amp U ∘ₗ pe ι Y w n)† ∘ₗ flag θ n ∘ₗ (amp U ∘ₗ pe ι Y w n) = (pe ι Y w n)† ∘ₗ flag θ n ∘ₗ pe ι Y w n :=
  cut_centre u w θ n
/-- Rot^(−k) keeps each plane and the length in it. -/
theorem centre_plane (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) {θ : ℝ} {v : E} (hv : (ι† ∘ₗ Y ∘ₗ ι) v = ((Real.sin θ ^ 2 : ℝ) : ℂ) • v)
    (k : ℕ) (x : ℂ × ℂ) : ∃ y : ℂ × ℂ, pln (Real.sin θ ^ 2) y = pln (Real.sin θ ^ 2) x ∧
    (((Rot ι Y)†) ^ k) (x.1 • (1 - Y) (ι v) + x.2 • Y (ι v)) = y.1 • (1 - Y) (ι v) + y.2 • Y (ι v) :=
  ⟨_, pln_bk θ k x, back_plane hι hY hv k x⟩
/-- The estimate for the Fill whose Dephase uses the powers −k, …, n − 1 − k, with its own games. -/
theorem centre_fill {Ω Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
    {s : FillIn E F Ω Pl Vv Str Dg} {h : ℕ → Str → Dg} {lb : ℕ} (o : s.Ok h lb) (k : ℕ) :
    FillSpec s.H s.S.Vc s.S.s s.S.full s.ζ (s.S.fill s.H s.ν (dpC k s.n s.C) s.J (s.ζ / (2 * s.N')) fun _ => none)
      (fun x => 6 / 14.21 * ∑ j ∈ range s.J, ∑ l ∈ range lb, Game.diff (s.S.game s.ch s.H s.ν (s.ζ / (4 * s.J * s.N))
        (dpC k s.n s.C) l j (s.ζ / (2 * s.N')) fun _ => none) x) ∧
    ∀ j l, Game.Valid (h l) (s.S.game s.ch s.H s.ν (s.ζ / (4 * s.J * s.N)) (dpC k s.n s.C) l j (s.ζ / (2 * s.N'))
      fun _ => none) :=
  fill_centre o k
end centre
section tags
open TagCount
variable {St Ps A Val : Type} [Fintype St] [DecidableEq St] [Fintype Ps] [DecidableEq Ps] [Fintype A] [Fintype Val]
  [DecidableEq Val] [Nonempty Val] (hs : 256 ≤ Fintype.card Ps) (Y : St × Ps → Val) {a R : ℕ} (ha : a = 1 ∨ a = 2)
  (hl : Fintype.card (St × Ps) * 2 ^ 16 ≤ Fintype.card Val)
include hs ha hl
/-- t = |St| strata of s = ℓ/t = |Ps| columns; π is any law of the coins that gives each pair (O, R) chance
at most c.  For c = 1/(s^t C(t,R)) the bracket is q. -/
theorem strata_bracket (hR : R + a ≤ 15) {Co : Type} (s : Finset Co) (π : Co → ℝ) (π0 : ∀ ρ, 0 ≤ π ρ) (O : Co → St → Ps)
    (T : Co → Finset St) (hT : ∀ ρ ∈ s, (T ρ).card = R) {c : ℝ} (hc : ∀ o t, ∑ ρ ∈ s with (T ρ, O ρ) = (t, o), π ρ ≤ c)
    {X : Co → Sp A (St × Ps) Val →ₗ[ℂ] Sp A (St × Ps) Val} (hX : ∀ ρ ∈ s, Keeps (X ρ)) (ψ : Sp A (St × Ps) Val) :
    ∑ ρ ∈ s, π ρ * ‖hit Y a (O ρ) (T ρ) (X ρ ψ)‖ ^ 2
      ≤ 1.003 * (R + a - 1).choose R * (c * Fintype.card Ps ^ Fintype.card St / Fintype.card Ps ^ R) * ‖ψ‖ ^ 2 :=
  tags hs Y ha hl hR s π π0 O T hT hc hX ψ
/-- |S° X P̄|² ≤ e: C_z is the outer register, y lies in the image of P̄, Derive succeeds on s. -/
theorem strata_bracket_cell (hR : R + a ≤ 15) {Co : Type} [Fintype Co] (ok s : Finset Co) (O : Co → St → Ps) (T : Co → Finset St)
    (hT : ∀ ρ ∈ s, (T ρ).card = R) {c : ℝ} (hc : ∀ o t, (((ok ∩ s).filter fun ρ => (T ρ, O ρ) = (t, o)).card : ℝ) ≤ c * ok.card)
    {X : Co → Sp A (St × Ps) Val →ₗ[ℂ] Sp A (St × Ps) Val} (hX : ∀ ρ, Keeps (X ρ)) (ψ : Sp A (St × Ps) Val)
    (y : Reg Co (Sp A (St × Ps) Val)) (hy : ∀ ρ, y ρ = if ρ ∈ ok then ψ else 0) :
    ‖blk (fun ρ => if ρ ∈ s then hit Y a (O ρ) (T ρ) else 0) (blk X y)‖ ^ 2
      ≤ 1.003 * (R + a - 1).choose R * (c * Fintype.card Ps ^ Fintype.card St / Fintype.card Ps ^ R) * ‖y‖ ^ 2 :=
  tags_cell hs Y ha hl hR ok s O T hT hc hX ψ y hy
end tags
/-- The frame bound with ε + e, from bounds frame by frame. -/
theorem frame_bound_sum {T : Type} [Fintype T] (f : Frames T E) {Pi Pb D1 D2 : E →ₗ[ℂ] E} (hPi : Proj Pi) (hPb : Proj Pb)
    (h1 : Proj D1) (h2 : Proj D2) (o : D1 * D2 = 0) (c : (D1 + D2) * Pi = D1 + D2) {τ ε e : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε + e)
    (b1 : ∀ t x, ‖D1 (f.A t (Pb x))‖ ^ 2 ≤ ε * ‖x‖ ^ 2) (b2 : ∀ t x, ‖D2 (f.A t (Pb x))‖ ^ 2 ≤ e * ‖x‖ ^ 2) :
    D1 + D2 ≼ ((1 + (ε + e) / τ : ℝ) : ℂ) • f.filt Pi Pb τ :=
  bad_two f hPi hPb h1 h2 o c hτ hε b1 b2
/-- Dephase (every sum over its histories) and Test depend only on the effect ι†Yι. -/
theorem realisation_fill {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} {ι' : E →ₗ[ℂ] G} {Y' : G →ₗ[ℂ] G} (hι : ι† ∘ₗ ι = 1)
    (hY : Proj Y) (hι' : ι'† ∘ₗ ι' = 1) (hY' : Proj Y') (e : ι'† ∘ₗ Y' ∘ₗ ι' = ι† ∘ₗ Y ∘ₗ ι) :
    (∀ n C f x, (dephase ι Y n C).ex f x = (dephase ι' Y' n C).ex f x) ∧ ∀ μ n, test ι Y μ n = test ι' Y' μ n :=
  ⟨dephase_indep hι hY rfl hι' hY' e, test_indep hι hY rfl hι' hY' e⟩
section centredQ
variable {W X Y Pt K Rs Pl Key : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key] {pl : X → Pl} {𝒯 : Key → Two W X Y Pt (Vl K k Rs)}
  {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : QueryEngine.Num} {y : ℝ}
include π0 π1
/-- The main bound (linear form) with the centred Fill, for any filters: programs, keyed bound, and no key. -/
theorem main_bound_centred {σ : Sig} {I : Key → Inst σ} {Θ bad : ∀ κ, (I κ).M.U → Prop}
    (o : ∀ κ, (I κ).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) {B : ℝ} (f1 : ∀ κ, (I κ).P.F1 (I κ).φ ≤ B) (h : RestCen π ν y I Θ bad) :
    (∀ κ, (grid ν.Φ.J ν.lb (((I κ).P.eng ν.Φ (I κ).φ).gameC ((I κ).amp ν.Φ ν.P ν.n))).Valid (I κ).M.h ∧
      ∀ c, (((I κ).P.eng ν.Φ (I κ).φ).findC ((I κ).amp ν.Φ ν.P ν.n)).wt c ≤ ‖c‖ ^ 2) ∧
    ∑ κ, π κ * (I κ).p (Θ κ) ≤ ν.main B + ν.ph y / (1 - ν.P.δ) ^ 2 ∧
    ∀ [Unique Key], ν.ph y < 1 → (I default).b (Θ default) ≤ ν.main B + ν.n * ν.ph y / y / (1 - ν.P.δ) ^ 2 :=
  ⟨fun κ => (o κ).afterC fun c => ((o κ).starts h.n0 h.r0 h.par h.hν c).1, h.bound π0 π1 o f1, h.fixed π0 π1 o f1⟩
variable {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} {Θ bad bad' : ∀ κ, (U κ).M.U → Prop} (h : FullCen π ν y U Θ bad)
include h
/-- charged_bound with the centred Fill, in the two-oracle model. -/
theorem reuse_bound_centred {ν' : QueryEngine.Num} {y' : ℝ} {C : ∀ κ, Charge (U κ)} (c : ∀ κ, (C κ).Ok ν') (hr : ν'.r = ν.r) (ht : ν'.t = ν.t)
    (hl : ν'.lb = ν.lb) (h' : SecondCen π ν' y' (fun κ => (C κ).inst) bad') (he : 1.03 * ν.P.e1 ≤ ν'.P.e1) :
    (∀ κ, (C κ).inst.Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) ∧
    ∑ κ, π κ * ‖pj (fun b => ∃ u, (U κ).M.occ u b ∧ (Θ κ u ∨ (C κ).N u.1 u.2.2 b)) (𝒯 κ).comp.φ‖ ^ 2
      ≤ ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2 + ν'.ph y' / (1 - ν'.P.δ) ^ 2 :=
  onceCen π0 π1 h c hr ht hl h' he
end centredQ
section bridge
variable {W X Y Dg : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Dg]
  {k : ℕ} {cut : Y → Dg} {i : W → ℂ} (hi : ∑ w, ‖i w‖ ^ 2 = 1) {dg : W → Fin k → Dg} {tup : W → Fin k → X} (acc : W → Prop)
include hi
/-- Two stages with a function H are a collapsing game for cut ∘ H on k registers, and the mean gap over uniform H is
the difference that game_gap_bound bounds. -/
theorem yard_game {𝒮 𝒯 : Stage W X Y} (pre : Pre cut (𝒮.out i) dg tup) :
    (∀ H, (yGame (𝒮.out i H) (𝒯.mat H 𝒯.q) dg tup acc).Valid fun x j => cut (H (x j))) ∧
    ∑ H : X → Y, (Fintype.card (X → Y) : ℝ)⁻¹ * (yGame (𝒮.out i H) (𝒯.mat H 𝒯.q) dg tup acc).diff 1
      = accPr (𝒮.out i) acc (fun H => 𝒯.mat H 𝒯.q) dg - accPr (𝒮.out i) acc (fun H => 𝒯.mat H 𝒯.q) fun w => (dg w, tup w) :=
  ⟨fun H => yGame_valid (𝒮.mat_uni H _) (𝒯.mat_uni H _) hi (fun w n => funext (pre H w n)) acc, yGame_mean _ _ _ _ _⟩
/-- The same for layers. -/
theorem yard_game_layers {𝒮 𝒯 : Deep W X Y} (pre : Pre cut (𝒮.out i) dg tup) :
    (∀ H, (yGame (𝒮.out i H) (𝒯.mat H 𝒯.q) dg tup acc).Valid fun x j => cut (H (x j))) ∧
    ∑ H : X → Y, (Fintype.card (X → Y) : ℝ)⁻¹ * (yGame (𝒮.out i H) (𝒯.mat H 𝒯.q) dg tup acc).diff 1
      = accPr (𝒮.out i) acc (fun H => 𝒯.mat H 𝒯.q) dg - accPr (𝒮.out i) acc (fun H => 𝒯.mat H 𝒯.q) fun w => (dg w, tup w) :=
  ⟨fun H => yGame_valid (𝒮.mat_uni H _) (𝒯.mat_uni H _) hi (fun w n => funext (pre H w n)) acc, yGame_mean _ _ _ _ _⟩
end bridge
section sessions
variable {σ : Sig}
/-- The many-session program and the one-session program are games for h_*; the second has 1/k of the gap. -/
theorem sessions_games {M : QueryEngine.Data σ} {k : ℕ} (L : Sess M k) {P : Ops M} {cm : ℕ → ℝ} {r n t lb : ℕ} (h : M.Hyp r n t lb)
    (o : P.Ok cm) (p : L.Pre) (n0 : 0 < n) (r0 : 0 < r) :
    ((L.many P cm r n).Valid (fun m j => M.hw (m j)) ∧ (L.one P cm r n).Valid M.hw) ∧
    ∀ φ, (L.many P cm r n).diff φ = k * (L.one P cm r n).diff φ := ⟨L.valid' h o p, L.many_one n0 r0 o.cm0⟩
variable {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {M : Key → QueryEngine.Data σ} {ks : ℕ}
  (L : ∀ k, Sess (M k) ks) (S : ∀ k, Std (M k)) (φ : Key → σ.Hs)
include π0 π1
/-- The entry games gain n Σ c_i times the gap. -/
theorem sessions_entry {cm : ℕ → ℝ} {r n t lb : ℕ} {e B Cd Ch Cs : ℝ} (h : ∀ k, (M k).Hyp r n t lb) (s : ∀ k, (S k).Hyp e cm)
    (ff : ∀ k z, (M k).fst ((M k).fst z) = (M k).fst z) (nv : ∀ k, ¬ (S k).o → ∀ u, (L k).valid u = ∅) (n0 : 0 < n)
    (f1 : ∀ k, (S k).ops.F1 (φ k) ≤ B) (a : AdvIn π (sessInst L S φ) cm r n Cd Ch)
    (g : |∑ k, π k * ((L k).many (S k).ops cm r n).diff (φ k)| ≤ Cs) :
    ∑ k, π k * (sessInst L S φ k).P.Gam (φ k)
      ≤ B + n * ((∑ i ∈ range r, cm i) * Cs) + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) :=
  sess_gam π0 π1 L S φ h s ff nv n0 f1 a g
/-- The main bound (linear form) for labels that also hold the inputs. -/
theorem sessions_main_bound {ν : QueryEngine.Num} {y B Cs : ℝ} (h : ∀ k, (M k).Hyp ν.r ν.n ν.t ν.lb) (s : ∀ k, (S k).Hyp ν.e ν.cm)
    (ff : ∀ k z, (M k).fst ((M k).fst z) = (M k).fst z) (nv : ∀ k, ¬ (S k).o → ∀ u, (L k).valid u = ∅)
    (u : ∀ k, ‖φ k‖ ^ 2 = 1) (fit : ∀ k, (S k).ops.Fit ν.Φ ν.cm ν.r ν.t) (hη : ∀ k, (S k).ops.η ≤ ν.η)
    (f1 : ∀ k, (S k).ops.F1 (φ k) ≤ B) {Θ bad : ∀ k, (sessInst L S φ k).M.U → Prop} (R : RestL π ν y (sessInst L S φ) Θ bad)
    (g : |∑ k, π k * ((L k).many (S k).ops ν.cm ν.r ν.n).diff (φ k)| ≤ Cs) :
    (∀ k, (sessInst L S φ k).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) ∧ ∑ k, π k * (sessInst L S φ k).p (Θ k)
      ≤ ν.main (B + ν.n * ((∑ i ∈ range ν.r, ν.cm i) * Cs)) + ν.ph y / (1 - ν.P.δ) ^ 2 :=
  sess_Q π0 π1 L S φ h s ff nv u fit hη f1 R g
end sessions
section logged
variable {W X Y Pt Val : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val] {𝒯 : Two W X Y Pt Val} (c : 𝒯.Cl)
/-- The logged run: its steps, its law, and the values of logged cells. -/
theorem logged_run : (∀ t, c.st (t + 1) = 𝒯.V (t + 1) ((if c.cl t then 1 else c.K t) (𝒯.N t (c.K t (𝒯.O t (c.st t)))))) ∧
    (∀ p : W → (Pt → Val) → Prop, ‖pj (fun b => p b.1.1 b.2) (c.st 𝒯.q)‖ ^ 2 = 𝒯.Pr p) ∧
    ∀ b, c.st 𝒯.q b ≠ 0 → ∃ H : X → Y, 𝒯.real H b.2 b.1.1 ≠ 0 ∧ ∀ x ∈ c.lg 𝒯.q b.1.1, b.1.2 x = some (H x) :=
  ⟨c.st_succ, c.st_pr, fun _ => c.st_log⟩
variable {x y : ℝ} (hx : (((range 𝒯.q).filter fun t => ¬ c.cl t).card : ℝ) ≤ x) (hy : (((range 𝒯.q).filter c.cl).card : ℝ) ≤ y)
include hx hy
/-- Repeats in the logged run; 𝒯.q = 2Q gives 36. -/
theorem logged_rep_bound : ‖pj (fun b => Rep b.1.2) (c.st 𝒯.q)‖ ^ 2 ≤ 18 * (2 * x + √y) ^ 2 * 𝒯.q / Fintype.card Y ∧
    ∀ {Pl : Type} [LinearOrder X] (pl : X → Pl) (log : W → DB X Y), 𝒯.True' log →
      (∀ H g w, 𝒯.real H g w ≠ 0 → ∀ a, log w a ≠ none → a ∈ c.lg 𝒯.q w) →
      ‖pj (fun b => ¬ Cons pl (log b.1.1) b.1.2) (c.st 𝒯.q)‖ ^ 2 ≤ 18 * (2 * x + √y) ^ 2 * 𝒯.q / Fintype.card Y :=
  ⟨c.rep hx hy le_rfl, c.cons hx hy⟩
omit hx hy in
/-- Non-vacuity: the toy asks its name classically. -/
theorem logged_instance [LinearOrder X] (a : X) : ∃ c : (toy (Y := Y) (Val := Val) a).Cl, ∀ t, c.cl t :=
  ⟨⟨fun _ => True, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩, fun _ => trivial⟩
end logged
/-- Non-vacuity of the centred form: with injective hashes, any instance of the linear form is one. -/
theorem centred_instance {σ : Sig} {ν : QueryEngine.Num} {y : ℝ} {I : Inst σ} {Θ bad : I.M.U → Prop}
    (o : I.Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) (h : RestL (fun _ : Unit => 1) ν y (fun _ => I) (fun _ => Θ) fun _ => bad)
    (a : Function.Injective I.M.h) (b : Function.Injective I.M.hw) (c : 0 ≤ ν.Cf) (x : 0 ≤ ν.Xc) :
    RestCen (fun _ : Unit => 1) ν y (fun _ => I) (fun _ => Θ) fun _ => bad :=
  ⟨⟨h.W, h.hb, h.n0, h.r0, h.par, h.δ1, h.hν, h.c0, h.hC, h.hy, h.a1, by
    rw [Fintype.sum_unique, one_mul]
    exact ((o.afterC fun c => (o.starts h.n0 h.r0 h.par h.hν c).1).1.adv_inj a _).trans_le c, by
    rw [Fintype.sum_unique, one_mul]
    exact (sum_eq_zero fun _ _ => if_neg fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 (a c.2)) fun c => c.1 (b c.2)).trans_le
      x⟩, h.he, h.entry⟩
end EngineResults
