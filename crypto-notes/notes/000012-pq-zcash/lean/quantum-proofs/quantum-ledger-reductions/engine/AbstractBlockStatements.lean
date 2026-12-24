import QuantumEngine.ReadAsTest
import QuantumEngine.SelectionBound
/-! The read with an offset, Cut, Amp and main_bound for abstract blocks. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding QueryEngine
noncomputable section
namespace EngineResults

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section read
variable {A Pt Rs K T : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Rs] [DecidableEq Rs]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Fintype T] {k : ℕ} {f : Frames T (Sp A Pt (Vl K k Rs))}
  (hf : f.Diag) {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) (hK : 3 ≤ Fintype.card K) (y : Bas A Pt (Vl K k Rs) → K)
  {p q : Bas A Pt (Vl K k Rs) → Prop} (hpq : ∀ b, p b → q b) (z : Pt) {S : Finset (Vl K k Rs)} (hS : S.Nonempty)
  (hSa : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S) (valid : Finset (Fin k → K)) {τ : ℝ} (hτ : 0 < τ)
include hf hψ hK hpq hS hSa hτ
/-- The search read with an offset y₀, a function of the cells that does not read a. -/
theorem read_offset_search {n C : ℕ} (hn : 2 ≤ (n : ℝ) ^ 2 * C * τ) (y0 : (Pt → Vl K k Rs) → K)
    (h0 : ∀ c a, y0 (Function.update c z (a, (c z).2)) = y0 c) : ∀ Ω ∈ valid,
    pj (fun b => y b = (b.2 z).1 ⬝ᵥ Ω + y0 b.2) * pj p ≼ (readP f ψ y p z valid n C).pull (∑ Ω ∈ valid, Qop f ψ z Ω)
      + pj p * f.filt (pj q) (cell z (avg S)) τ * pj p + (((3 / 4) ^ C + 2 / (Fintype.card K - 2) : ℝ) : ℂ) • pj p :=
  fun _ hΩ => read_off hf hψ hK y hpq z y0 h0 hS hSa hΩ hτ hn
/-- The read with an offset.  [p] = Π_u, [q] = Π_β; E = [p] − Test is an effect under [p], diagonal in the other
cells, zero if no word is valid, and M Π_u ≼ E + Π_u F_β Π_u + η Π_u. -/
theorem offset_read_effect {μ : ℝ} {n : ℕ} (t : TestPar τ μ n) :
    Pos (Erd f ψ y p z valid μ n) ∧ (∀ x, ev (Erd f ψ y p z valid μ n) x ≤ ‖pj p x‖ ^ 2) ∧
    (∀ z' ≠ z, ∀ v, Commute (cv z' v) (Erd f ψ y p z valid μ n)) ∧ Erd f ψ y p z ∅ μ n = 0 ∧
    ∀ y0 : (Pt → Vl K k Rs) → K, (∀ c a, y0 (Function.update c z (a, (c z).2)) = y0 c) → ∀ Ω ∈ valid,
      pj (fun b => y b = (b.2 z).1 ⬝ᵥ Ω + y0 b.2) * pj p ≼ Erd f ψ y p z valid μ n
        + pj p * f.filt (pj q) (cell z (avg S)) τ * pj p + ((0.03 + 2 / (Fintype.card K - 2) : ℝ) : ℂ) • pj p :=
  ⟨Erd_pos hf hψ y p z valid t.pos.le, Erd_le y p z valid, fun _ ne v => Erd_cv hf hψ y p z valid ne v,
    Erd_empty hf hψ y p z hτ t, fun y0 h0 _ hΩ => read_test hf hψ y z hK hpq y0 h0 hS hSa hΩ hτ t⟩
end read

/-- Cut, for any N and any register of n > N values.  The window uses the powers 0..N of Rot, the estimation
is an isometry, and the accepted branch is a function f of the effect ι†Yι. -/
theorem estimation_cut {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) {θ1 θ2 : ℝ} (h0 : 0 ≤ θ1)
    (h12 : θ1 ≤ θ2) (h2 : θ2 ≤ Real.pi / 2) {N n : ℕ} (hN : N < n) (hn : 2 ≤ n) :
    (∀ j, N < j → chW ((θ2 - θ1) / 2) N j = 0) ∧
    (pe ι Y (chW ((θ2 - θ1) / 2) N) n)† ∘ₗ pe ι Y (chW ((θ2 - θ1) / 2) N) n = 1 ∧
    ∃ f : ℝ → ℝ, IsFn (ι† ∘ₗ Y ∘ₗ ι) (fun σ => (f σ : ℂ)) (cut ι Y θ1 θ2 N n) ∧ ∀ σ, 0 ≤ σ → σ ≤ 1 →
      0 ≤ f σ ∧ f σ ≤ 1 ∧ (σ ≤ Real.sin θ1 ^ 2 → 1 - 4 * (N + 1) * Real.exp (-(N * (θ2 - θ1))) ≤ f σ) ∧
      (Real.sin θ2 ^ 2 ≤ σ → f σ ≤ 4 * (N + 1) * Real.exp (-(N * (θ2 - θ1)))) :=
  ⟨fun _ => chW_top _, pe_iso hι hY hn (chW_sq (by linarith) (by linarith [Real.pi_pos]) hN),
    cut_spec hι hY h0 h12 h2 hN hn⟩
/-- Amp with C tries; s = Uφ₀, Y' = κκ†, σ = ‖κ†s‖². -/
theorem amp_tries_bound {s : F} {κ : E →ₗ[ℂ] F} (hs : ‖s‖ = 1) (hκ : PIso κ) {m : ℕ} (hm : 0 < m) (C : ℕ) :
    (∀ h, ∃ a : ℂ, (ampP s κ m C).K h 1 = a • κ† s) ∧ (ampP s κ m C).wt 1 ≤ 1 ∧
    (ampP s κ m C).wt 1 ≤ 4 * C * m ^ 2 * ‖κ† s‖ ^ 2 ∧
    (1 ≤ 2 * ‖κ† s‖ ^ 2 * m ^ 2 → 1 - (3 / 4) ^ C ≤ (ampP s κ m C).wt 1) := by
  have e := ampP_ex hs hκ hm (fun x => ‖x‖ ^ 2) (fun a x => by rw [norm_smul, mul_pow]) C 1
  have l := good_le hs hκ
  rw [norm_one, one_pow, one_mul] at e
  rw [Prog.wt, e]
  refine ⟨fun h => ampP_out hs hκ m C h 1, gain_one hm (sq_nonneg _) l C, ?_, fun h => gain_low (sq_nonneg _) l h C⟩
  rcases (sq_nonneg ‖κ† s‖).eq_or_lt with z | z
  · rw [← z]; simp
  · exact mul_le_mul_of_nonneg_right (gain_le hm z l C) z.le
/-- Entry (prepare, Cut, Amp) for H = ν ι†Yι, a prepared part ψ and any rest: weight, invariance, energy, and success
when Θ is heavy. -/
theorem engine_entry {P : EP} (h : P.Hyp) {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) {ψ : E} {rest : G}
    (u : ‖ψ‖ ^ 2 + ‖rest‖ ^ 2 = 1) :
    (∀ c, (P.entry ι Y ψ rest).wt c ≤ ‖c‖ ^ 2) ∧
    (∀ 𝒦 : Submodule ℂ E, (∀ v ∈ 𝒦, (ι† ∘ₗ Y ∘ₗ ι) v ∈ 𝒦) → ψ ∈ 𝒦 → ∀ k c, (P.entry ι Y ψ rest).K k c ∈ 𝒦) ∧
    (P.entry ι Y ψ rest).ex (fun _ x => ev ((P.ν : ℂ) • (ι† ∘ₗ Y ∘ₗ ι)) x) 1
      ≤ P.e2 * (P.entry ι Y ψ rest).wt 1 + 4 * P.C * P.m ^ 2 * P.ν * P.δ ^ 2 ∧
    ∀ (Θ : E →ₗ[ℂ] E) (σ0 : ℝ), Proj Θ → Commute Θ (ι† ∘ₗ Y ∘ₗ ι) → 1 ≤ 2 * ((1 - P.δ) ^ 2 * σ0) * P.m ^ 2 →
      ev ((P.ν : ℂ) • (ι† ∘ₗ Y ∘ₗ ι)) (Θ ψ) / P.e1 + σ0 ≤ ‖Θ ψ‖ ^ 2 → 1 - (3 / 4) ^ P.C ≤ (P.entry ι Y ψ rest).wt 1 :=
  ⟨EP.entry_wt h hι hY u, EP.entry_inv h hι hY u, EP.entry_energy h hι hY u,
    fun _ _ a b => EP.entry_heavy h hι hY u a b⟩
/-- The parameters of main_bound exist, with m = ⌈(3/4)√(n/ω₀)⌉, δ² = c₀W₀ω₀/4Cνm² and the bound on N. -/
theorem engine_parameters {ν e1 e2 c0 n ω0 : ℝ} (hν : 1 ≤ ν) (e0 : 0 < e1) (e12 : e1 < e2) (eν : e2 ≤ ν) (c00 : 0 < c0)
    (c1 : c0 ≤ 1) (hn : 1 ≤ n) (ω : 0 < ω0) (ω1 : ω0 ≤ 1 / 8) {C : ℕ} (hC : 1 ≤ C) :
    ∃ P : EP, P.Hyp ∧ P.ν = ν ∧ P.e1 = e1 ∧ P.e2 = e2 ∧ P.C = C ∧ P.m = ⌈3 / 4 * √(n / ω0)⌉₊ ∧ P.n = P.N + 1 ∧
      1 ≤ 2 * ((1 - P.δ) ^ 2 * (ω0 / n)) * P.m ^ 2 ∧ 4 * P.C * P.m ^ 2 * P.ν * P.δ ^ 2 = c0 * (1 - (3 / 4) ^ P.C) * ω0 ∧
      P.N ≤ 1 + √ν * Real.log (4 * P.N / P.δ) / (√e2 - √e1) := ep_ex hν e0 e12 eν c00 c1 hn ω ω1 hC

section blocks
variable {U Ω Pl Vv Str Dg O Key : Type} [Fintype U] [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv]
  [Fintype Str] [Fintype O] [Fintype Key] {lb J : ℕ} {ζ η n ω0 : ℝ} {P : EP}
/-- The programs: Find has weight at most 1 and the games are collapsing games, for both priors. -/
theorem blocks_programs {M : Eng E F U Ω Pl Vv Str Dg O} {h : ℕ → Str → Dg} (hP : P.Hyp) (hν : 0 < P.ν)
    (o : M.Ok h lb J P.ν ζ) (hn : 0 < n) (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n) :
    (∀ j l, (M.game (M.prior P n) j l).Valid (h l) ∧ (M.game (M.prior1 P n) j l).Valid (h l)) ∧
    ∀ c, (M.find (M.prior P n)).wt c ≤ ‖c‖ ^ 2 ∧ (M.find (M.prior1 P n)).wt c ≤ ‖c‖ ^ 2 :=
  ⟨fun j l => ⟨Eng.game_valid o (Eng.prior_wt hP hν o hn w) j l, Eng.game_valid o (Eng.prior1_wt hP hν o hn w) j l⟩,
    fun c => ⟨(Eng.find_wt o c).trans (Eng.prior_wt hP hν o hn w c), (Eng.find_wt o c).trans (Eng.prior1_wt hP hν o hn w c)⟩⟩
/-- main_bound from the cover inequality, mean over keys: p ≤ E(energy on Θ)/e₁ + ω₀ + ω₀ + Hash/(c₀W₀). -/
theorem blocks_main_bound (π : Key → ℝ) (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) (M : Key → Eng E F U Ω Pl Vv Str Dg O)
    {h : Key → ℕ → Str → Dg} (hP : P.Hyp) (hν : 0 < P.ν) (hC : 1 ≤ P.C) (o : ∀ k, (M k).Ok (h k) lb J P.ν ζ) (hn : 0 < n)
    (w : ∀ k, ∑ u, ‖(M k).ψ u‖ ^ 2 ≤ n) (η0 : 0 ≤ η) (hc : ∀ k u, (M k).ψ u ≠ 0 → (M k).Cover η u)
    (c0 : 0 < 1 - P.e2 - (η + ζ)) (ω : 0 ≤ ω0) (hm : 1 ≤ 2 * ((1 - P.δ) ^ 2 * (ω0 / n)) * P.m ^ 2)
    (hδ : 4 * P.C * P.m ^ 2 * P.ν * P.δ ^ 2 ≤ (1 - P.e2 - (η + ζ)) * (1 - (3 / 4) ^ P.C) * ω0)
    (Θ : Key → U → Prop) (p : Key → ℝ) (p1 : ∀ k, p k ≤ 1) (pb : ∀ k, p k ≤ (M k).b (Θ k)) {Clp : ℕ → ℝ} {Col : ℝ}
    (a : ∀ j < J, ∀ l < lb, |∑ k, π k * ((M k).game ((M k).prior P n) j l).diff 1| ≤ Clp l)
    (c : ∑ k, π k * ((M k).find ((M k).prior P n)).pr (fun o => (M k).Co o.1 o.2.1 o.2.2) 1 ≤ Col) :
    ∑ k, π k * p k ≤ (∑ k, π k * (M k).en (Θ k)) / P.e1 + ω0
      + (ω0 + (J / 2 * ∑ l ∈ range lb, Clp l + Col) / ((1 - P.e2 - (η + ζ)) * (1 - (3 / 4) ^ P.C))) :=
  key_mean_bound π M π0 π1 hP hν hC o hn w η0 hc c0 ω hm hδ Θ p p1 pb (hash_mean π M _ 1 a c)
variable {M : Eng E F U Ω Pl Vv Str Dg O} {h : ℕ → Str → Dg}
/-- The hash terms of one key. -/
theorem blocks_hash (p₀ : Prog G E U) (φ : G) {Clp : ℕ → ℝ} {Col : ℝ} (a : ∀ j < J, ∀ l < lb, (M.game p₀ j l).adv φ ≤ Clp l)
    (c : (M.find p₀).pr (fun o => M.Co o.1 o.2.1 o.2.2) φ ≤ Col) :
    M.hash p₀ lb J φ ≤ J / 2 * ∑ l ∈ range lb, Clp l + Col := by
  simpa using hash_mean (fun _ : Unit => 1) (fun _ => M) (fun _ => p₀) φ (by simpa [Game.adv] using a) (by simpa using c)
/-- No key: if the hash terms stay under c₀W₀ − 4Cm²νδ², then b itself is below energy/e₁ + ω₀. -/
theorem blocks_fixed (hP : P.Hyp) (hν : 0 < P.ν) (o : M.Ok h lb J P.ν ζ) (hn : 0 < n) (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n)
    (η0 : 0 ≤ η) (hc : ∀ u, M.ψ u ≠ 0 → M.Cover η u) (c0 : 0 ≤ 1 - P.e2 - (η + ζ)) (Θ : U → Prop)
    (hm : 1 ≤ 2 * ((1 - P.δ) ^ 2 * (ω0 / n)) * P.m ^ 2)
    (small : M.hash (M.prior P n) lb J 1 + 4 * P.C * P.m ^ 2 * P.ν * P.δ ^ 2
      < (1 - P.e2 - (η + ζ)) * (1 - (3 / 4) ^ P.C)) : M.b Θ < M.en Θ / P.e1 + ω0 :=
  Eng.fixed hP hν o hn w η0 hc c0 Θ hm small
/-- One copy of the state (quantum advice): Cut once, no Amp. -/
theorem blocks_advice (hP : P.Hyp) (hν : 0 < P.ν) (o : M.Ok h lb J P.ν ζ) (hn : 0 < n) (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n)
    (η0 : 0 ≤ η) (hc : ∀ u, M.ψ u ≠ 0 → M.Cover η u) (c0 : 0 ≤ 1 - P.e2 - (η + ζ)) (Θ : U → Prop) :
    (1 - P.e2 - (η + ζ)) * (1 - P.δ) ^ 2 * (M.b Θ - M.en Θ / P.e1)
      ≤ n * (M.hash (M.prior1 P n) lb J 1 + P.ν * P.δ ^ 2) := Eng.advice hP hν o hn w η0 hc c0 Θ
/-- No Cut, no Amp: the cover is needed on Θ only. -/
theorem blocks_plain {ν : ℝ} (o : M.Ok h lb J ν ζ) (η0 : 0 ≤ η) (ζ0 : 0 ≤ ζ) {Θ : U → Prop} (hc : ∀ u, Θ u → M.Cover η u)
    (hn : 0 < n) (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n) :
    (1 - η) * M.b Θ ≤ M.en (fun _ => True) + n * (ζ + M.hash (Eng.lab (Prog.one () (ket (M.Ψ n)))) lb J 1) :=
  Eng.plain o η0 ζ0 hc hn w
end blocks

end EngineResults
