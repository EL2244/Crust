import QuantumRewinding.MainBound
import QuantumRewinding.RunBounds
import QuantumRewinding.TestCalls
/-! The statements of the lemmas and the main theorem on the compiled argument. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace KilianRewinding
open Classical

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem ridgeIdentity (B : E →ₗ[ℂ] F) {τ : ℝ} (hτ : 0 < τ) (χ χ' : E) (ξ : F) :
    2 * (⟪χ', χ⟫_ℂ).re - ‖χ'‖ ^ 2 - ‖B χ'‖ ^ 2 / τ ≤ ev (ridge τ (B† ∘ₗ B)) χ ∧
      ev (ridge τ (B† ∘ₗ B)) χ ≤ ‖χ - B† ξ‖ ^ 2 + τ * ‖ξ‖ ^ 2 := by
  refine ⟨by simpa only [ev_gram'] using ridge_dual (pos_gram' B) hτ χ χ', ridge_le (pos_gram' B) hτ B† ?_ χ ξ⟩
  rw [adjoint_adjoint]; exact fun _ => le_rfl

/-- Test.  Test applies Rot^j for j < n, so it makes n − 1 calls. -/
theorem test_bounds_form {τ : ℝ} (hτ : 0 < τ) : (∃ μ n, TestPar τ μ n ∧ (n : ℝ) - 1 ≤ 1 + 3 / √τ) ∧
    ∀ μ n, TestPar τ μ n → ∀ (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F), PIso ι → Proj Y →
      Pos (test ι Y μ n) ∧ test ι Y μ n ≼ 1 ∧ ∀ χ, ι† (ι χ) = χ →
        ev (ridge τ (ι† ∘ₗ Y ∘ₗ ι)) χ ≤ ev (test ι Y μ n) χ ∧
        ev (test ι Y μ n) χ ≤ 1.03 * ev (ridge τ (ι† ∘ₗ Y ∘ₗ ι)) χ :=
  ⟨test_calls hτ, fun _ n p _ _ hι hY => ⟨test_pos, fun χ => (test_le_one hι hY p.pos.le n χ).trans_eq (ev_one χ).symm,
    test_bounds hι hY hτ p⟩⟩

theorem dephase_bounds_form {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) {n : ℕ} (hn : 2 ≤ n) (C : ℕ) :
    ∃ g : (dephase ι Y n C).H → ℝ → ℂ, (∀ h, IsFn (ι† ∘ₗ Y ∘ₗ ι) (g h) ((dephase ι Y n C).K h)) ∧
      ∀ σ, 1 / 4 ≤ σ → σ ≤ 3 / 4 → 1 - (3 / 4) ^ C ≤ ∑ h, ‖g h σ‖ ^ 2 ∧ ∑ h, ‖g h σ‖ ^ 2 ≤ 1 ∧
        ∑ h, ‖g h σ‖ ^ 2 * ((dephase ι Y n C).out h - σ) ^ 2 ≤ (Real.pi / (2 * n)) ^ 2 :=
  (dephase_spec hι hY hn C).ex

/-- The fill lemma, the parameters: J epochs of n + 2C calls each, n a power of two. -/
theorem fill_call_count {ν ζ t : ℝ} (hν : 0 ≤ ν) (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) (t1 : 1 ≤ t) {J : ℕ}
    (hJ : J = ⌈Real.logb (5 / 4) (2 * t / ζ)⌉₊) : ∃ C, ∀ N, t ≤ N → ∃ e, GPar ν ζ N t J (2 ^ e) C ∧
      (J * (2 ^ e + 2 * C) : ℝ) ≤ (160 + 132 * ν) * J ^ 2 * N / ζ :=
  (gPar_calls hν ζ0 ζ1 t1 hJ).imp fun _ h N => h N t t1 le_rfl

/-- The fill lemma: valid games, the bound for every set 𝒢 of outcomes, weight, invariance, entries. -/
theorem fill_games_bound {Ω Pl Vv Str Dg α : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
    {h : Str → Dg} {k : ℕ} (p₀ : Prog G E α) (hp : ∀ ψ, p₀.wt ψ ≤ ‖ψ‖ ^ 2) (s : α → FillIn E F Ω Pl Vv Str Dg)
    (o : ∀ a, (s a).GOk (fun _ => h) k) {ζ : ℝ} {J : ℕ} (hζ : 0 ≤ ζ) (e : ∀ a, (s a).ζ = ζ ∧ (s a).J = J) :
    (∀ j l, Game.Valid h (p₀.bind fun a => (s a).ggame j l)) ∧
    (∀ ψ, ‖ψ‖ = 1 → ∀ Clp : ℝ, (∀ j < J, ∀ l < k, Game.adv (p₀.bind fun a => (s a).ggame j l) ψ ≤ Clp) →
      ∀ 𝒢 : α → Prop,
      p₀.ex (fun a x => if 𝒢 a then (‖x‖ ^ 2 - (s a).gfill.wt x) + (s a).gfill.ex
          (fun tb y => ev ((s a).H + (1 - ∑ ω ∈ (s a).S.s.filter ((s a).S.full tb), (s a).S.Vc ω)) y) x else 0) ψ
        ≤ p₀.ex (fun a x => if 𝒢 a then ev ((s a).H + (1 - ∑ ω ∈ (s a).S.s, (s a).S.Vc ω)) x else 0) ψ
          + (ζ + 1 / 2 * J * k * Clp)) ∧
    ∀ a, (∀ x, (s a).gfill.wt x ≤ ‖x‖ ^ 2) ∧
      (∀ 𝒦 : Submodule ℂ E, (∀ v ∈ 𝒦, (s a).H v ∈ 𝒦) → (∀ ω ∈ (s a).S.s, ∀ v ∈ 𝒦, (s a).S.Vc ω v ∈ 𝒦) →
        ∀ i, ∀ v ∈ 𝒦, (s a).gfill.K i v ∈ 𝒦) ∧
      ∀ i x, (s a).gfill.K i x ≠ 0 → ∀ p m, (s a).gfill.out i p = some m →
        ∃ ω ∈ (s a).S.s, p ∈ (s a).S.opens ω ∧ (s a).S.val ω p = m :=
  ⟨fun j l => Game.Valid.after p₀ hp fun a => (o a).valid j l,
    fun ψ n _ hC => FillIn.fill_lemma p₀ ψ (by simpa [n] using hp ψ) s o hζ e hC,
    fun a => ⟨(o a).wt, fun _ => (o a).inv, (o a).ent⟩⟩

/-- The fill lemma: the Test of the games makes at most 1 + 63(ν + 3/2)JN/ζ calls. -/
theorem game_test_calls {ν ζ N J : ℝ} (hν : 0 ≤ ν) (ζ0 : 0 < ζ) (N0 : 0 < N) (J0 : 0 < J) :
    ((tpar ((ζ / (3 * J * N) / 7 / (ν + 3 / 2)) ^ 2)).2 : ℝ) - 1 ≤ 1 + 63 * (ν + 3 / 2) * J * N / ζ :=
  (tpar_calls (by positivity)).trans_eq (by rw [Real.sqrt_sq (by positivity)]; field_simp; ring)

/-- The main theorem.  The key κ has the law w; A κ is the argument and the prover under κ; the state ψ does not depend
on κ.  P' = Arg.pre.  As functions of the hash and the prover, P' and the games are circuits with the stated numbers of
runs.  Every game is a collapsing game for h_κ; Clp bounds the signed advantages averaged over the key. -/
theorem main_form {Key : Type} [Fintype Key] (w : Key → ℝ) (w0 : ∀ κ, 0 ≤ w κ) (w1 : ∑ κ, w κ = 1)
    (A : Key → Arg E) (h : ∀ κ, (A κ).Hyp) {r t k : ℕ} {ℓ : ℕ → ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hl : ∀ i < r, 1 ≤ ℓ i)
    (same : ∀ κ, (A κ).r = r ∧ (A κ).t = t ∧ (A κ).k = k ∧ ∀ i, ((A κ).pl i).card = ℓ i)
    {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) {J : ℕ} (hJ : J = ⌈Real.logb (5 / 4) (2 * r * t / ζ)⌉₊) :
    ∃ (C : ℕ) (n : ℕ → ℕ),
      (∀ κ (U : (A κ).Unitaries),
        PRuns U.gates ⌊1 + 320 * J ^ 2 * r * (∑ i ∈ range r, (ℓ i : ℝ)) / ζ⌋₊ (fun u => u.pre ζ J C n r) ∧
        ∀ i < r, ∀ j < J, ∀ l, GRuns U.gates ⌊420 * J ^ 2 * r * (∑ i ∈ range r, (ℓ i : ℝ)) / ζ⌋₊
          fun u => u.game ζ J C n i j l) ∧
      (∀ κ ψ, (Arg.pre (h κ) ζ J C n r).wt ψ ≤ ‖ψ‖ ^ 2) ∧
      (∀ κ, ∀ i < r, ∀ j l, Game.Valid (A κ).h (Arg.cgame (h κ) ζ J C n i j l)) ∧
      ∀ ψ, ‖ψ‖ = 1 → ∀ Clp : ℝ, 0 ≤ Clp →
        (∀ i < r, ∀ j < J, ∀ l < k, ∑ κ, w κ * Game.diff (Arg.cgame (h κ) ζ J C n i j l) ψ ≤ Clp) →
        ∀ 𝒢 : ∀ κ, (A κ).Ms → Prop,
          ∑ κ, w κ * (A κ).real (𝒢 κ) ψ - ζ - 1 / 2 * J * r * k * Clp
              - ∑ κ, w κ * (Arg.pre (h κ) ζ J C n r).pr Arg.coll ψ
            ≤ ∑ κ, w κ * (Arg.pre (h κ) ζ J C n r).pr (fun s => Arg.iop s ∧ 𝒢 κ s.1) ψ :=
  (main_core w w0 w1 A h hr ht hl same ζ0 ζ1 hJ).imp fun _ x => x.imp fun _ ⟨_, a, b, c, d⟩ =>
    ⟨a, b, c, fun ψ n Clp c0 k 𝒢 => (d ψ n Clp c0 k 𝒢).trans (sum_le_sum fun κ _ =>
      mul_le_mul_of_nonneg_left (Prog.pr_mono _ (fun _ e => ⟨e.1.1, e.2⟩) ψ) (w0 κ))⟩
/-- The programs that are counted are those of the bound, unitaries for the prover exist, and a program with no use of
them depends neither on the prover nor on the hash. -/
theorem counted_programs (A : Arg E) (h : A.Hyp) (m : A.Ms) (ζ : ℝ) (J C : ℕ) (n : ℕ → ℕ) :
    (∀ i, Arg.Provers.pre ⟨(A.h, A.K0, A.K), h⟩ ζ J C n i = Arg.pre h ζ J C n i) ∧
    (∀ i j l, Arg.Provers.game ⟨(A.h, A.K0, A.K), h⟩ ζ J C n i j l = Arg.cgame h ζ J C n i j l) ∧ Nonempty A.Unitaries ∧
    ∀ (U : A.Unitaries) (p : A.Provers → Prog E E A.St), PRuns U.gates 0 p → ∀ u v, (p u).Same (p v) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, Arg.unitaries_ex m, fun _ _ k => k.zero rfl⟩
/-- The counts bind.  If the unitaries for two pairs of a hash and a prover differ by at most ε, then n runs tell them
apart by at most 2nε: in any event for a program, and in the chance of the output 1 for a game, whatever step M the
challenger takes on the digest and the register. -/
theorem runs_bind (A : Arg E) (U : A.Unitaries) (u v : A.Provers) {ε : ℝ} (ε0 : 0 ≤ ε)
    (hε : ∀ o x, ‖U.W o u x - U.W o v x‖ ≤ ε * ‖x‖) (n : ℕ) (ψ : E) (hψ : ‖ψ‖ = 1) :
    (∀ (p : A.Provers → Prog E E A.St), PRuns U.gates n p → ∀ Q, |(p u).pr Q ψ - (p v).pr Q ψ| ≤ 2 * n * ε) ∧
    ∀ (g : A.Provers → Game E F A.Str A.Dg), GRuns U.gates n g →
      ∀ M : A.Dg → (A.Str → F →ₗ[ℂ] F) → A.Str → F →ₗ[ℂ] F, (∀ d B x, ∑ m, ‖M d B m x‖ ^ 2 ≤ ‖x‖ ^ 2) →
        |(g u).ex (fun o x => ∑ m, ev o.T (M o.dig o.B m x)) ψ - (g v).ex (fun o x => ∑ m, ev o.T (M o.dig o.B m x)) ψ|
          ≤ 2 * n * ε := by
  refine ⟨fun p k Q => ?_, fun g k M hM => by simpa [hψ] using k.near U.uni ε0 hε M hM ψ⟩
  have := k.near U.uni ε0 hε (fun a => if Q a then 1 else 0) (fun a => ⟨(Proj.one.ite _).pos, fun x => by
    split_ifs <;> simp⟩) ψ
  rw [show (fun a => ev (if Q a then (1 : E →ₗ[ℂ] E) else 0)) = fun a x => if Q a then ‖x‖ ^ 2 else 0 from
    funext₂ fun a x => by split_ifs <;> simp, hψ, one_pow, mul_one] at this
  exact this
/-- P' is an IOP prover: the challenge of round i is uniform given all earlier outcomes s and the table tb of round i. -/
theorem prover_challenge_legal (A : Arg E) (h : A.Hyp) {ζ : ℝ} {J C : ℕ} {n : ℕ → ℕ} {i : ℕ} (hi : i < A.r)
    (Q : A.St → A.Tb → A.Ch → Prop) (R : A.St → Prop)
    (hR : ∀ s tb ρ m', R (s.1, Function.update s.2.1 i tb, Arg.upd s.2.2 i (ρ, m')) ↔ Q s tb ρ) (ψ : E) :
    (Arg.pre h ζ J C n (i + 1)).pr R ψ = (Arg.pre h ζ J C n i).ex (fun s x => (Arg.fin h ζ J C n i s).gfill.ex
      (fun tb y => ((univ.filter (Q s tb)).card / Fintype.card A.Ch) * ‖y‖ ^ 2) x) ψ := legal A h hi Q R hR ψ

/-- A known collision wins a valid game with advantage 1/2, and an injective hash gives every valid game advantage 0. -/
theorem collapsing_pinned {Str Dg : Type} [Fintype Str] (h : Str → Dg) :
    (∀ a b, a ≠ b → h a = h b → Game.Valid h (pairGame (h a) a b) ∧ Game.diff (pairGame (h a) a b) 1 = 1 / 2) ∧
    (Function.Injective h → ∀ g : Game E F Str Dg, g.Valid h → ∀ ψ, g.adv ψ = 0) :=
  ⟨fun _ _ => pairGame_wins, fun i _ v => v.adv_inj i⟩

end KilianRewinding
