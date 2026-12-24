import LatticeFold.LatticeInstance
import LatticeFold.Extraction
import ChainStatements
import StepStatements
import ShortStatements
import ViewStatements
/-! The lattice instance: the hypotheses of the extraction theorem on views and responses, from Module-LWE. -/
open scoped Real
open Finset Matrix QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets

section views
variable {𝕊 : Sets} {R : Type} [CommRing R] {p h f Q m n t : ℕ} {c : Cyc R 𝕊.Rg p h f Q} {μ0 γ : ℝ} {ε : Fin 𝕊.r → ℝ}
  {A K : Type} [Fintype A] [Fintype K] {w : K → ℝ} {𝔯 : Keys 𝕊 K m n t → Run (𝕊.lattice m n t) μ0 ε A} {q : ℕ}
  {μ2 : Idx m n t → R} {op : (Idx m n t → 𝕊.Rg) × 𝕊.Rg → (Idx m n t → R) × R} {ψ : Big (𝕊.lattice m n t) A q}

/-- The two adversaries of step (v) are attacks in the game of the theorem on views, with k moments. -/
theorem step_is_attack {τ β : ℝ} (H : Lattice c 𝔯 μ2 τ β op) (l : Law w) (hq : ∀ κ, (𝔯 κ).𝒜.q = q) (s : ∀ κ, (𝔯 κ).Sane)
    (u : ‖ψ‖ = 1) : (∀ i, (attack w 𝔯 q μ2 τ β op ψ i).Ok) ∧
    (c.world0 (attack w 𝔯 q μ2 τ β op ψ true) = mean (keyw w) (fun κ => (𝔯 κ).viewStop fun _ => ()) ∧
      c.world1 (attack w 𝔯 q μ2 τ β op ψ true) = mean (keyw w) fun κ => (𝔯 κ).viewStop viewOf) ∧
    c.world0 (attack w 𝔯 q μ2 τ β op ψ false) = mean (keyw w) (fun κ => (𝔯 κ).viewStale fun _ => ()) ∧
      c.world1 (attack w 𝔯 q μ2 τ β op ψ false) = mean (keyw w) fun κ => (𝔯 κ).viewStale viewOf :=
  ⟨attack_ok l s u, attack_worlds H l hq u true, attack_worlds H l hq u false⟩

/-- Views. A bound e on the Module-LWE advantage of each reduction gives both hypotheses on views, with the α and φ of
the theorem on views or any larger ones. -/
theorem views_from_mlwe (χ : Noise γ) (P : Par p h Q t γ) (H : Lattice c 𝔯 μ2 P.τ P.β op) (hl : c.Short P.lam) (l : Law w)
    (hq : ∀ κ, (𝔯 κ).𝒜.q = q) (s : ∀ κ, (𝔯 κ).Sane) (u : ‖ψ‖ = 1) {e α φ : ℝ} (e0 : 0 ≤ e)
    (hA : ∀ i, ∀ j < 𝕊.k, ∀ s x r, c.advM χ (c.reduction χ (attack w 𝔯 q μ2 P.τ P.β op ψ i) P.ϱ1 j s x r) ≤ e)
    (hα : 𝕊.k * f * (2 * t * e + 1 / Q) ≤ α) (hφ : 𝕊.k * f * √(2 * (2 * (t * e + Real.exp (-P.u)) + P.δ)) ≤ φ) :
    √(mean (keyw w) fun κ => (𝔯 κ).viewStop viewOf) ≤ √(mean (keyw w) (fun κ => (𝔯 κ).viewStop fun _ => ()) + α) + φ ∧
    √(mean (keyw w) fun κ => (𝔯 κ).viewStale viewOf) ≤ √(mean (keyw w) (fun κ => (𝔯 κ).viewStale fun _ => ()) + α) + φ := by
  obtain ⟨ok, ⟨a, b⟩, a', b'⟩ := step_is_attack H l hq s u
  rw [← a, ← b, ← a', ← b']
  exact ⟨(views_collapse c χ P _ (ok true) rfl rfl hl e0 (hA true)).trans
      (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl hα)) hφ),
    (views_collapse c χ P _ (ok false) rfl rfl hl e0 (hA false)).trans
      (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl hα)) hφ)⟩

/-- The extractor's registers have a state of weight 1 to start from. -/
theorem start_exists {𝕊 : Sets} {ε : Fin 𝕊.r → ℝ} (𝔯 : Run 𝕊 μ0 ε A) (q : ℕ) : ∃ ψ : Big 𝕊 A q, ‖ψ‖ = 1 := by
  obtain ⟨b⟩ : Nonempty (Bas A 𝕊.Pt 𝕊.Val) := by
    by_contra k
    have := 𝔯.𝒜.unit
    rw [show 𝔯.𝒜.init = 0 from PiLp.ext fun b => (k ⟨b⟩).elim, norm_zero] at this
    exact zero_ne_one this
  refine ⟨PiLp.single 2 (𝔯.out b.1) ((𝔯.setq q).start 1), (PiLp.norm_single _ _ _ _).trans ?_⟩
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (𝔯.setq q).start_norm₁
end views

/-- Responses. If the valid responses are short preimages under [M κ | I], then the gap of step (i) is bounded through
LWE for M κ in normal form. -/
theorem response_from_lwe {𝕊 : Sets} {μ0 σ β : ℝ} {ε : Fin 𝕊.r → ℝ} {A K ν μ : Type} [Fintype A] [Fintype K] [Fintype ν]
    [Fintype μ] {p : ℕ} [NeZero p] {wK : K → ℝ} (l : Law wK) {𝔯 : K → Run 𝕊 μ0 ε A} (s : ∀ κ, (𝔯 κ).Sane)
    (r : Reading 𝕊.Zm (𝕊.Cm × (Fin 𝕊.k → 𝕊.Rg)) ν (μ ⊕ ν) p) (M : K → Matrix ν μ (ZMod p)) (hσ : 1 ≤ σ) (hβ : β ≤ p / 8)
    (hV : ∀ κ x z, (𝔯 κ).P.validZ x z → r.Short (fromCols (M κ) 1) β x z) :
    gap wK (fun κ => (𝔯 κ).P.validZ) (fun κ => (𝔯 κ).gameResp) 1
      ≤ lweAdv wK M (prodw (chiMod σ)) σ (widen M (r.red σ β (fun κ => (𝔯 κ).P.validZ) (fun κ => (𝔯 κ).gameResp) 1))
        / xi p σ β ^ 2 + 4 * (Fintype.card μ + Fintype.card ν) * Real.exp (-(π ^ 2 * σ ^ 2)) := by
  have := short_collapse r l.w0 l.w1 (fun κ => fromCols (M κ) 1) flat_nn (flat_one _) hσ hβ hV
    (fun κ => (Run.early_fair (s κ)).1) (norm_one (α := ℂ))
  rwa [normal_form, Fintype.card_sum, Nat.cast_add] at this

/-- The arithmetic of the lattice instance. Here N = kf, x = t·Adv^M, y = e^(−u), g bounds the gap of each digest level,
and 2^(−17.6) < 1/198600. -/
theorem instance_arithmetic {N b x y δ Q g gh ch : ℝ} (b0 : 0 < b) (N5 : 5 ≤ N) (y0 : 0 ≤ y) (δ0 : 0 ≤ δ)
    (hQ : N * (1 / Q) ≤ b / 2 ^ 12) (hx : x + y + δ / 2 ≤ b / (256 * N ^ 2)) (hg : g ≤ b / 198600) (hh : gh ≤ b / 2 ^ 13)
    (hc : ch ≤ b / 2 ^ 22) : N * (2 * x + 1 / Q) ≤ b / 2 ^ 9 ∧ N * √(2 * (2 * (x + y) + δ)) ≤ √b / 8 ∧
      gh + g + g ≤ b / 2 ^ 12 ∧ ch + 2 * (g + g + g) ≤ b / 2 ^ 15 ∧ (2 : ℝ) ^ (-17.6 : ℝ) < 1 / 198600 := by
  have N0 : 0 < N := by linarith
  rw [le_div_iff₀ (by positivity)] at hx
  refine ⟨?_, ?_, by linarith, by linarith, ?_⟩
  · have : N * x * (256 * N) ≤ b := by nlinarith [mul_nonneg (add_nonneg y0 (div_nonneg δ0 zero_le_two)) (sq_nonneg N)]
    have : N * x ≤ b / 1280 := by
      by_contra k
      nlinarith [mul_le_mul (not_le.1 k).le N5 (by norm_num) ((by positivity : 0 ≤ b / 1280).trans (not_le.1 k).le)]
    linarith
  · rw [← Real.sqrt_sq N0.le, ← Real.sqrt_mul (sq_nonneg _), show √b / 8 = √(b / 64) by
      rw [Real.sqrt_div b0.le, show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  · refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, show (-17.6 : ℝ) * (5 : ℕ) = -(88 : ℕ) by norm_num,
      Real.rpow_neg two_pos.le, Real.rpow_natCast]
    norm_num

section four
variable {𝕊 : Sets} {R : Type} [CommRing R] {p h f Q m n t : ℕ} {c : Cyc R 𝕊.Rg p h f Q} {μ0 γ : ℝ} {ε : Fin 𝕊.r → ℝ}
  {A K : Type} [Fintype A] [Fintype K] {w : K → ℝ} {𝔯 : Keys 𝕊 K m n t → Run (𝕊.lattice m n t) μ0 ε A} {q : ℕ}
  {μ2 : Idx m n t → R} {op : (Idx m n t → 𝕊.Rg) × 𝕊.Rg → (Idx m n t → R) × R} {ψ : Big (𝕊.lattice m n t) A q}
/-- The first condition of the lattice instance gives the hypothesis on views of the four-round theorem. -/
theorem views_four (χ : Noise γ) (P : Par p h Q t γ) (H : Lattice c 𝔯 μ2 P.τ P.β op) (hl : c.Short P.lam) (l : Law w)
    (hq : ∀ κ, (𝔯 κ).𝒜.q = q) (s : ∀ κ, (𝔯 κ).Sane) (u : ‖ψ‖ = 1) {e b : ℝ} (e0 : 0 ≤ e) (b0 : 0 < b)
    (hA : ∀ i, ∀ j < 𝕊.k, ∀ s x r, c.advM χ (c.reduction χ (attack w 𝔯 q μ2 P.τ P.β op ψ i) P.ϱ1 j s x r) ≤ e)
    (N5 : 5 ≤ (𝕊.k : ℝ) * f) (hQ : (𝕊.k : ℝ) * f * (1 / Q) ≤ b / 2 ^ 12)
    (hx : t * e + Real.exp (-P.u) + P.δ / 2 ≤ b / (256 * ((𝕊.k : ℝ) * f) ^ 2)) :
    √(mean (keyw w) fun κ => (𝔯 κ).viewStop viewOf)
      ≤ √(mean (keyw w) (fun κ => (𝔯 κ).viewStop fun _ => ()) + b / 2 ^ 9) + √b / 8 ∧
    √(mean (keyw w) fun κ => (𝔯 κ).viewStale viewOf)
      ≤ √(mean (keyw w) (fun κ => (𝔯 κ).viewStale fun _ => ()) + b / 2 ^ 9) + √b / 8 := by
  have a := instance_arithmetic (g := 0) (gh := 0) (ch := 0) b0 N5 (Real.exp_pos _).le
    (show 0 ≤ P.δ by unfold Par.δ cnt; positivity) hQ hx (by positivity) (by positivity) (by positivity)
  exact views_from_mlwe χ P H hl l hq s u e0 hA (by simpa only [mul_assoc] using a.1) a.2.1

variable (c) in
/-- The set 𝒪. There is a choice of representatives that is short whenever any representative is, and the difference
of two short responses and of two short challenges is a short pair. -/
theorem openings_exist (μ2 : Idx m n t → R) (τ β : ℝ) :
    (∃ op : (Idx m n t → 𝕊.Rg) × 𝕊.Rg → (Idx m n t → R) × R, (∀ o, ((fun j => c.red ((op o).1 j)), c.red (op o).2) = o) ∧
      ∀ x : (Idx m n t → R) × R, c.sq x.2 ≤ 4 * τ ∧ ∑ j, c.sq (Cyc.cen μ2 x.1 x.2 j) ≤ 4 * (2 * β) ^ 2 →
        let y := op ((fun j => c.red (x.1 j)), c.red x.2)
        c.sq y.2 ≤ 4 * τ ∧ ∑ j, c.sq (Cyc.cen μ2 y.1 y.2 j) ≤ 4 * (2 * β) ^ 2) ∧
    ∀ (z z' : Idx m n t → R) (a a' s : R), c.sq a ≤ τ → c.sq a' ≤ τ → ∑ j, c.sq (Cyc.cen μ2 z (s + a) j) ≤ 4 * β ^ 2 →
      ∑ j, c.sq (Cyc.cen μ2 z' (s + a') j) ≤ 4 * β ^ 2 →
      c.sq (a - a') ≤ 4 * τ ∧ ∑ j, c.sq (Cyc.cen μ2 (z - z') (a - a') j) ≤ 4 * (2 * β) ^ 2 := by
  have sub : ∀ x y, c.sq (x - y) ≤ 2 * c.sq x + 2 * c.sq y := fun x y => by
    simp only [Cyc.sq, mul_sum, ← sum_add_distrib, map_sub, Finsupp.sub_apply, Int.cast_sub]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg ((c.b.repr x i : ℝ) + c.b.repr y i)]
  refine ⟨?_, fun z z' a a' s h1 h2 h3 h4 => ⟨by linarith [sub a a'], ?_⟩⟩
  · have : ∀ o : (Idx m n t → 𝕊.Rg) × 𝕊.Rg, ∃ y : (Idx m n t → R) × R, ((fun j => c.red (y.1 j)), c.red y.2) = o ∧
        ∀ x : (Idx m n t → R) × R, ((fun j => c.red (x.1 j)), c.red x.2) = o →
          c.sq x.2 ≤ 4 * τ ∧ ∑ j, c.sq (Cyc.cen μ2 x.1 x.2 j) ≤ 4 * (2 * β) ^ 2 →
          c.sq y.2 ≤ 4 * τ ∧ ∑ j, c.sq (Cyc.cen μ2 y.1 y.2 j) ≤ 4 * (2 * β) ^ 2 := fun o => by
      by_cases k : ∃ x : (Idx m n t → R) × R, ((fun j => c.red (x.1 j)), c.red x.2) = o ∧
          c.sq x.2 ≤ 4 * τ ∧ ∑ j, c.sq (Cyc.cen μ2 x.1 x.2 j) ≤ 4 * (2 * β) ^ 2
      · obtain ⟨x, e, k⟩ := k; exact ⟨x, e, fun _ _ _ => k⟩
      · choose g hg using c.surj
        exact ⟨(fun j => g (o.1 j), g o.2), by simp [hg], fun x e s => (k ⟨x, e, s⟩).elim⟩
    choose op h1 h2 using this
    exact ⟨op, h1, fun x k => h2 _ x rfl k⟩
  · refine (sum_le_sum fun j _ => (congrArg c.sq (show _ = Cyc.cen μ2 z (s + a) j - Cyc.cen μ2 z' (s + a') j by
      simp only [Cyc.cen, Pi.sub_apply]; ring)).trans_le (sub _ _)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith
end four

section digests
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ} {A K Mv Bt Pi Nu : Type} [Fintype A] [Fintype K] [Fintype Mv] [Fintype Bt]
  [Fintype Pi] [Fintype Nu] {wK : K → ℝ} {𝔯 : K → Run 𝕊 μ0 ε A} (e : 𝕊.Msg ≃ Mv × Bt × Nu)
  (c : K → Fin (𝕊.r + 1) → Chain Mv Bt Pi Nu 𝕊.Dg)
/-- The three adversaries made from the game g in round t have gaps at most gh, g₂ and g₁. -/
def Levels (wK : K → ℝ) (t : Fin (𝕊.r + 1)) (g : ∀ κ, Game ℂ (𝔯 κ).X 𝕊.Msg 𝕊.Dg) (gh g₂ g₁ : ℝ) : Prop :=
  gap wK (fun κ => (c κ t).hash) (fun κ => (c κ t).toHash (relabel e (g κ))) 1 ≤ gh ∧
    gap wK (fun κ => (c κ t).second) (fun κ => (c κ t).toSecond (relabel e (g κ))) 1 ≤ g₂ ∧
    gap wK (fun κ => (c κ t).first) (fun κ => (c κ t).toFirst (relabel e (g κ))) 1 ≤ g₁

/-- Digests. If full preimages are valid for digest chains, then bounds on the gaps against h and the two levels give
the three hypotheses on digests. -/
theorem digests_from_chain (hv : ∀ κ t d m, (𝔯 κ).P.valid t d m ↔ (c κ t).valid d (e m)) (s : ∀ κ, (𝔯 κ).Sane)
    {gh g₂ g₁ : ℝ} :
    (∀ t, Levels e c wK t (fun κ => (𝔯 κ).gameFork t) gh g₂ g₁ →
      gap wK (fun κ => (𝔯 κ).P.valid t) (fun κ => (𝔯 κ).gameFork t) 1 ≤ gh + g₂ + g₁) ∧
    (Levels e c wK 0 (fun κ => (𝔯 κ).gameFirst) gh g₂ g₁ →
      gap wK (fun κ => (𝔯 κ).P.valid 0) (fun κ => (𝔯 κ).gameFirst) 1 ≤ gh + g₂ + g₁) ∧
    ∀ j t, Levels e c wK t (fun κ => (𝔯 κ).gameLate j t) gh g₂ g₁ →
      gap wK (fun κ => (𝔯 κ).P.valid t) (fun κ => (𝔯 κ).gameLate j t) 1 ≤ gh + g₂ + g₁ := by
  have k : ∀ t (g : ∀ κ, Game ℂ (𝔯 κ).X 𝕊.Msg 𝕊.Dg), (∀ κ, Fair (g κ)) → Levels e c wK t g gh g₂ g₁ →
      gap wK (fun κ => (𝔯 κ).P.valid t) g 1 ≤ gh + g₂ + g₁ := fun t g f l => by
    refine le_trans (le_of_eq ?_) ((digest_chain wK (fun κ => c κ t) (fun κ => relabel_fair e (f κ)) 1).2.trans
      (add_le_add (add_le_add l.1 l.2.1) l.2.2))
    exact congrArg (fun x => |mean wK x|) (funext fun κ =>
      congrArg₂ _ (relabel_worlds e (hv κ t) 1).1.symm (relabel_worlds e (hv κ t) 1).2.symm)
  exact ⟨fun t => k t _ fun κ => (Run.early_fair (s κ)).2.1 t, k 0 _ fun κ => (Run.early_fair (s κ)).2.2,
    fun j t => k t _ fun κ => Run.late_fair (s κ) j t⟩

/-- The collision finder of step (ii) as one program: it names the last round (true) or the first (false), the digest,
and both full preimages. -/
def Run.clashes (𝔯 : Run 𝕊 μ0 ε A) : Prog ℂ ℂ (Bool × 𝕊.Dg × (Mv × Bt × Nu) × (Mv × Bt × Nu)) :=
  dropRest ((Prog.meas id fun a => 𝔯.holds a ∘ₗ 𝔯.start).bind fun a =>
    readAs (finder (𝔯.forkEq a) fun j m => 𝔯.fork j a.1 fun _ b => ¬ 𝔯.Same a b ∧ 𝔯.ends b = m) fun m =>
      if 𝔯.P.valid 0 (a.1.2 0) (a.2.1 0) ∧ 𝔯.P.valid 0 (a.1.2 0) m.1 ∧ m.1 ≠ a.2.1 0 then (false, a.1.2 0, e (a.2.1 0), e m.1)
      else (true, a.1.2 (Fin.last _), e (a.2.1 (Fin.last _)), e m.2))

/-- Collisions. That program finds a collision of the chain at least as often as the finder wins, so chain_collisions
bounds the hypothesis on collisions. -/
theorem collisions_from_chain (k0 : ∀ κ, 0 ≤ wK κ) (hv : ∀ κ t d m, (𝔯 κ).P.valid t d m ↔ (c κ t).valid d (e m)) :
    mean wK (fun κ => (𝔯 κ).collide) ≤ mean wK fun κ =>
      ((𝔯 κ).clashes e).pr (fun t => Clash (c κ (if t.1 then Fin.last _ else 0)).valid t.2) 1 := by
  refine sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left ?_ (k0 κ)
  have := dropRest_ex ((Prog.meas id fun a => (𝔯 κ).holds a ∘ₗ (𝔯 κ).start).bind fun a =>
    readAs (finder ((𝔯 κ).forkEq a) fun j m => (𝔯 κ).fork j a.1 fun _ b => ¬ (𝔯 κ).Same a b ∧ (𝔯 κ).ends b = m) fun m =>
      if (𝔯 κ).P.valid 0 (a.1.2 0) (a.2.1 0) ∧ (𝔯 κ).P.valid 0 (a.1.2 0) m.1 ∧ m.1 ≠ a.2.1 0
      then (false, a.1.2 0, e (a.2.1 0), e m.1) else (true, a.1.2 (Fin.last _), e (a.2.1 (Fin.last _)), e m.2))
    (fun t => if Clash (c κ (if t.1 then Fin.last _ else 0)).valid t.2 then 1 else 0) 1
  simp only [ite_mul, one_mul, zero_mul] at this
  refine le_of_le_of_eq ?_ this.symm
  rw [Prog.ex_bind, Prog.ex_meas]
  refine sum_le_sum fun a _ => sum_le_sum fun k _ => ?_
  refine ite_le_ite_of_imp (sq_nonneg _) fun h => ?_
  show Clash (c κ (if (ite _ _ _ : Bool × _).1 then _ else _)).valid (ite _ _ _ : Bool × _).2
  split_ifs with p q q
  · simp at q
  · exact ⟨e.injective.ne p.2.2.symm, (hv ..).1 p.1, (hv ..).1 p.2.1⟩
  · obtain ⟨x, y, z⟩ := h.resolve_left p
    exact ⟨e.injective.ne z.symm, (hv ..).1 x, (hv ..).1 y⟩
  · simp at q
/-- That program is a quantum process. -/
theorem clashes_weight (𝔯 : Run 𝕊 μ0 ε A) (ψ : ℂ) : (𝔯.clashes e).wt ψ ≤ ‖ψ‖ ^ 2 := by
  have := fun c : Prog ℂ 𝔯.X (Bool × 𝕊.Dg × (Mv × Bt × Nu) × (Mv × Bt × Nu)) => dropRest_ex c (fun _ => 1) ψ
  simp only [one_mul] at this
  refine (this _).trans_le ?_
  rw [Prog.ex_bind, Prog.ex_meas]
  refine (sum_le_sum fun a _ => (le_add_of_nonneg_right (sq_nonneg _)).trans
    (finder_weight _ _ (fun j x => ?_) _)).trans ((𝔯.holds_orth₁.sum_le _ (𝔯.start ψ)).trans_eq ?_)
  · have := 𝔯.fork_sum univ j a.1 (p := fun (i : Option (𝕊.Msg × 𝕊.Msg)) _ b =>
      i.elim (𝔯.Same a b) fun m => ¬ 𝔯.Same a b ∧ 𝔯.ends b = m) fun i _ i' _ _ b x y => by
        cases i <;> cases i' <;> simp_all
    rw [Fintype.sum_option] at this
    have k := ((congrArg (ev · x) this).trans ((𝔯.fork_proj _ _ _).ev_eq x)).trans_le ((𝔯.fork_proj _ _ _).le x)
    simp only [ev_add, ev_sum, (𝔯.fork_proj _ _ _).ev_eq] at k
    exact k
  · rw [show 𝔯.start ψ = ψ • 𝔯.start 1 by rw [← _root_.map_smul, smul_eq_mul, mul_one], norm_smul, mul_pow, 𝔯.start_norm₁, mul_one]
end digests
end LatticeFold
