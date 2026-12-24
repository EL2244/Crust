import LargeTables.Proof.Engine.Reach

/-! A bound on the mass at each marked peek gives a bound on the chance of a hit. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Peeks
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {η : ℝ}

theorem avg_mono {fake moved : Bool} {α : Type} (A : Prog G.Call (Setting.Call.Ans G) α) {φ φ' : Omega G → α → Pub G → Log G → ℝ≥0∞}
    (h : ∀ ω a z τ, Reach C C' X z τ → (world C C' fake moved).weight ω τ ≠ 0 → φ ω a z τ ≤ φ' ω a z τ) :
    avg C C' X fake moved A φ ≤ avg C C' X fake moved A φ' :=
  mean_mono _ fun r hr => let m := (world C C' fake moved).mem_run (stepReach G C C' X α A).1 r hr; h _ _ _ _ m.1 m.2
theorem avg_add {fake moved : Bool} {α : Type} (A : Prog G.Call (Setting.Call.Ans G) α) (φ φ' : Omega G → α → Pub G → Log G → ℝ≥0∞) :
    avg C C' X fake moved A (fun ω a z τ => φ ω a z τ + φ' ω a z τ) = avg C C' X fake moved A φ + avg C C' X fake moved A φ' := mean_add ..
theorem avg_const {fake moved : Bool} {α : Type} (A : Prog G.Call (Setting.Call.Ans G) α) (c : ℝ≥0∞) :
    avg C C' X fake moved A (fun _ _ _ _ => c) = c := mean_const ..
/-- The comparison of two worlds on states and logs of Reach. -/
theorem avg_le_avg {fake moved fake' moved' : Bool} {α : Type} (A : Prog G.Call (Setting.Call.Ans G) α)
    {φ φ' : Omega G → α → Pub G → Log G → ℝ≥0∞} (h : ∀ a z τ, Reach C C' X z τ →
      (world C C' fake moved).mass (φ · a z τ) τ ≤ (world C C' fake' moved').mass (φ' · a z τ) τ) :
    avg C C' X fake moved A φ ≤ avg C C' X fake' moved' A φ' :=
  Peeks.compare _ _ (α × Pub G) _ _ (world C C' fake moved) (world C C' fake' moved') _ _ (fun ω (a : α × Pub G) τ => φ ω a.1 a.2 τ)
    (fun ω (a : α × Pub G) τ => φ' ω a.1 a.2 τ) (stepReach G C C' X α A).1 fun a τ r => h a.1 a.2 τ r
/-- The union bound on the peeks of the public program. -/
theorem avg_hit_le {fake moved : Bool} {α : Type} (A : Prog G.Call (Setting.Call.Ans G) α) (B : Omega G → Log G → (q : Peek G) → q.Ans → Prop)
    (c : Log G → Peek G → ℝ≥0∞) (h : ∀ τ q, Stands C C' X τ q → (world C C' fake moved).mass
      (fun ω => mean (answer C C' fake moved ω q) fun r => ind (B ω τ q r)) τ ≤ c τ q * (world C C' fake moved).mass 1 τ) :
    avg C C' X fake moved A (fun ω _ _ τ => ind (Hit (B ω) τ)) ≤ avg C C' X fake moved A fun _ _ _ τ => total c τ :=
  Peeks.union _ _ _ _ _ _ _ B c (stepReach G C C' X α A).2 h
/-- An event at marked peeks, of which there is one for each name. -/
theorem has_le (names : StepNames) (g : Given G C C' X η) {fake moved : Bool} {M : Peek G → Prop} (hM : M ∈ [FirstOpen C, LastBlind C, FirstLast])
    {E : Omega G → Peek G → Prop} (sub : ∀ ω q, E ω q → M q) {ε : ℝ≥0∞} (h : ∀ τ q, Stands C C' X τ q → M q →
      (world C C' fake moved).mass (fun ω => ind (E ω q)) τ ≤ ε * (world C C' fake moved).mass 1 τ)
    {α : Type} (A : Prog G.Call (Setting.Call.Ans G) α) (N : Setting.Counts) (hN : N.Bound A) :
    avg C C' X fake moved A (fun ω _ _ τ => ind (Has (E ω) τ)) ≤ N.names * ε := by
  have key := avg_hit_le (C := C) (C' := C') (X := X) (fake := fake) (moved := moved) A (fun ω _ q _ => E ω q) (fun _ q => ind (M q) * ε)
    fun τ q st => by
      simp only [mean_const]
      by_cases m : M q
      · rw [ind_pos m, one_mul]; exact h τ q st m
      · refine le_trans (World.mass_mono _ fun ω _ => (ind_neg fun e => m (sub ω q e)).le) ?_
        rw [World.mass_zero]; exact zero_le
  simp only [hit_iff_mem, total_mul] at key
  refine key.trans (mean_le _ fun r hr => mul_le_mul_left ?_ _)
  exact ((world C C' fake moved).mem_run (names G C C' X η g α A N hN M hM) r hr).1
/-- The same as a claim Rare. -/
theorem rare_of_marked (names : StepNames) {fake moved : Bool} (M : (G : Setting) → Finset G.H → Peek G → Prop)
    (hM : ∀ G C, M G C ∈ [FirstOpen C, LastBlind C, FirstLast]) (E : (G : Setting) → (C C' : Finset G.H) → Omega G → Peek G → Prop)
    (sub : ∀ G C C' ω q, E G C C' ω q → M G C q) (h : ∀ G C C' X η, Given G C C' X η → ∀ τ q, Stands C C' X τ q → M G C q →
      (world C C' fake moved).mass (fun ω => ind (E G C C' ω q)) τ ≤ .ofReal η * (world C C' fake moved).mass 1 τ) :
    Rare fake moved (fun G C C' ω _ τ => Has (E G C C' ω) τ) fun _ N η => N.names * .ofReal η :=
  fun G C C' X η g _ A N hN => has_le names g (hM G C) (sub G C C') (h G C C' X η g) A N hN

end LargeTables.Engine
