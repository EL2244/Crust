import Ml87.Glaze.Centred.Game.Proof.Fixed.Compose
import Ml87.Glaze.Groups.Statement.Draws
import Ml87.Glaze.Joined.Proof.Draws.Twin
-- A copy of `Ml87.Glaze.Joined.Proof.Draws.Compose` for keys on small groups.
/-! # From one unit to all units that start -/
noncomputable section
namespace Glaze.Game.Joined.Redraw
open Common hiding Vec
open Common.Ladder Common.Ladder.Inter JointTest JointTest.Units Function Classical Real
open Glaze.Game.Fixed.Compose (noDraw_logged value_le_val step_point step_still)
open scoped ENNReal
variable {R : Rotation}

/-! ## The game over independent units, one for each party and attempt -/
/-- The number of the row, and the rest. -/
abbrev Rest := ℕ × Pair
/-- Draws under one matrix, which may read the row, the rest and `κ` at each step. -/
structure Kit (R : Rotation) where
  (F L : Type)
  listed : Rest → (Fin 128 → ℤ) → PMF (Entry × F)
  committed : Rest → (Fin 128 → ℤ) → Entry × F → Twist R → PMF ((ℤ × L) × Pair)
  scored : Rest → (Fin 128 → ℤ) → L → Chal → PMF ℤ
def kit (D : Draws R) (A : Mat) : Kit R :=
  ⟨D.Fixed, D.Latent, fun x => D.listed x.1, fun x _ => D.committed x.1 A x.2, fun x => D.scored x.1 x.2⟩
def Kit.shows (K : Kit R) (x : Rest) (κ : Fin 128 → ℤ) (w : Entry → Twist R) (c : Entry → ℤ × Pair → Option Chal) :
    PMF (Entry × (ℤ × Pair) × ℤ) := do
  let p ← K.listed x κ; let d ← K.committed x κ p (w p.1)
  pure (p.1, (d.1.1, d.2), ← (c p.1 (d.1.1, d.2)).elim (pure 0) (K.scored x p.1.κ d.1.2))
inductive Use (R : Rotation) | list (x : Rest) (κ : Fin 128 → ℤ) | commit (w : Twist R) | score (c : Chal)
abbrev Use.Ans : Use R → Type | list .. => Option Entry | commit _ => Option (ℤ × Pair) | score _ => Option ℤ
inductive St (F L : Type) | fresh | listed (x : Rest) (κ : Fin 128 → ℤ) (p : Entry × F) | drawn (x : Rest) (κ : Fin 128 → ℤ) (l : L) | done
/-- One unit: the entry, then radius and nonce, then the score, each at most once. -/
def Kit.unit (ok : Rest → (Fin 128 → ℤ) → Prop) (K : Kit R) : (y : Use R) → St K.F K.L → PMF (y.Ans × St K.F K.L)
  | .list x κ, .fresh => if ok x κ then (K.listed x κ).map fun p => (some p.1, .listed x κ p) else .pure (none, .fresh)
  | .list .., s => .pure (none, s)
  | .commit w, .listed x κ p => (K.committed x κ p w).map fun d => (some (d.1.1, d.2), .drawn x p.1.κ d.1.2)
  | .commit _, s => .pure (none, s)
  | .score c, .drawn x κ l => if Fit c then (K.scored x κ l c).map fun n => (some n, .done) else .pure (none, .drawn x κ l)
  | .score _, s => .pure (none, s)
abbrev Over (ι : Type) (R : Rotation) := Prog (Σ _ : ι, Use R) fun y => y.2.Ans
/-- The chance that a program over fresh units returns a true proposition. -/
def Kit.odds {ι : Type} (ok : Rest → (Fin 128 → ℤ) → Prop) (K : Kit R) (p : Over ι R Prop) : ℝ≥0∞ :=
  (lawWith (Ladder.joint (Q := fun _ : ι => Use R) (σ := fun _ => St K.F K.L) (R := fun _ => Use.Ans) fun _ => K.unit ok) p
    fun _ => .fresh).toOuterMeasure {y | y.1}
def starts {ι : Type} (y : Σ _ : ι, Use R) : Bool := y.2 matches .list ..
/-- Party, pool and attempt. -/
abbrev Slot (Γ : Setting) := Party Γ.ρ × Sid × Fin (2 ^ 17)

namespace Compose
variable (Δ : Rest → (Fin 128 → ℤ) → Prop)

/-! ## A strategy with no draw reads one attempt -/
section One
variable {α : Type} {p : Prog (Use R) Use.Ans α}
theorem run_done (h : NoDraw p) : ∃ v, ∀ K : Kit R, (lawWith (K.unit Δ) p .done).map Prod.fst = .pure v := by
  induction p with
  | ret a => exact ⟨a, fun _ => PMF.pure_map _ _⟩
  | draw => exact h.elim
  | ask x f ih =>
    cases x <;> obtain ⟨v, hv⟩ := ih none (h none) <;>
      exact ⟨v, fun K => by (rw [lawWith, Kit.unit, PMF.pure_bind, hv]; simp)⟩

theorem run_drawn (h : NoDraw p) : ∃ (c : Option Chal) (g : ℤ → α), (∀ c' ∈ c, Fit c') ∧ ∀ (K : Kit R) x κ l,
    (lawWith (K.unit Δ) p (.drawn x κ l)).map Prod.fst = (c.elim (pure 0) (K.scored x κ l) : PMF ℤ).map g := by
  induction p with
  | ret a => exact ⟨none, fun _ => a, by simp, fun _ _ _ _ => (PMF.pure_map _ _).trans (PMF.pure_map (fun _ => a) (0 : ℤ)).symm⟩
  | draw => exact h.elim
  | ask y f ih =>
    have pass : ∀ r, (∀ (K : Kit R) x κ l, K.unit Δ y (.drawn x κ l) = .pure (r, .drawn x κ l)) → _ := fun r e => by
      have := ih r (h r)
      simp only [← fun (K : Kit R) x κ l => show lawWith (K.unit Δ) (.ask y f) (.drawn x κ l) =
        lawWith (K.unit Δ) (f r) (.drawn x κ l) by rw [lawWith, e, PMF.pure_bind]] at this
      exact this
    cases y with
    | list => exact pass none fun _ _ _ _ => rfl
    | commit => exact pass none fun _ _ _ _ => rfl
    | score c =>
      by_cases fit : Fit c
      · choose g hg using fun n : ℤ => run_done Δ (h (some n))
        refine ⟨some c, g, by simpa using fit, fun K x κ l => ?_⟩
        rw [lawWith, Kit.unit, if_pos fit, PMF.bind_map, PMF.map_bind, Option.elim]
        exact congrArg _ (funext fun n => hg n K)
      · exact pass none fun _ _ _ _ => if_neg fit

theorem run_listed (h : NoDraw p) : ∃ (w : Twist R) (c : ℤ × Pair → Option Chal) (g : (ℤ × Pair) × ℤ → α),
    (∀ y, ∀ c' ∈ c y, Fit c') ∧ ∀ (K : Kit R) x κ q, (lawWith (K.unit Δ) p (.listed x κ q)).map Prod.fst =
      (K.committed x κ q w).bind fun d =>
        ((c (d.1.1, d.2)).elim (pure 0) (K.scored x q.1.κ d.1.2) : PMF ℤ).map fun n => g ((d.1.1, d.2), n) := by
  induction p with
  | ret a =>
    refine ⟨(twisting R).support_nonempty.choose, fun _ => none, fun _ => a, by simp, fun _ _ _ _ => (PMF.pure_map _ _).trans ?_⟩
    exact ((congrArg _ (funext fun _ => PMF.pure_map (fun _ => a) (0 : ℤ))).trans (PMF.bind_const ..)).symm
  | draw => exact h.elim
  | ask y f ih =>
    have pass : ∀ r, (∀ (K : Kit R) x κ q, K.unit Δ y (.listed x κ q) = .pure (r, .listed x κ q)) → _ := fun r e => by
      have := ih r (h r)
      simp only [← fun (K : Kit R) x κ q => show lawWith (K.unit Δ) (.ask y f) (.listed x κ q) =
        lawWith (K.unit Δ) (f r) (.listed x κ q) by rw [lawWith, e, PMF.pure_bind]] at this
      exact this
    cases y with
    | list => exact pass none fun _ _ _ _ => rfl
    | score => exact pass none fun _ _ _ _ => rfl
    | commit w =>
      choose c g hc e using fun y : ℤ × Pair => run_drawn Δ (h (some y))
      refine ⟨w, c, fun z => g z.1 z.2, hc, fun K x κ q => ?_⟩
      rw [lawWith, Kit.unit, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun d => e (d.1.1, d.2) K x q.1.κ d.1.2)

theorem run_list {x κ} (pass : Δ x κ) {f : Option Entry → Prog (Use R) Use.Ans α} (h : ∀ r, NoDraw (f r)) :
    ∃ w c, ∃ g : Entry × (ℤ × Pair) × ℤ → α, (∀ e y, ∀ c' ∈ c e y, Fit c') ∧ ∀ K : Kit R,
      (lawWith (K.unit Δ) (.ask (.list x κ) f) .fresh).map Prod.fst = (K.shows x κ w c).map g := by
  choose w c g hc e using fun y : Entry => run_listed Δ (h (some y))
  refine ⟨w, c, fun z => g z.1 z.2, hc, fun K => ?_⟩
  rw [lawWith, Kit.unit, if_pos pass, PMF.bind_map, PMF.map_bind]
  refine Eq.trans (congrArg _ (funext fun q => e q.1 K x κ q)) (ext_mean fun φ => ?_)
  simp only [Kit.shows, mean_bind, mean_bind', mean_map, mean_pure']
end One

/-! ## The Rényi step -/
/-- A list call that answers. -/
def answers : (y : Use R) → y.Ans → Prop | .list .., r => r ≠ none | _, _ => False
theorem charges {ι α : Type} {p : Over ι R α} {N : ℕ} (h : Law.Calls starts p N) : Charges (fun y r => answers y.2 r) p N := by
  induction p generalizing N with
  | ret => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih =>
    intro r
    split_ifs with c
    · obtain ⟨i, _ | _ | _⟩ := y
      exacts [⟨h.1, ih r (h.2 r)⟩, c.elim, c.elim]
    · exact ih r (Law.calls_mono (h.2 r) (Nat.sub_le ..))

theorem value_fresh (K E : Kit R) {a : ℝ} (ha : 1 < a) {M : ℝ≥0∞} (M1 : 1 ≤ M) (Mt : M ≠ ⊤)
    (H : ∀ x κ, Δ x κ → ∀ w c, (∀ e y, ∀ c' ∈ c e y, Fit c') → renyi a (K.shows x κ w c) (E.shows x κ w c) ≤ M)
    (u : Prog (Use R) Use.Ans Unit) (hu : NoDraw u) :
    Units.value (K.unit Δ) (E.unit Δ) (fun _ _ => True) answers a M u (point .fresh) (point .fresh) ≤ 1 := by
  induction u with
  | ret =>
    have one {σ : Type} (s : σ) : ∑' t, point s t = 1 := by simpa using tsum_point s fun _ => 1
    simp [Units.value, one]
  | draw => exact zero_le
  | ask y k ih =>
    have pass : ∀ r₀, (∀ K : Kit R, K.unit Δ y .fresh = .pure (r₀, .fresh)) → ¬ answers y r₀ → Units.value (K.unit Δ) (E.unit Δ)
        (fun _ _ => True) answers a M (.ask y k) (point .fresh) (point .fresh) ≤ 1 := fun r₀ e n => by
      rw [Units.value, tsum_eq_single r₀ fun r c => by
        rw [step_still (e K), if_neg c, value_zero _ _ _ _ _ _ (by linarith), mul_zero, ite_self]]
      rw [if_pos trivial, if_neg n, one_mul, step_still (e K), step_still (e E), if_pos rfl, if_pos rfl]
      exact ih r₀ (hu r₀)
    cases y with
    | commit => exact pass none (fun _ => rfl) id
    | score => exact pass none (fun _ => rfl) id
    | list x κ =>
      by_cases ok : Δ x κ
      swap; · exact pass none (fun _ => if_neg ok) fun n => n rfl
      have top : val (K.unit Δ) (E.unit Δ) (fun _ _ => True) a (.ask (.list x κ) k) (point .fresh) (point .fresh) ≤ M := by
        refine (val_le _ _ _ a ha hu _ _ [] (by simp)).trans ?_
        obtain ⟨w, c, g, hc, e⟩ := run_list Δ ok fun r => noDraw_logged (hu r) [⟨.list x κ, r⟩]
        refine le_trans (le_of_eq ?_) ((renyi_map ha _ _ (Prod.snd ∘ g)).trans (H x κ ok w c hc))
        rw [← PMF.map_comp, ← PMF.map_comp, ← e, ← e, PMF.map_comp, PMF.map_comp]
        simp only [mass, tsum_point]
        exact tsum_congr fun t => if_pos fun _ _ => trivial
      rw [val] at top
      simp only [if_true] at top
      rw [Units.value]
      calc _ ≤ ∑' r, M⁻¹ * val (K.unit Δ) (E.unit Δ) (fun _ _ => True) a (k r) (step (K.unit Δ) (point .fresh) (.list x κ) r)
            (step (E.unit Δ) (point .fresh) (.list x κ) r) := ENNReal.tsum_le_tsum fun r => by
            rw [if_pos trivial]
            rcases r with _ | e
            · rw [show step (K.unit Δ) (point .fresh) (.list x κ) none = 0 by
                rw [step_point, Kit.unit, if_pos ok]; funext t; simp, value_zero _ _ _ _ _ _ (by linarith), mul_zero]
              exact zero_le
            · rw [if_pos (show answers (.list x κ) (some e) from nofun)]
              exact mul_le_mul_right (value_le_val _ _ _ _ _ M1 ..) _
        _ ≤ M⁻¹ * M := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right top _
        _ = 1 := ENNReal.inv_mul_cancel (zero_lt_one.trans_le M1).ne' Mt

theorem odds_renyi {ι : Type} [Fintype ι] (K E : Kit R) {a : ℝ} (ha : 1 < a) {M B : ℝ≥0∞} (M1 : 1 ≤ M) (Mt : M ≠ ⊤) (Bt : B ≠ ⊤)
    (H : ∀ x κ, Δ x κ → ∀ w c, (∀ e y, ∀ c' ∈ c e y, Fit c') → renyi a (K.shows x κ w c) (E.shows x κ w c) ≤ M)
    {p p' : Over ι R Prop} (twin : Twin a (fun _ B => 1 ≤ B) p p' B) {N : ℕ} (h : Law.Calls starts p N) : K.odds Δ p ^ a ≤ M ^ N * B * E.odds Δ p' ^ (a - 1) := by
  have v : best (K.unit Δ) (E.unit Δ) (fun _ _ => True) answers a M (point .fresh) (point .fresh) ≤ 1 :=
    iSup_le fun u => value_fresh Δ K E ha M1 Mt H u u.2
  have main := total_twin (ι := ι) (U := fun _ => Use R) (V := fun _ => Use.Ans) (fun _ => K.unit Δ) (fun _ => E.unit Δ)
    (fun _ => answers) {v | v} (fun _ => .fresh) (fun _ => .fresh) ha M1 Mt twin Bt (charges h)
    (fun _ => point .fresh) (fun _ => point .fresh) (fun _ => by simpa using (tsum_point St.fresh fun _ => 1).trans_ne ENNReal.one_ne_top)
    fun _ => ne_top_of_le_ne_top ENNReal.one_ne_top v
  rw [total_point (σ := fun _ => St K.F K.L), total_point (σ := fun _ => St E.F E.L), ← chance_plain, ← chance_plain] at main
  exact main.trans (mul_le_mul_left (mul_le_mul_left (mul_le_of_le_one_left' (Finset.prod_le_one' fun _ _ => v)) _) _)

/-! ## The additive step -/
section Add
variable (K : Kit R) (listed : Rest → (Fin 128 → ℤ) → PMF (Entry × K.F))
  (committed : Rest → (Fin 128 → ℤ) → Entry × K.F → Twist R → PMF ((ℤ × K.L) × Pair))
/-- What a listed unit may still cost. -/
def owed : St K.F K.L → ℝ≥0∞ | .listed x κ q => ⨆ w, Common.excess (K.committed x κ q w) (committed x κ q w) | _ => 0
theorem unit_excess {ε : ℝ≥0∞} (H : ∀ x κ, Δ x κ → ∀ q, Common.excess (K.listed x κ) (listed x κ) + owed K committed (.listed x κ q) ≤ ε)
    (i : Unit) (y : Use R) (s : St K.F K.L) : ∃ δ, Common.excess (K.unit Δ y s) (Kit.unit Δ { K with listed, committed } y s) ≤ δ ∧
      ∀ r ∈ (K.unit Δ y s).support, δ + owed K committed r.2 ≤ (starts ⟨i, y⟩).toNat * ε + owed K committed s := by
  have still {r} (e : K.unit Δ y s = .pure (r, s)) (e' : Kit.unit Δ { K with listed, committed } y s = .pure (r, s)) : ∃ δ,
      Common.excess (K.unit Δ y s) (Kit.unit Δ { K with listed, committed } y s) ≤ δ ∧
      ∀ r ∈ (K.unit Δ y s).support, δ + owed K committed r.2 ≤ (starts ⟨i, y⟩).toNat * ε + owed K committed s :=
    ⟨0, by rw [e, e', excess_self], fun r hr => by
      rw [e, PMF.mem_support_pure_iff] at hr; subst hr; rw [zero_add]; exact le_add_self⟩
  cases y <;> cases s <;> try exact still rfl rfl
  case list.fresh x κ =>
    by_cases ok : Δ x κ
    swap; · exact still (if_neg ok) (if_neg ok)
    simp only [Kit.unit, if_pos ok]
    refine ⟨_, excess_map .., fun r hr => ?_⟩
    obtain ⟨q, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (H x κ ok q).trans (le_add_right (by simp [starts]))
  case commit.listed w x κ q =>
    refine ⟨_, excess_map .., fun r hr => ?_⟩
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact le_add_left ((add_zero _).trans_le (le_iSup (fun w => Common.excess (K.committed x κ q w) (committed x κ q w)) w))
  case score.drawn c x κ l =>
    by_cases fit : Fit c
    swap; · exact still (if_neg fit) (if_neg fit)
    refine ⟨0, (excess_self _).le, fun r hr => ?_⟩
    rw [Kit.unit, if_pos fit] at hr
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (add_zero _).trans_le zero_le

theorem excess_units {ι α : Type} [Fintype ι] {ε : ℝ≥0∞}
    (H : ∀ x κ, Δ x κ → ∀ q, Common.excess (K.listed x κ) (listed x κ) + owed K committed (.listed x κ q) ≤ ε)
    {p : Over ι R α} {N : ℕ} (h : Law.Calls starts p N) (s : ι → St K.F K.L) :
    Common.excess (lawWith (Ladder.joint (Q := fun _ : ι => Use R) (σ := fun _ => St K.F K.L) (R := fun _ => Use.Ans) fun _ => K.unit Δ) p s)
      (lawWith (Ladder.joint (Q := fun _ : ι => Use R) (σ := fun _ => St K.F K.L) (R := fun _ => Use.Ans)
        fun _ => Kit.unit Δ { K with listed, committed }) p s) ≤ N * ε + ∑ i, owed K committed (s i) := by
  induction p generalizing N s with
  | ret => exact (excess_self _).trans_le zero_le
  | draw l k ih => exact (excess_bind_right ..).trans (mean_le _ fun b hb => ih b (h b hb) s)
  | ask y k ih =>
    obtain ⟨i, y⟩ := y
    obtain ⟨δ, d, e⟩ := unit_excess Δ K listed committed H () y (s i)
    simp only [lawWith, Ladder.joint, PMF.monad_map_eq_map, PMF.bind_map]
    refine (excess_bind_le_mean ..).trans ((add_le_add_left d _).trans ?_)
    rw [← mean_const (K.unit Δ y (s i)) δ, ← mean_add]
    refine mean_le _ fun r hr => (add_le_add_right (ih r.1 (h.2 r.1) _) _).trans ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h.1
    dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (fun j => owed K committed (s j)) (Finset.mem_univ i),
      update_self, Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)], Nat.add_sub_cancel_left]
    calc _ = δ + owed K committed r.2 + (m * ε + ∑ j ∈ Finset.univ.erase i, owed K committed (s j)) := by ring
      _ ≤ _ := add_le_add_left (e r hr) _
      _ = _ := by push_cast; rw [show starts ⟨(), y⟩ = starts ⟨i, y⟩ from rfl]; ring
end Add
end Compose

open Compose in
/-- The bound for one unit and the budget of the draws give the bound for all. -/
theorem composes {ι : Type} [Fintype ι] (Δ : Rest → (Fin 128 → ℤ) → Prop) (K E : Kit R) (listed committed) {ε a d b : ℝ} {N : ℕ} {p p' : Over ι R Prop}
    (e0 : 0 ≤ ε) (ha : 1 < a) (d0 : 0 ≤ d) (b0 : 0 ≤ b) (calls : Law.Calls starts p N) (twin : Twin a (fun _ B => 1 ≤ B) p p' (.ofReal (exp ((a - 1) * b))))
    (near : ∀ x κ, Δ x κ → ∃ ε₁ ε₂, ε₁ + ε₂ ≤ ε ∧ statDist (K.listed x κ) (listed x κ) ≤ ε₁ ∧
      (∀ q w, statDist (K.committed x κ q w) (committed x κ q w) ≤ ε₂) ∧ ∀ w c, (∀ e y, ∀ c' ∈ c e y, Fit c') →
        renyi a (Kit.shows { K with listed, committed } x κ w c) (E.shows x κ w c) ≤ .ofReal (exp ((a - 1) * d))) :
    (K.odds Δ p).toReal ≤ N * ε + exp (N * d + b) * (E.odds Δ p').toReal ^ (1 - 1 / a) := by
  have a0 : 0 < a := by linarith
  have add := excess_units Δ K listed committed (ε := .ofReal ε) (fun x κ ok q => by
    obtain ⟨ε₁, ε₂, l, h₁, h₂, -⟩ := near x κ ok
    refine le_trans (add_le_add (excess_le_ofReal h₁) (iSup_le fun w => excess_le_ofReal (h₂ q w))) ?_
    rw [← ENNReal.ofReal_add ((statDist_nonneg ..).trans h₁) ((statDist_nonneg ..).trans (h₂ q (twisting R).support_nonempty.choose))]
    exact ENNReal.ofReal_le_ofReal l) calls fun _ => .fresh
  have ren := odds_renyi Δ { K with listed, committed } E ha (M := .ofReal (exp ((a - 1) * d)))
    (ENNReal.one_le_ofReal.2 (one_le_exp (mul_nonneg (by linarith) d0))) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (fun x κ ok => let ⟨_, _, _, _, _, h⟩ := near x κ ok; h) twin calls
  have k := ENNReal.rpow_le_rpow ren (one_div_pos.2 a0).le
  rw [← ENNReal.rpow_mul, mul_one_div_cancel a0.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 a0).le,
    ← ENNReal.rpow_mul, show (a - 1) * (1 / a) = 1 - 1 / a by field_simp, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← exp_nat_mul, ← exp_add, ← exp_mul] at k
  have θ0 : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one a0]; exact ha
  have up : exp ((N * ((a - 1) * d) + (a - 1) * b) * (1 / a)) ≤ exp (N * d + b) := exp_le_exp.2 <|
    calc _ = (N * d + b) * (1 - 1 / a) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [add_comm, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg θ0.le, ENNReal.ofReal_toReal (a := E.odds Δ p') (event_ne_top _ _),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine le_trans (event_le_add_excess ..) (add_le_add (k.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal up) _)) (add.trans_eq ?_))
  simp [owed]

end Glaze.Game.Joined.Redraw
