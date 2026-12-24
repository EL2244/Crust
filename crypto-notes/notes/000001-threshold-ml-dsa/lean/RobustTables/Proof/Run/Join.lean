import RobustTables.Proof.Run.Inner

/-! # The run for `u`: the step from its parts, and the bound in numbers -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p}

theorem mean_aside {Z Z' α σ : Type} {V : Z → Type} {V' : Z' → Type} (h : (z : Z) → σ → PMF (V z × σ)) (ν : (z : Z') → PMF (V' z))
    (x : Prog (Z ⊕ Z') (Two V V') α) (s : σ) (ψ : α × σ → ℝ≥0∞) :
    mean (lawWith h (aside ν x) s) ψ = mean (lawWith (under h (keeps ν)) x (fun _ => none, s)) fun r => ψ (r.1, r.2.2) := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve]

/-- All oracles of the holders as one host. -/
def base (ν : Shares → PMF Pair) (E : Firm.Hashing) :
    Base X (Tab (Ahead.Val (X := X)) × Tab (After.Val (X := X)) × Tab (Table.Val (R := X.R)) × E.σ) :=
  under (under (under E.answer (keeps Table.law)) (keeps After.law)) (keeps (Ahead.law ν))

theorem mean_closed {α : Type} (ν : Shares → PMF Pair) (E : Firm.Hashing) (x : X.Whole α) (e : E.σ) (ψ : α × E.σ → ℝ≥0∞) :
    mean (lawWith E.answer (closed ν x) e) ψ =
      mean (lawWith (base ν E) x (fun _ => none, fun _ => none, fun _ => none, e)) fun r => ψ (r.1, r.2.2.2.2) := by
  rw [closed, mean_aside, mean_aside, mean_aside]; rfl

variable {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f}

omit [Fintype X.R.R₁] in
theorem price_ge (least : 0 < Y.least) (h' m : ℕ) :
    ((h' + m : ℕ) * (14 / Y.least) + 2 * ((h' + m : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card Y.Dg) + (Y.tallying C).commits.bound ⟨h', h', m, m, m⟩ ≤
      .ofReal (Y.price C h' m) := by
  have l : (Y.least : ℝ≥0∞) ≠ 0 := by exact_mod_cast least.ne'
  have d : (Fintype.card Y.Dg : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have s : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have fin : (Y.tallying C).commits.bound ⟨h', h', m, m, m⟩ ≠ ⊤ := by
    unfold Committing.bound
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩
    · exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) l
    · exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) s
    · exact ENNReal.div_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) d
  have l' : (0 : ℝ) < Y.least := by exact_mod_cast least
  have d' : (0 : ℝ) < Fintype.card Y.Dg := by exact_mod_cast Fintype.card_pos
  rw [price, ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal fin, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos l', ENNReal.ofReal_div_of_pos d', ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ← Nat.cast_add, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_ofNat]
  gcongr
  norm_num

theorem hosts_of (hop : ToolsHop Y C U) (counts : Counts Y C U) (fold : FoldTrue Y C U) (inner : Inner Y C U) (feigned : FoldBlank Y C U)
    (fit : Fit Y C U) (N : ℕ) (key : Key) {α β : Type} (g : Base X β) (t : β) (P : Y.Player C α) {h h' m : ℕ} (calls : P.Calls h h' m)
    (F : α × X.State × β → ℝ≥0∞) (le : ∀ r, F r ≤ 1) :
    mean (lawWith g (ran U N key P) t) (fun r => if r.1.2.2.2 then 1 else F (r.1.1, r.1.2.1, r.2)) ≤
      mean (lawWith g (played C U.1 N key (unrun U P)) t) (fun r => F (r.1.1, r.1.2, r.2)) + .ofReal (Y.price C h' m) := by
  obtain ⟨-, c₁, c₂⟩ := counts _ α N key g P t h h' m calls
  have h₁ := hop fit _ _ _ _ g _ t _ (fun r => if r.1.2.2.2 then 1 else F (r.1.1, r.1.2.1, r.2)) c₂ fun r => by split_ifs; exacts [le_rfl, le _]
  have h₂ := fold _ α N key g P t F le
  have h₃ := inner fit _ _ _ (fun r => F (r.1, r.2.1)) c₁ fun _ => le _
  have h₄ := congrArg (mean · F) (feigned _ α N key g P t)
  simp only [mean_map] at h₄
  rw [ran, lawWith_sample_seq]
  simp only [lawWith_sample_seq]
  refine h₁.trans ((add_le_add_left ((le_of_eq (mean_congr _ fun r _ => ?_)).trans (h₂.trans h₃)) _).trans ?_)
  · by_cases a : r.2.2.Foul <;> simp [a]
  · rw [add_assoc]
    exact add_le_add h₄.le (price_ge fit.least h' m)

theorem step_of (hop : ToolsHop Y C U) (counts : Counts Y C U) (fold : FoldTrue Y C U) (inner : Inner Y C U) (feigned : FoldBlank Y C U)
    (fit : Fit Y C U) (N : ℕ) (ν : Shares → PMF Pair) (key : Key) {α : Type} (P : Y.Player C α) (test : X.Test α) (E : Firm.Hashing) {h h' m : ℕ}
    (calls : P.Calls h h' m) :
    E.Pr (do let r ← closed ν (ran U N key P); pure ((← test r.1 r.2.1.2.1.toCore r.2.1.2.2) ∨ r.2.2.2)) ≤
      E.Pr (do let r ← closed ν (played C U.1 N key (unrun U P)); test r.1 r.2.2.1.toCore r.2.2.2) + Y.price C h' m := by
  have pos : 0 ≤ Y.price C h' m := by unfold price; positivity
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) pos ?_
  rw [E.law_true, E.law_true, ← mean_add_const]
  refine mean_mono _ fun e _ => ?_
  rw [mean_lawWith_seq, mean_lawWith_seq, mean_closed, mean_closed]
  refine le_trans (mean_mono _ fun r _ => ?_) (hosts_of hop counts fold inner feigned fit N key (base ν E) _ P calls
    (fun r => mean (lawWith E.answer (test r.1 r.2.1.2.1.toCore r.2.1.2.2) r.2.2.2.2.2) fun y => ind y.1) fun _ => mean_ind_le_one _ _)
  split_ifs with b
  · exact mean_ind_le_one _ _
  · rw [mean_lawWith_seq]
    exact mean_mono _ fun y _ => by rw [mean_lawWith_pure]; exact ind_mono fun k => k.resolve_right b

end RobustTables.Run
