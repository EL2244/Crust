import Graupel.Adaptive.Keygen.Proof.NetBack.Plan
import Graupel.Adaptive.Keygen.Proof.Net.Rounds
import Moulin.Proof.Engine.EndCountBuilt
import Moulin.Proof.Engine.EndCountMember
import Common.Ladder.Proof.Merge
/-! # Part (b) on the lattice engine: exact draws in place of the table samplers -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common
open Moulin.Engine (Setup PartyProg Dist Steps)
open Moulin.Engine.End (price)
open Net (Next World Seat Base)
open scoped ENNReal

/-! ## Tools -/
section
variable {α β Q σ : Type} {R : Q → Type}
/-- A coupling with no loss holds in both directions. -/
theorem flip {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p') : Coupled (fun b a => Rel a b) 1 0 p' p := by
  intro G G' one le
  have whole {γ : Type} (q : PMF γ) {φ : γ → ℝ≥0∞} (l : ∀ a, φ a ≤ 1) : mean q φ + mean q (fun a => 1 - φ a) = 1 := by
    rw [← mean_add]; simp only [add_tsub_cancel_of_le (l _), mean_const]
  have rest := c (fun a => 1 - min (G' a) 1) (fun b => 1 - G b) (fun _ => tsub_le_self) fun a b e =>
    tsub_le_tsub_left (le_min (le b a e) (one b)) _
  rw [one_mul, add_zero] at rest ⊢
  refine le_trans ?_ (mean_mono p fun a _ => min_le_left (G' a) 1)
  refine (ENNReal.add_le_add_iff_right (a := mean p' fun b => 1 - G b) ((mean_le_one _ fun _ => tsub_le_self).trans_lt ENNReal.one_lt_top).ne).1 ?_
  exact ((whole p' one).trans (whole p fun _ => min_le_right ..).symm).trans_le (add_le_add_right rest _)
/-- A weight on the state pays for each answer. -/
theorem weighed (H H' : (x : Q) → σ → PMF (R x × σ)) (w : σ → ℝ≥0∞) (I : σ → Prop)
    (keep : ∀ x s, I s → ∀ r ∈ (H x s).support, I r.2) (step : ∀ x s (G : R x × σ → ℝ≥0∞), I s → mean (H x s) (fun r => w r.2 * G r) ≤ w s * mean (H' x s) G) (p : Prog Q R α) (s : σ)
    (i : I s) (G : α × σ → ℝ≥0∞) : mean (lawWith H p s) (fun r => w r.2 * G r) ≤ w s * mean (lawWith H' p s) G := by
  induction p generalizing s with
  | ret a => exact (mean_pure ..).trans_le (le_of_eq (congrArg _ (mean_pure ..).symm))
  | draw q k ih =>
    refine (mean_bind ..).trans_le ((mean_mono _ fun b _ => ih b s i).trans_eq ((mean_mul ..).trans (congrArg _ (mean_bind ..).symm)))
  | ask x k ih =>
    refine (mean_bind ..).trans_le ((mean_mono _ fun r m => ih r.1 r.2 (keep x s i r m)).trans ((step x s _ i).trans_eq (congrArg _ (mean_bind ..).symm)))
end

/-! ## One run -/
/-- The factor for the price x. -/
def grown (x : ℝ≥0∞) : ℝ≥0∞ := if x = ⊤ then ⊤ else .ofReal (Real.exp x.toReal)
theorem grown_mono {x y : ℝ≥0∞} (l : x ≤ y) : grown x ≤ grown y := by
  unfold grown
  split_ifs with a b b
  exacts [le_rfl, (b (top_le_iff.1 (a ▸ l))).elim, le_top, ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (ENNReal.toReal_mono b l))]
theorem one_le_grown (x) : 1 ≤ grown x := by
  unfold grown
  split_ifs
  exacts [le_top, ENNReal.one_le_ofReal.2 (Real.one_le_exp ENNReal.toReal_nonneg)]
theorem grown_add (x y) : grown (x + y) = grown x * grown y := by
  have pos (z) : grown z ≠ 0 := (zero_lt_one.trans_le (one_le_grown z)).ne'
  by_cases a : x = ⊤
  · rw [a, top_add, show grown ⊤ = ⊤ from if_pos rfl, ENNReal.top_mul (pos y)]
  by_cases b : y = ⊤
  · rw [b, add_top, show grown ⊤ = ⊤ from if_pos rfl, ENNReal.mul_top (pos x)]
  unfold grown
  rw [if_neg (ENNReal.add_ne_top.2 ⟨a, b⟩), if_neg a, if_neg b, ENNReal.toReal_add a b, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
variable {G : Setup} {α : Type}
/-- The price of the draws of a program. -/
abbrev toll (p : PartyProg G α) : ℝ≥0∞ := Moulin.Engine.End.cost price p
/-- The price of the draws that are left after a step. -/
def rest : Next G α → ℝ≥0∞ | .inl _ => 0 | .inr y => ⨆ r, toll (y.2 r)
theorem draw_le (l : Dist) (t : List ℕ) (fin : price l ≠ ⊤) (φ : ℤ × List ℕ → ℝ≥0∞) : mean (Net.listing l.built t) φ ≤
    grown (price l) * mean (l.pmf true) fun z => mean (given (Net.listing l.built t) (·.1 = z)) fun y => φ (z, y.2) := by
  have law : (Net.listing l.built t).map Prod.fst = l.pmf false := Net.listing_law ..
  conv_lhs => rw [← Ladder.map_bind_given (Net.listing l.built t) Prod.fst, mean_bind]
  rw [grown, if_neg fin]
  refine le_trans (le_of_eq (mean_congr _ fun z m => mean_congr _ fun y m' => ?_)) (RatioLe.mean_le (p := (Net.listing l.built t).map Prod.fst)
    (fun z => law ▸ Moulin.Engine.End.built.1 l fin z) _)
  rw [← Ladder.given_spec _ Prod.fst m m']
theorem advance_le (p : PartyProg G α) (t : List ℕ) (fin : toll p ≠ ⊤) (φ : Next G α × List ℕ → ℝ≥0∞) :
    mean (Net.advance p t) (fun y => grown (rest y.1) * φ y) ≤ grown (toll p) * mean (advance p t) φ := by
  induction p generalizing t with
  | ret a => exact (mean_pure ..).trans_le (le_of_eq (congrArg _ (mean_pure ..).symm))
  | coin n k ih =>
    have l (i) : toll (k i) ≤ toll (.coin n k) := le_iSup (fun i => toll (k i)) i
    exact (mean_bind ..).trans_le ((mean_mono _ fun i _ => (ih i _ (ne_top_of_le_ne_top fin (l i))).trans
      (mul_le_mul_left (grown_mono (l i)) _)).trans_eq ((mean_mul ..).trans (congrArg _ (mean_bind ..).symm)))
  | ask x k ih =>
    cases x with
    | send m => exact (mean_pure ..).trans_le (le_of_eq (congrArg _ (mean_pure ..).symm))
    | draw l =>
      obtain ⟨f₁, f₂⟩ := ENNReal.add_ne_top.1 (show price l + ⨆ z, toll (k z) ≠ ⊤ from fin)
      have le (z) : toll (k z) ≤ ⨆ z, toll (k z) := le_iSup (fun z => toll (k z)) z
      refine (mean_bind ..).trans_le ((mean_mono _ fun y _ => (ih y.1 y.2 (ne_top_of_le_ne_top f₂ (le _))).trans
        (mul_le_mul_left (grown_mono (le _)) _)).trans ?_)
      rw [mean_mul, show toll (.ask (.draw l) k : PartyProg G α) = price l + ⨆ z, toll (k z) from rfl, add_comm, grown_add, mul_assoc]
      refine mul_le_mul_right ((draw_le l t f₁ _).trans_eq (congrArg _ ?_)) _
      simp only [advance, mean_bind]
theorem rest_le (p : PartyProg G α) (t : List ℕ) : ∀ y ∈ (Net.advance p t).support, rest y.1 ≤ toll p := by
  induction p generalizing t with
  | ret a => exact fun y m => by rw [(PMF.mem_support_pure_iff ..).1 m]; exact le_rfl
  | coin n k ih => exact fun y m => let ⟨i, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (ih i _ y m).trans (le_iSup (fun i => toll (k i)) i)
  | ask x k ih =>
    cases x with
    | send m => exact fun y m => by rw [(PMF.mem_support_pure_iff ..).1 m]; exact le_rfl
    | draw l => exact fun y m => let ⟨z, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m
        (ih z.1 _ y m).trans ((le_iSup (fun z => toll (k z)) z.1).trans le_add_self)
theorem advance_bind {β : Type} (p : PartyProg G α) (f : α → PartyProg G β) (t : List ℕ) : advance (p >>= f) t = (advance p t).bind
    fun y => y.1.elim (fun a => advance (f a) y.2) fun m => .pure (.inr (m.1, fun r => m.2 r >>= f), y.2) := by
  induction p generalizing t with
  | ret a => rw [advance, PMF.pure_bind]; rfl
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i _)).trans (PMF.bind_bind ..).symm
  | ask x k ih =>
    cases x with
    | draw l =>
      refine (congrArg (PMF.bind _) (funext fun z => (congrArg (PMF.bind _) (funext fun y => ih z _)).trans (PMF.bind_bind ..).symm)).trans ?_
      exact (PMF.bind_bind ..).symm
    | send m => rw [advance, PMF.pure_bind]; rfl
theorem advance_quiet {p : PartyProg G α} (q : Moulin.Engine.Quiet p) (t : List ℕ) : ∀ y ∈ (advance p t).support, ∃ a, y.1 = .inl a := by
  induction p generalizing t with
  | ret a => exact fun y m => ⟨a, by rw [(PMF.mem_support_pure_iff ..).1 m]⟩
  | coin n k ih => exact fun y m => let ⟨i, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih i (q i) _ y m
  | ask x k ih =>
    cases x with
    | send m => exact absurd q.1 (by simp)
    | draw l =>
      intro y m
      obtain ⟨z, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      exact ih z (q.2 z) _ y m

/-! ## The network -/
variable {N : ℕ} (w : World N) (j : Seat N) (i : ℕ)
theorem settle_eq (d p) : settle w j i d p = (advance p.run (w.tape j)).map (w.after j i d) := rfl
theorem after_tape (t d y) : World.after { w with tape := update w.tape j t } j i d y = w.after j i d y := by
  simp only [World.after, update_idem]
/-- The code of a run from its first draws on. -/
def entire (s : Moulin.Engine.Crs (Base N)) : Steps (Base N) (Net.Ends N) := do
  (Moulin.Engine.scene (Keygen.Program.rules N N ∅ 0 0) s (Net.task _)).party j (← OptionT.lift (Moulin.Engine.drawn (G := Base N) j))
theorem begin_of {β : Type} {p : PartyProg (Base N) β} (q : Moulin.Engine.Quiet p) (f : β → Steps (Base N) (Net.Ends N)) :
    ((advance p (w.tape j)).bind fun y => y.1.elim (fun x => (settle { w with tape := update w.tape j y.2 } j i [] (f x)).map (some x, ·))
      fun _ => .pure (none, none, w)).map (·.2) = settle w j i [] (OptionT.lift p >>= f) := by
  rw [settle_eq, Moulin.Engine.run_lift_bind, advance_bind, PMF.map_bind, PMF.map_bind]
  refine bind_congr_support _ fun y m => ?_
  obtain ⟨x, e⟩ := advance_quiet q _ y m
  obtain ⟨_, t⟩ := y
  cases e
  simp only [Sum.elim_inl, PMF.map_comp, settle_eq, update_self]
  exact congrArg (PMF.map · _) (funext fun y => after_tape ..)
attribute [local irreducible] advance settle Moulin.Engine.drawn Moulin.Engine.Scene.party in
theorem begin_eq (s) : (begin N s j i w).map (·.2) = settle w j i [] (entire j s) := by
  unfold begin entire
  exact begin_of w j i (Moulin.Engine.Quiet.drawn j) _
theorem entire_le (s) : toll (entire j s).run ≤ Moulin.Engine.End.total price := by
  rw [entire, Moulin.Engine.run_lift_bind]
  exact (Moulin.Engine.End.cost_bind ..).trans (Moulin.Engine.End.counts _ _ _ _)
/-- The price of the draws that a run may still make. -/
def owed (a : Net.Run N) : ℝ≥0∞ := a.wait.elim 0 fun y => ⨆ r, toll (y.2 r).run
variable (n : ℕ) in
/-- The same for all runs of party j, with those that have not started. -/
def debt : ℝ≥0∞ := (n - (w.runs j).length : ℕ) * Moulin.Engine.End.total price + ((w.runs j).map owed).sum
theorem sum_set {l : List (Net.Run N)} {a : Net.Run N} (e : l[i]? = some a) : ∃ x, (l.map owed).sum = x + owed a ∧
    ∀ b, ((l.set i b).map owed).sum = x + owed b := by
  induction l generalizing i with
  | nil => cases e
  | cons u l ih =>
    cases i with
    | zero => cases e; exact ⟨_, (List.sum_cons ..).trans (add_comm ..), fun b => (List.sum_cons ..).trans (add_comm ..)⟩
    | succ i =>
      obtain ⟨x, p, q⟩ := ih i e
      exact ⟨owed u + x, by rw [List.map_cons, List.sum_cons, p, add_assoc], fun b => by
        rw [List.set_cons_succ, List.map_cons, List.sum_cons, q, add_assoc]⟩
variable {w j i} {n : ℕ}
theorem debt_after {a} (e : (w.runs j)[i]? = some a) : ∃ x, debt w j n = x + owed a ∧ ∀ d y,
    debt (w.after j i d y).2 j n = x + rest y.1 ∧ ∀ k, k ≠ j → debt (w.after j i d y).2 k n = debt w k n := by
  obtain ⟨x, p, q⟩ := sum_set i e
  refine ⟨(n - (w.runs j).length : ℕ) * Moulin.Engine.End.total price + x, by rw [debt, p, add_assoc], fun d y => ?_⟩
  obtain ⟨(_ | k) | ⟨m, k⟩, l⟩ := y <;> exact ⟨by simp only [debt, World.after, World.put, update_self, List.length_set, q, add_assoc]; rfl,
    fun k ne => by simp only [debt, World.after, World.put, update_of_ne ne]⟩
end Graupel.Adaptive.Keygen.NetBack
