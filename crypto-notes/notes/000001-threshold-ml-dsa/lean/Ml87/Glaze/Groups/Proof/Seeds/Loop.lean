import Ml87.Glaze.Groups.Proof.Seeds.Hidden
import Ml87.Glaze.Common.Tools.Given
/-! # The dealer's loop -/
noncomputable section
namespace Glaze.Game.Joined.Groups.Sown
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian JointTest Classical Function Seeding
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {C : Finset (Party ρ)} {q : ℕ} {pass : Deal ρ → Prop}

theorem calls_every {ι β : Type} [Fintype ι] {f : ι → Drawing ρ β} {k : ℕ} (h : ∀ i, (f i).Calls (fun _ => true) k) :
    (every f).Calls (fun _ => true) (Fintype.card ι * k) := .map (.each fun _ => h _)
theorem few_copies : ∀ ρ ∈ keys, 1 + ((∑ z ∈ Icc 1 ρ.m, ρ.N.choose z * ρ.windows z) * 2 + ρ.N) ≤ 2 ^ (ρ.N + 2) := by decide +kernel
theorem calls_dealing (row : ρ ∈ keys) : (dealing ρ).Calls (fun _ => true) (2 ^ (ρ.N + 2)) := by
  have one (z : Ora₄ ρ) : (ora z).Calls (fun _ => true) 1 := .call_one z
  refine .sample_bind fun m => .bind_le (b := Fintype.card (Copy ρ) * 2 + ρ.N) (one _) (fun x => ?_) (card_copy (ρ := ρ) ▸ few_copies ρ row)
  exact .bind_le (calls_every (k := 2) fun G => .bind (a := 1) (b := 1) (one _) fun k => one (.copy G k))
    (fun s => .bind (b := 0) (calls_every (k := 1) fun i => one _) fun _ => .pure ..) (by simp)
/-- A chance of winning after the set-up, from the deal, the matrix and the pair keys. It reads `q` points of the table, and the seeds of `C` alone. -/
abbrev Chance (ρ : Row) := Deal ρ → Rho × Mat → (Party ρ → Party ρ → B32) → (Party ρ → SeedList ρ) → Tab (Ora₄.Ans (ρ := ρ)) → ℝ≥0∞
structure Later (C : Finset (Party ρ)) (q : ℕ) (F : Chance ρ) : Prop where
  blind : ∀ d a K s, Blind (2 ^ 256)⁻¹ q (F d a K s)
  sees : ∀ d a K s s', (∀ i ∈ C, s i = s' i) → F d a K s = F d a K s'
variable (F : Chance ρ)
/-- The chance after the loop has ended with `r`. -/
def ending (r : Option (Deal ρ × Expanded ρ)) (T : Tab (Ora₄.Ans (ρ := ρ))) : ℝ≥0∞ :=
  let x := r.getD (⟨0, 0, 0⟩, 0)
  mean (ro Ora₄.law (.matrix x.2.2.2.2.1) T) fun y => F x.1 (x.2.2.2.2.1, y.1) x.2.2.2.2.2 (handed x.2.1) y.2
/-- The chance with `D` deals to go. -/
def looping (pass : Deal ρ → Prop) (D : ℕ) (T : Tab (Ora₄.Ans (ρ := ρ))) : ℝ≥0∞ :=
  mean (lawWith (ro Ora₄.law) (firstSome ((fun r => if pass r.1 then some r else none) <$> dealing ρ) D) T) fun r => ending F r.1 r.2
/-- The chance beside the reduction, for the deal `d`. -/
def made (C : Finset (Party ρ)) (d : Deal ρ) : ℝ≥0∞ :=
  mean (Common.unif (Rest ρ)) fun r => mean (Common.unif Mat) fun A => mean (Common.unif (Names ρ)) fun a =>
    F d (r.1, A) r.2 (handed a.2.1) (written C (r.1, A) (fun i => if i ∈ C then d.heldBy i else ⟨0, 0, 0⟩) a.2.1 a.2.2.2)
variable {F} (row : ρ ∈ keys) (h : Later C q F)
include h
theorem blind_ending (r) : Blind (2 ^ 256)⁻¹ (q + 1) (ending F r) :=
  let x := r.getD (⟨0, 0, 0⟩, 0)
  Blind.read (ν := Ora₄.law) (.matrix x.2.2.2.2.1) fun A : Mat => h.blind x.1 (x.2.2.2.2.1, A) x.2.2.2.2.2 (handed x.2.1)
include row
theorem blind_looping (D : ℕ) : Blind (2 ^ 256)⁻¹ (D * 2 ^ (ρ.N + 2) + (q + 1)) (looping F pass D) :=
  .run (Prog.Calls.firstSome (.map (calls_dealing row)) D).law (blind_ending h)
theorem passed (l : Lacks C) (d : Deal ρ) (c : Coefs ρ) : mean (Common.unif (Rest ρ)) (fun r => mean (Common.unif (Names ρ)) fun a =>
    ending F (some (d, a.2.1, a.2.2.1, c, r)) (table d c r a)) ≤ made F C d + q * (2 ^ 256)⁻¹ := by
  rw [made, ← mean_add_const]
  refine mean_mono _ fun r _ => ?_
  have e (a : Names ρ) : ending F (some (d, a.2.1, a.2.2.1, c, r)) (table d c r a) = mean (Common.unif Mat) fun A =>
      F d (r.1, A) r.2 (handed a.2.1) (update (table d c r a) (.matrix r.1) (some A)) := by
    rw [ending, ro_none _ rfl, mean_map]; rfl
  simp only [e]
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun A _ => ?_
  rw [mean_mix C, ← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  simp only [h.sees _ _ _ _ _ fun i m => handed_mix m a _]
  exact (h.blind ..).near _ _ _ _ (fun _ _ => not_not.1) (near (keys_class row) l A (fun i m => if_pos m) a)
theorem failed (l : Lacks (∅ : Finset (Party ρ))) (D : ℕ) (d : Deal ρ) (c) (r : Rest ρ) :
    mean (Common.unif (Names ρ)) (fun a => looping F pass D (table d c r a)) ≤
      looping F pass D (fun _ => none) + (D * 2 ^ (ρ.N + 2) + (q + 1) : ℕ) * (2 ^ 256)⁻¹ := by
  rw [mean_mix ∅]
  exact mean_le _ fun a _ => (blind_looping row h D).near _ _ _ _ (fun _ _ => not_not.1) fun z => hit l a (by cases z <;> simp [Hidden])
/-- The loop, where one deal passes with the chance `p = 1/R`. -/
theorem loop_le (l : Lacks C) (l' : Lacks (∅ : Finset (Party ρ))) {R : ℝ≥0∞} (rate : (deal ρ).toOuterMeasure {d | pass d} * R = 1)
    (D₀ D : ℕ) (le : D ≤ D₀) : looping F pass D (fun _ => none) ≤ mean (given (deal ρ) pass) (made F C) +
      (R * (q + D₀ * 2 ^ (ρ.N + 2) : ℕ) * (2 ^ 256)⁻¹ + (deal ρ).toOuterMeasure {d | ¬ pass d} ^ D) := by
  induction D with
  | zero => exact ((blind_looping row h 0).one _).trans (by rw [pow_zero, ← add_assoc]; exact le_add_self)
  | succ D ih =>
    set G := mean (given (deal ρ) pass) (made F C) with hG
    set p := (deal ρ).toOuterMeasure {d | pass d} with hp
    set p' := (deal ρ).toOuterMeasure {d | ¬ pass d} with hp'
    set e : ℝ≥0∞ := (q + D₀ * 2 ^ (ρ.N + 2) : ℕ) * (2 ^ 256)⁻¹ with he
    have sum : p + p' = 1 := by rw [hp, hp', ← mean_ind, ← mean_ind, mean_ind_add_not]
    have pos : 1 ≤ 2 ^ (ρ.N + 2) := Nat.one_le_two_pow
    have e₁ : (q : ℝ≥0∞) * (2 ^ 256)⁻¹ ≤ e := by rw [he]; gcongr; omega
    have e₂ : ((D * 2 ^ (ρ.N + 2) + (q + 1) : ℕ) : ℝ≥0∞) * (2 ^ 256)⁻¹ ≤ e := by
      have := Nat.mul_le_mul le (le_refl (2 ^ (ρ.N + 2)))
      rw [Nat.succ_mul] at this
      exact mul_le_mul_left (Nat.cast_le.2 (by omega)) _
    have step : looping F pass (D + 1) (fun _ => none) ≤ mean (deal ρ) fun d =>
        (if pass d then made F C d else 0) + e + ind (¬ pass d) * (G + (R * e + p' ^ D)) := by
      rw [looping, firstSome_succ, mean_lawWith_seq, mean_lawWith_map, mean_dealing, mean_deal]
      refine mean_mono _ fun y _ => ?_
      by_cases c : pass (built y)
      · simp only [if_pos c, Option.elim_some, mean_lawWith_pure]
        exact ((passed row h l _ _).trans (by gcongr)).trans le_self_add
      · simp only [if_neg c, Option.elim_none, ind_pos c, one_mul, zero_add]
        refine mean_le _ fun r _ => (failed row h l' D _ _ r).trans ?_
        rw [add_comm e, ← mul_assoc]
        exact add_le_add (ih (Nat.le_of_succ_le le)) e₂
    refine step.trans (le_of_eq ?_)
    rw [mean_add, mean_add_const, ← mul_mean_given, mean_mul_const, mean_ind, ← hG, ← hp, ← hp', mul_assoc R, ← he]
    calc p * G + e + p' * (G + (R * e + p' ^ D)) = (p + p') * G + ((p * R) * e + p' * (R * e) + p' ^ (D + 1)) := by rw [rate]; ring
      _ = (p + p') * G + ((p + p') * (R * e) + p' ^ (D + 1)) := by ring
      _ = _ := by rw [sum, one_mul, one_mul]

end Glaze.Game.Joined.Groups.Sown
