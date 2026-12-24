import RobustTables.Proof.Run.ToolsSplit
import RobustTools.Main
import Common.Ladder.Pruned

/-! # The run for `u`: from the true tools to their simulations

All else is a caller of words, and then a caller of tallies. -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {Q β α τ σ : Type} {A : Q → Type}

namespace ToolsProof
variable (g : (z : Q) → β → PMF (A z × β))
section
variable (src : (x : (Y.tallying C).Ask) → τ → PMF (x.Ans × τ))
  (tight : τ → (Y.tallying C).Key → p.Party → (Y.tallying C).Frame → (Y.tallying C).Own → Prop) (strict : Prop)
/-- All but the words, as a host that calls words. -/
def besideWords : (z : (Q ⊕ Y.Extra C) ⊕ Y.Tool C) → (Seats Y C × τ) × Low Y C β →
    Prog (Y.words C).Send (fun _ => (Y.words C).Msg) (Two (Two A Extra.Val) Tool.Reply z × (Seats Y C × τ) × Low Y C β)
  | .inl z, s => (fun r => (r.1, s.1, r.2)) <$> sample (split g z s.2)
  | .inr (.inl c), s => (·, s) <$> call (R := fun _ => (Y.words C).Msg) c
  | .inr (.inr x), s => (fun r => (r.1.1, r.1.2, s.2.1, s.2.2.1, r.2)) <$> sample (lawWith hashRo (Tallying.steps src tight strict x s.1) s.2.2.2)
end
/-- All but the tallies and their hash, as a host that calls tallies. The words are simulated. -/
def besideTallies : (z : (Q ⊕ Y.Extra C) ⊕ Y.Tool C) → β × ChainTab Y × (Y.words C).Log →
    (Y.tallying C).Caller (Two (Two A Extra.Val) Tool.Reply z × β × ChainTab Y × (Y.words C).Log)
  | .inl (.inl z), s => (fun r => (r.1, r.2, s.2)) <$> sample (g z s.1)
  | .inl (.inr (.inl z)), s => (fun r => (r.1, s.1, r.2, s.2.2)) <$> sample (chainRo z s.2.1)
  | .inl (.inr (.inr z)), s => (·, s) <$> call (R := Committing.Act.Ans (Y.tallying C).Blinds) (.hash z)
  | .inr (.inl c), s => (fun r => (r.1, s.1, s.2.1, r.2)) <$> sample (Wording.ideal c s.2.2)
  | .inr (.inr x), s => (·, s) <$> call (R := Committing.Act.Ans (Y.tallying C).Blinds) x
variable (B : Y.Over C Q A α) (t₀ : β)
/-- The true entries on the streams `t`. -/
abbrev trueEntries (t : (Y.tallying C).Table) (x : (Y.tallying C).Ask) (_ : Unit) : PMF (x.Ans × Unit) := .pure (Tallying.real t x, ())
/-- The caller of words. -/
def wordCaller (t : (Y.tallying C).Table) : Prog (Y.words C).Send (fun _ => (Y.words C).Msg) (α × (Seats Y C × Unit) × Low Y C β) :=
  B.serve (besideWords g (trueEntries t) (fun _ _ _ _ _ => True) False) ((.start _, ()), t₀, fun _ => none, fun _ => none)
/-- The caller of tallies. -/
def tallyCaller : (Y.tallying C).Caller (α × β × ChainTab Y × (Y.words C).Log) := B.serve (besideTallies g) (t₀, fun _ => none, .start _)

/-- The true words on the streams `w`. -/
def trueWords (w : (Y.words C).Table) (c : (Y.words C).Send) (_ : Unit) : PMF ((Y.words C).Msg × Unit) := .pure (Wording.real w c, ())
theorem mean_fixed (w : (Y.words C).Table) (x : Prog (Y.words C).Send (fun _ => (Y.words C).Msg) α) (φ : α → ℝ≥0∞) :
    mean (fixed (Wording.real w) x) φ = mean (lawWith (trueWords w) x ()) fun r => φ r.1 := by
  rw [fixed_eq_lawWith, mean_map]; rfl
theorem mean_oracle (x : (Y.tallying C).commits.Code α) (φ : α → ℝ≥0∞) :
    mean ((Y.tallying C).commits.oracle.law x) φ = mean (lawWith hashRo x fun _ => none) fun r => φ r.1 :=
  (Env.mean_law ..).trans (mean_pure _ _)

theorem true_words (w : (Y.words C).Table) (t : (Y.tallying C).Table) (F : α × β → ℝ≥0∞) :
    mean (lawWith g (tooled (trueTools w t) (.start _, ()) B) t₀) F = mean (fixed (Wording.real w) (wordCaller g B t₀ t)) fun r => F (r.1, r.2.2.1) := by
  have := lawWith_abs (h := under (trueWords w) (besideWords g (trueEntries t) (fun _ _ _ _ _ => True) False))
    (h' := under (split g) (passing (trueTools w t))) Prod.fst (fun z s => ?_) B (((.start _, ()), t₀, fun _ => none, fun _ => none), ())
  · rw [tooled_law, ← this, mean_fixed, mean_map, mean_map, wordCaller, mean_lawWith_serve]
  · rcases z with z | c | x <;>
      simp only [besideWords, under, passing, trueTools, trueWords, lawWith_map, lawWith_call, lawWith_sample, lawWith_pure, hash_via, PMF.map_comp,
        PMF.pure_map] <;> rfl

theorem drawn_words (t : (Y.tallying C).Table) (ψ : α → β → (Y.words C).Log → ℝ≥0∞) :
    mean (lawWith Wording.ideal (wordCaller g B t₀ t) (.start _)) (fun r => ψ r.1.1 r.1.2.2.1 r.2) =
      mean (((Y.tallying C).commits.oracle.law ((tallyCaller g B t₀).serve
        (Tallying.steps (trueEntries t) (fun _ _ _ _ _ => True) False) (.start _, ()))).map Prod.fst) fun a => ψ a.1 a.2.1 a.2.2.2 := by
  have := lawWith_abs (h := under (under hashRo (Tallying.steps (trueEntries t) (fun _ _ _ _ _ => True) False)) (besideTallies g))
    (h' := under Wording.ideal (besideWords g (trueEntries t) (fun _ _ _ _ _ => True) False))
    (fun s => ((s.2.1, s.1.1, s.1.2.1, s.2.2), s.1.2.2)) (fun z s => ?_) B ((t₀, fun _ => none, .start _), (.start _, ()), fun _ => none)
  · rw [wordCaller, mean_lawWith_serve, ← this, mean_map, mean_map, mean_oracle, mean_lawWith_serve, tallyCaller, mean_lawWith_serve]
  · rcases z with (z | z | z) | c | x <;>
      simp only [besideWords, besideTallies, under, split, Tallying.steps, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp] <;> rfl

theorem drawn_tallies (ψ : α → β → (Y.words C).Log → (Y.tallying C).Log → ℝ≥0∞) :
    mean ((Y.tallying C).simulated (tallyCaller g B t₀)) (fun r => ψ r.1.1 r.1.2.1 r.1.2.2.2 r.2.2) =
      mean (lawWith (machine g) B (t₀, {})) fun r => ψ r.1 r.2.1 r.2.2.wl r.2.2.tl := by
  have := lawWith_abs (h := machine (Y := Y) (C := C) g) (h' := under (under hashRo
      (Tallying.steps Tallying.ideal (fun L κ j a d => L.Others κ a.P j ∧ (L.goal κ a d).Tight a.rings) True)) (besideTallies g))
    (fun s => ((s.1, s.2.ch, s.2.wl), (s.2.cs, s.2.tl), s.2.hs)) (fun z s => ?_) B (t₀, {})
  · rw [Tallying.simulated, mean_oracle, mean_lawWith_serve, tallyCaller, mean_lawWith_serve]
    exact (congrArg (mean · _) this.symm).trans (mean_map ..)
  · rcases z with (z | z | z) | c | x <;>
      simp only [machine, besideTallies, under, Tallying.steps, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp] <;> rfl

/-- A count of calls passes to the caller of tallies if each answer makes a marked call only for a marked call. -/
theorem count_le {o : (Q ⊕ Y.Extra C) ⊕ Y.Tool C → Bool} {o' : (Y.tallying C).commits.Act (Y.tallying C).Own → Bool} {m : ℕ}
    (h₁ : ∀ z, o' (.hash z) = o (.inl (.inr (.inr z)))) (h₂ : ∀ x, o' x = o (.inr (.inr x))) (h : Law.Calls o B m) :
    (tallyCaller g (prune B) t₀).Calls o' m := by
  have := Prog.Calls.serve (o' := o') (h := besideTallies g) (k := 1) (fun z s => ?_) (prune_calls h) (t₀, fun _ => none, .start _)
  · rwa [one_mul] at this
  · rw [one_mul]
    rcases z with (z | z | z) | c | x
    exacts [(Prog.Calls.sample _ _).map, (Prog.Calls.sample _ _).map, h₁ z ▸ (Prog.Calls.call _).map, (Prog.Calls.sample _ _).map,
      h₂ x ▸ (Prog.Calls.call _).map]

theorem counted {n : Committing.Counts} (h : Counted B n) : n.Bound (tallyCaller g (prune B) t₀) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨count_le g B t₀ ?_ ?_ h₁, count_le g B t₀ ?_ ?_ h₂, count_le g B t₀ ?_ ?_ h₃, count_le g B t₀ ?_ ?_ h₄, count_le g B t₀ ?_ ?_ h₅⟩ <;>
    first | (rintro (_ | _) <;> rfl) | (rintro ((_ | _) | _ | _ | _ | _ | _) <;> rfl)
end ToolsProof
open ToolsProof

theorem toolsHop {U : Sets p.Party p.f} : ToolsHop Y C U := by
  intro fit Q β α A g B t₀ n F cnt le
  obtain ⟨ε, fine⟩ := fit.fine
  have hides : RobustTools.Hides C (holding p.f C) := (RobustTools.allHide p.Party p.f C ((card_le_card fine.sub).trans fine.card.le)
    (by rw [Fintype.card_fin, fine.ok.holders.1]; omega)).1
  have ok : (Y.tallying C).Ok := ⟨hides, fun _ => fit.ok.ring.2.2, False.elim⟩
  have same := Prog.Same.of_alike (prune_alike B)
  set ψ : α → β → (Y.words C).Log → ℝ≥0∞ := fun a t L => if L.foul then 1 else F (a, t)
  have ψle (a t L) : ψ a t L ≤ 1 := by simp only [ψ]; split_ifs; exacts [le_rfl, le _]
  calc _ = mean (tallyStreams (Y.tallying C)) fun t => mean ((wordStreams (Y.words C)).bind fun w => fixed (Wording.real w) (wordCaller g (prune B) t₀ t))
          fun r => F (r.1, r.2.2.1) := by
        simp only [mean_bind]
        rw [mean_comm]
        refine mean_congr _ fun t _ => mean_congr _ fun w _ => ?_
        rw [← true_words, tooled_law, tooled_law, same]
    _ ≤ mean (tallyStreams (Y.tallying C)) fun t => mean (lawWith Wording.ideal (wordCaller g (prune B) t₀ t) (.start _))
          fun r => ψ r.1.1 r.1.2.2.1 r.2 := mean_mono _ fun t _ =>
        (RobustTools.words _ _ (Y.words C) hides _ (wordCaller g (prune B) t₀ t) _ fun _ => le _).trans_eq (add_zero _)
    _ = mean ((Y.tallying C).played (tallyCaller g (prune B) t₀)) fun a => ψ a.1 a.2.1 a.2.2.2 := by
        rw [Tallying.played, mean_bind]
        exact mean_congr _ fun t _ => drawn_words g (prune B) t₀ t ψ
    _ ≤ _ := by
        refine (RobustTools.tallies _ _ (Y.tallying C) ok _ _ n (counted g B t₀ cnt) _ fun _ => ψle ..).trans (add_le_add_left (le_of_eq ?_) _)
        rw [drawn_tallies g (prune B) t₀ fun a t L M => if M.foul then 1 else ψ a t L, same]
        refine mean_congr _ fun r _ => ?_
        by_cases h₁ : r.2.2.wl.foul <;> by_cases h₂ : r.2.2.tl.foul <;> simp [ψ, Tools.Foul, h₁, h₂]

end RobustTables.Run
