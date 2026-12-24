import ExactSeeds.Robust.Proof.BoxTwins
import ExactSeeds.Robust.Proof.BoxCalls
/-! The hop from hidden words and blinds to drawn messages and entries, from the claims on words and on tallies. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Box
open Classical Finset Function Common Engine Setup
open RobustTools (Wording Tallying Committing)
open SlotRuns.Proof (beside)
open scoped ENNReal

section Callers
variable {A B C σ τ υ α : Type} {RA : A → Type} {RB : B → Type} {RC : C → Type} (h : (x : A) → σ → PMF (RA x × σ))
  (k : (x : B) → τ → PMF (RB x × τ)) (l : (x : C) → υ → PMF (RC x × υ))
/-- The host that passes the calls of the first family on, and answers the others itself. -/
def toFirst : (x : (A ⊕ B) ⊕ C) → τ × υ → Prog A RA (Two (Two RA RB) RC x × τ × υ)
  | .inl (.inl a), s => (·, s) <$> call a
  | .inl (.inr b), s => sample ((k b s.1).map fun r => (r.1, r.2, s.2))
  | .inr c, s => sample ((l c s.2).map fun r => (r.1, s.1, r.2))
/-- The same for the second family. -/
def toSecond : (x : (A ⊕ B) ⊕ C) → σ × υ → Prog B RB (Two (Two RA RB) RC x × σ × υ)
  | .inl (.inl a), s => sample ((h a s.1).map fun r => (r.1, r.2, s.2))
  | .inl (.inr b), s => (·, s) <$> call b
  | .inr c, s => sample ((l c s.2).map fun r => (r.1, s.1, r.2))
variable (p : Prog ((A ⊕ B) ⊕ C) (Two (Two RA RB) RC) α) (s : σ) (t : τ) (u : υ) (φ : α → σ → τ → ℝ≥0∞)
theorem mean_toFirst : mean (lawWith h (p.serve (toFirst k l) (t, u)) s) (fun r => φ r.1.1 r.2 r.1.2.1) =
    mean (lawWith (beside (beside h k) l) p ((s, t), u)) fun r => φ r.1 r.2.1.1 r.2.1.2 := by
  rw [mean_lawWith_serve, ← lawWith_abs (h := under h (toFirst k l)) (fun x => ((x.2, x.1.1), x.1.2)) ?_ p ((t, u), s), mean_map]
  rintro ((a | b) | c) ⟨⟨t, u⟩, s⟩ <;>
    simp only [under, toFirst, beside, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp] <;> rfl
theorem mean_toSecond : mean (lawWith k (p.serve (toSecond h l) (s, u)) t) (fun r => φ r.1.1 r.1.2.1 r.2) =
    mean (lawWith (beside (beside h k) l) p ((s, t), u)) fun r => φ r.1 r.2.1.1 r.2.1.2 := by
  rw [mean_lawWith_serve, ← lawWith_abs (h := under k (toSecond h l)) (fun x => ((x.1.1, x.2), x.1.2)) ?_ p ((s, u), t), mean_map]
  rintro ((a | b) | c) ⟨⟨s, u⟩, t⟩ <;>
    simp only [under, toSecond, beside, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp] <;> rfl
theorem calls_toSecond {o : B → Bool} {o' : (A ⊕ B) ⊕ C → Bool} (e : ∀ b, o' (.inl (.inr b)) = o b) {n : ℕ} (c : p.Calls o' n) (x) :
    (p.serve (toSecond h l) x).Calls o n := by
  refine ((c.serve (k := 1) fun y s => ?_) x).mono (by omega)
  rcases y with (a | b) | c
  · exact .sample _ _
  · exact .map ((Prog.Calls.call b).mono (by rw [e, one_mul]))
  · exact .sample _ _
theorem unif_inst (i i' : Fintype α) (n n' : Nonempty α) : @unif α i n = @unif α i' n' := by cases Subsingleton.elim i i'; rfl
end Callers

section Hops
variable (X : Setup) (μ : X.G.Streams) {α : Type} (B : X.Caller α) (F : Ends X.ρ α → ℝ≥0∞) (hF : ∀ y, F y ≤ 1)
/-- A run of the parties over a host of words and a host of tallies. -/
def hosted {σ τ : Type} (h : (c : X.words.Send) → σ → PMF (X.words.Msg × σ)) (k : (y : X.Act) → τ → PMF (Act.Ans X y × τ)) (s : σ) (t : τ) :
    PMF (Ends X.ρ α × (σ × τ) × X.Tb) := lawWith (X.splitHost h k) (X.served μ B) ((s, t), fun _ => none)
/-- The first states of the hosts of tallies. -/
def trueStart : (X.G.tallies.State × Unit) × X.Tt := ((.start _, ()), fun _ => none)
def drawnStart : (X.G.tallies.State × X.entering.Log) × X.Tt := ((.start _, .start), fun _ => none)
theorem First.same {a b} (e : First X a b) : a.1.1 = b.1.1 := by cases e; rfl
theorem Second.same {a b} (e : Second X a b) : a.1.1 = b.1.1 ∧ (a.2.1.1, a.2.1.2.1.2) = b.2.1 := by cases e; exact ⟨rfl, rfl⟩
theorem merge_none : X.merge (fun _ => none) (fun _ => none) = fun _ => none := funext fun z => by cases z <;> rfl
theorem first_start : First X (X.partyStart.1, fun _ => none) (X.partyStart.1, ((), trueStart X), fun _ => none) := by
  have := First.mk (X := X) X.partyStart.1.1 (.start _) (.start _) (.start _) (fun _ => none) (fun _ => none) rfl
  rwa [merge_none] at this
theorem second_start : Second X (X.partyStart.1, (.start _, drawnStart X), fun _ => none) (X.partyStart.1, (.start _, .start), fun _ => none) := by
  have := Second.mk (X := X) X.partyStart.1.1 (.start _) (.start _) (.start _) .start (fun _ => none) (fun _ => none)
  rwa [merge_none] at this
include hF
theorem first_le (w v) : mean (lawWith (X.first (X.tab μ w v)) B X.firstStart)
      (fun r => F (r.1, r.2.1.2.1.1.signed, r.2.1.2.1.1.given, r.2.1.2.1.1.values)) ≤
    mean (hosted X μ B (X.trueWords w) (X.trueTallies v) () (trueStart X)) fun r => F r.1 := by
  have c := (first_twin μ w v).run (m := Mem.start _ _) .start (x := X.partyStart) (s := fun _ => none) (x' := X.partyStart)
    (s' := (((), trueStart X), fun _ => none)) ⟨rfl, first_start X⟩ X.pk (passes_beside (first_oracle w v)) X.H
    (Q₀ := Empty) (R₀ := fun _ => Unit) (up := (·.elim)) (up' := (·.elim)) (·.elim) B
  rw [hosted, served, mean_lawWith_map, mean_lawWith_serve]
  refine (c _ (fun r => F (r.1, r.2.1.2.1.1.signed, r.2.1.2.1.1.given, r.2.1.2.1.1.values)) (fun _ => hF _)
    fun r r' e => ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
  rw [e.1, show r.2.1.2.1.1 = r'.2.1.2.1.1 from e.2.2.2.2.same]
theorem le_mid : mean (hosted X μ B Wording.ideal X.drawnTallies (.start _) (drawnStart X))
      (fun r => if r.2.1.2.1.2.foul then 1 else if r.2.1.1.foul then 1 else F r.1) ≤
    mean (lawWith (X.mid μ) B X.leftStart) fun r =>
      if r.2.2.1.foul then 1 else F (r.1, r.2.1.2.1.1.signed, r.2.1.2.1.1.given, r.2.1.2.1.1.values) := by
  have c := (second_twin μ).run (m := Mem.start _ _) .start (x := X.partyStart) (s := ((.start _, drawnStart X), fun _ => none))
    (x' := X.partyStart) (s' := ((.start _, .start), fun _ => none)) ⟨rfl, second_start X⟩ X.pk (passes_beside second_oracle) X.H
    (Q₀ := Empty) (R₀ := fun _ => Unit) (up := (·.elim)) (up' := (·.elim)) (·.elim) B
  rw [hosted, served, mean_lawWith_map, mean_lawWith_serve]
  refine (c _ (fun r => if BoxLog.foul r.2.2.1 then 1 else F (r.1, r.2.1.2.1.1.signed, r.2.1.2.1.1.given, r.2.1.2.1.1.values))
    (fun _ => ?_) fun r r' e => ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
  · split_ifs
    exacts [le_rfl, le_rfl, hF _]
  · obtain ⟨e₁, -, -, -, e₂⟩ := e
    obtain ⟨e₂, e₃⟩ := e₂.same
    dsimp only at e₂ e₃ ⊢
    rw [← e₁, ← e₂, ← e₃]
    simp only [BoxLog.foul]
    split_ifs <;> simp_all
theorem words_le (words : RobustTools.Words) (v) :
    mean (unif X.words.Table) (fun w => mean (hosted X μ B (X.trueWords w) (X.trueTallies v) () (trueStart X)) fun r => F r.1) ≤
      mean (hosted X μ B Wording.ideal (X.trueTallies v) (.start _) (trueStart X)) fun r => if r.2.1.1.foul then 1 else F r.1 := by
  have c := words _ _ X.words (hides X) _
    (Prod.fst <$> (X.served μ B).serve (toFirst (X.trueTallies v) (ro X.G.uniform)) (trueStart X, fun _ => none)) F hF
  rw [add_zero, mean_bind, mean_lawWith_map] at c
  refine le_of_eq_of_le (congrArg₂ mean (unif_inst ..) (funext fun w => ?_)) (c.trans_eq (mean_toFirst Wording.ideal
    (X.trueTallies v) (ro X.G.uniform) (X.served μ B) (.start _) (trueStart X) (fun _ => none) fun a L _ => if L.foul then 1 else F a))
  rw [fixed_eq_lawWith, mean_map]
  exact ((mean_lawWith_map (X.trueWords w) ..).trans (mean_toFirst (X.trueWords w) (X.trueTallies v) (ro X.G.uniform)
    (X.served μ B) () (trueStart X) (fun _ => none) fun a _ _ => F a)).symm
end Hops

theorem tallies_le (tallies : RobustTools.Tallies) (X : Setup) (E : Rho → Mat) (μ : X.G.Streams) {α : Type}
    (B : X.G.Caller X.ρ (.plain X.H E) α) (n : Counts) (hn : n.Bound B) (F : Ends X.ρ α → ℝ≥0∞) (hF : ∀ y, F y ≤ 1) :
    mean (unif X.entering.Table) (fun v =>
      mean (hosted X μ B Wording.ideal (X.trueTallies v) (.start _) (trueStart X)) fun r => if r.2.1.1.foul then 1 else F r.1) ≤
    mean (hosted X μ B Wording.ideal X.drawnTallies (.start _) (drawnStart X))
      (fun r => if r.2.1.2.1.2.foul then 1 else if r.2.1.1.foul then 1 else F r.1) +
      X.G.tallies.bound ⟨n.leaves, n.tops, n.steps, n.roots, n.lists⟩ := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := served_calls X E μ B n hn
  have c := tallies _ _ X.entering (entering_ok X) _
    ((X.served μ B).serve (toSecond (Wording.ideal (G := X.words)) (ro X.G.uniform)) (.start _, fun _ => none))
    ⟨n.leaves, n.tops, n.steps, n.roots, n.lists⟩
    (by
      refine ⟨calls_toSecond _ _ _ ?_ c₁ _, calls_toSecond _ _ _ ?_ c₂ _, calls_toSecond _ _ _ ?_ c₃ _, calls_toSecond _ _ _ ?_ c₄ _,
        calls_toSecond _ _ _ ?_ c₅ _⟩ <;> rintro ((_ | _) | _ | _ | _ | _ | _) <;> rfl)
    (fun r => if r.2.1.foul then 1 else F r.1) fun _ => by split; exacts [le_rfl, hF _]
  rw [Tallying.played, Tallying.simulated, mean_bind, Env.mean_law] at c
  refine le_of_eq_of_le (congrArg₂ mean (unif_inst ..) (funext fun v => ?_)) (c.trans_eq (congrArg (· + _) ?_))
  · rw [mean_map, Env.mean_law]
    refine Eq.symm ((mean_pure _ _).trans ((mean_lawWith_serve ..).trans ?_))
    exact mean_toSecond Wording.ideal (X.trueTallies v) (ro X.G.uniform) (X.served μ B) (.start _) (trueStart X) (fun _ => none)
      fun a L _ => if L.foul then 1 else F a
  · refine (mean_pure _ _).trans ((mean_lawWith_serve ..).trans ?_)
    exact mean_toSecond Wording.ideal X.drawnTallies (ro X.G.uniform) (X.served μ B) (.start _) (drawnStart X) (fun _ => none)
      fun a L t => if t.1.2.foul then 1 else if L.foul then 1 else F a

theorem hopBox (words : RobustTools.Words) (tallies : RobustTools.Tallies) : HopBox := fun X E α B n hn F hF => by
  rw [mean_tab, ← mean_add_const]
  refine mean_mono _ fun μ _ => ?_
  refine le_trans (mean_mono _ fun v _ => (mean_mono _ fun w _ => first_le X μ B F hF w v).trans (words_le X μ B F hF words v)) ?_
  exact (tallies_le tallies X E μ B n hn F hF).trans (add_le_add (le_mid X μ B F hF) le_rfl)
end ExactSeeds.Robust.Proof.Box
