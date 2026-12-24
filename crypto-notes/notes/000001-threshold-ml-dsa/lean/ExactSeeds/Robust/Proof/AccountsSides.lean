import ExactSeeds.Robust.Proof.AccountsFit
import ExactSeeds.Robust.Proof.AccountsCalls
import ExactSeeds.Robust.Proof.Fronts
import ExactSeeds.SlotRuns.Proof.BoxHop
/-! The game on points as a caller of accounts, against the honest steps and against their simulation. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Acc
open Classical Finset Function Common Engine Setup
open RobustTools (Quad Claim Checks Accounting Veiling Affine Lies veil)
open Shares (Rg Place Wire)
open SlotRuns.Proof (beside)
open scoped ENNReal

variable (X : Setup)
abbrev Tl := X.G.tallies.State
abbrev Both := X.G.Hash ⊕ X.G.accounts.Act
abbrev Both.Ans : Both X → Type := Two Hash.Ans Accounting.Act.Ans
def start : X.Mem × X.St × Tl X := (Mem.start _ _, .start (Held.empty _), .start _)
variable {X} (μ : X.G.Streams)
def outCall (z : X.G.Hash) : Prog (Both X) (Both.Ans X) z.Ans := call (R := Both.Ans X) (Sum.inl z)
/-- The holders, with calls for accounts and answers. -/
def acting : X.G.Side X.ρ (Both X) (Both.Ans X) (X.St × Tl X) :=
  { holders μ outCall with
    proves := fun m j g S x => (·, x) <$> call (R := Both.Ans X) (.inr (.prove j g S (hands μ m x.1 j g S)))
    answers := fun m l y sm x => (·, x) <$> call (R := Both.Ans X) (.inr (.answer y.j sm l (points μ m x.1 y sm))) }
def actFront := Engine.front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) outCall (fun y => pure (X.H y)) X.pk (acting μ)
/-- The chain of an account. -/
def folds (r : ℕ) (g : X.G.Dg) (e : X.G.accounts.Part) : Prog X.G.Hash Hash.Ans (X.G.Dg × X.G.accounts.Coins) :=
  call (R := Hash.Ans) (.fold r g e)
/-- The simulation of accounts over the oracle. -/
abbrev simHost (X : Setup) := under (ro X.G.uniform) (Accounting.ideal (G := X.G.accounts) folds)
abbrev GameSt (X : Setup) := (X.Mem × X.St × Tl X) × X.G.accounts.Log × X.Tb
/-- The game with simulated accounts and their log. -/
def game : (x : X.In) → GameSt X → PMF (In.Ans X x × GameSt X) := under (simHost X) (actFront μ)
def gameStart (X : Setup) : GameSt X := (start X, .start, fun _ => none)
variable {α : Type} (B : X.Caller α)
/-- A program with the holders behind it. -/
def caller : Prog (Both X) (Both.Ans X) (α × X.Mem × X.St × Tl X) := B.serve (actFront μ) (start X)
def ends (r : α × X.Mem × X.St × Tl X) : Ends X.ρ α := (r.1, r.2.2.1.signed, r.2.2.1.given, r.2.2.1.values)

section Acts
variable {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q') → σ' → PMF (R' x × σ'))
  (I : σ → σ' → Prop)
/-- Two programs give one result and keep the hosts related. -/
def Same {β : Type} (p : Prog Q R β) (p' : Prog Q' R' β) : Prop :=
  ∀ s s', I s s' → Pair h h' (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) p s p' s'
variable {h h' I μ} {oracle : (z : X.G.Hash) → Prog Q R z.Ans} {oracle' : (z : X.G.Hash) → Prog Q' R' z.Ans}
variable (oracle oracle') in
theorem same_rules (y x) : Same h h' I ((holders μ oracle).rules y x) ((holders μ oracle').rules y x) := fun s s' e => by
  refine Pair.map ?_
  rw [memory_eq (Q := Q), memory_eq (Q := Q')]
  exact (Pair.quiet _).mono (by rintro ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩; exact ⟨rfl, e⟩)
variable (o : ∀ z, Same h h' I (oracle z) (oracle' z))
include o
theorem same_commits (m j u y x) : Same h h' I ((holders μ oracle).commits m j u y x) ((holders μ oracle').commits m j u y x) :=
  fun _ _ e => .ite (fun _ => .map ((Pair.via (fun z => o (.tally z)) _ e).mono fun _ _ c => ⟨by rw [c.1], c.2⟩)) fun _ => .pure ⟨rfl, e⟩
theorem same_passes (j g E x) : Same h h' I ((holders μ oracle).passes j g E x) ((holders μ oracle').passes j g E x) :=
  fun _ _ e => .map ((Pair.via (fun z => o (.tally z)) _ e).mono fun _ _ c => ⟨by rw [c.1], c.2⟩)
theorem same_prove (S : X.G.accounts.Statement) (hand g) : Same h h' I (Checks.prove S (fun r g e => oracle (.fold r g e)) hand g)
    (Checks.prove S (fun r g e => oracle' (.fold r g e)) hand g) := fun s s' e => by
  refine .ite (fun _ => ?_) fun _ => .pure ⟨rfl, e⟩
  generalize Checks.depth S + 2 = n
  generalize ([] : X.G.accounts.Talk) = t
  induction n generalizing g t s s' with
  | zero => exact .pure ⟨rfl, e⟩
  | succ n ih =>
    refine (o (.fold _ _ _) _ _ e).bind ?_
    rintro ⟨a, s⟩ ⟨_, s'⟩ ⟨rfl, e⟩
    exact .ite (fun _ => .pure ⟨rfl, e⟩) fun _ => ih _ _ _ e _
end Acts

/-! ## The honest steps -/

section Real
variable (w : Masks X) (ω : Veils X)
abbrev closedHost (X : Setup) := beside Env.closed.answer (ro X.G.uniform)
def closedCall (z : X.G.Hash) : Prog (Empty ⊕ X.G.Hash) (Two (fun _ => Unit) Hash.Ans) z.Ans :=
  call (R := Two (fun _ => Unit) Hash.Ans) (Sum.inr z)
def realHost (x : Both X) (T : X.Tb) : PMF (Both.Ans X x × X.Tb) := lawWith (ro X.G.uniform) (Accounting.real folds w ω x) T
theorem closed_call (z : X.G.Hash) : Same (closedHost X) (ro X.G.uniform) (fun s T => s.2 = T) (closedCall z) (call z) := by
  rintro ⟨s, T⟩ _ rfl
  exact .of_images (ro X.G.uniform z T) (fun r => (r.1, s, r.2)) id (lawWith_call ..) ((lawWith_call ..).trans (PMF.map_id _).symm)
    fun _ => ⟨rfl, rfl⟩
theorem closed_real (z : X.G.Hash) : Same (closedHost X) (realHost w ω) (fun s T => s.2 = T) (closedCall z) (outCall z) := fun s T e => by
  have := closed_call z s T e
  rwa [Pair, outCall, lawWith_call (realHost w ω)]
theorem held_tab (m st l) : held (tab μ w ω) m st l = held μ m st l := rfl
theorem commits_tab {Q : Type} {R : Q → Type} (o : (z : X.G.Hash) → Prog Q R z.Ans) (m j u y x) :
    (holders (tab μ w ω) o).commits m j u y x = (holders μ o).commits m j u y x := by
  have e (μ : X.G.Streams) : (holders μ o).commits m j u y x = if x.2.Open u.g j (u.frame y) then (fun r => (r.1, x.1, r.2)) <$>
    (x.2.commitTo u.g j (u.frame y) (u.entry X.A y j (held μ m x.1 j))).via (fun z => o (.tally z)) else pure (none, x) := rfl
  rw [e, e, held_tab]
theorem cells_tab (m l c) : cells ((tab μ w ω).mix (Mem.streams m)) l c = cellsOf μ m w l c := by
  funext x; rcases x with ⟨j, g, i | i⟩ <;> rfl
section Forms
variable {Q : Type} {R : Q → Type} (o : (z : X.G.Hash) → Prog Q R z.Ans)
theorem rules_eq (y x) : (holders μ o).rules y x = (fun r => (r.1, r.2, x.2)) <$> rulesOf X Q R y x.1 := rfl
theorem sends_eq (m j u last x) : (holders μ o).sends m j u last x = pure (u.message X.A X.t j (held μ m x.1 j), x) := rfl
theorem proves_eq (m j g S x) : (holders μ o).proves m j g S x = (·, x) <$> Checks.prove S (fun r g e => o (.fold r g e))
    (fun c => (held μ m x.1 j, Engine.masks j g S c (cells (μ.mix m.streams) j c))) g := rfl
theorem answers_eq (m l y sm x) : (holders μ o).answers m l y sm x = pure (fun c => y.Δ c (held μ m x.1 l, cells (μ.mix m.streams) l c) +
    veil (X.G.ptsK c) ((X.G.slotsK c).a 0) y.j ((μ.mix m.streams).veil y.j sm c) l, x) := rfl
end Forms
theorem real_prove (j g S h) (T : X.Tb) : lawWith (realHost w ω) (call (R := Both.Ans X) (.inr (.prove j g S h))) T =
    lawWith (ro X.G.uniform) (Checks.prove S folds (Accounting.masked w j g S j (h j)) g) T := lawWith_call ..
theorem real_answer (j sm l y) (T : X.Tb) : lawWith (realHost w ω) (call (R := Both.Ans X) (.inr (.answer j sm l y))) T =
    .pure (Veiling.answer (G := X.G.accounts.veils) ω j sm l (y w l), T) := lawWith_call ..
theorem real_eq (φ : (α × X.Mem × X.St × Tl X) × X.Tb → ℝ≥0∞) :
    mean (lawWith (ro X.G.uniform) ((caller μ B).via (Accounting.real folds w ω)) fun _ => none) φ =
      mean (lawWith (under (realHost w ω) (actFront μ)) B (start X, fun _ => none)) fun r => φ ((r.1, r.2.1), r.2.2) := by
  rw [lawWith_via, caller, mean_lawWith_serve]; rfl
theorem twin_real : Twin (closedHost X) (realHost w ω) (fun a b => a.1 = b.1 ∧ a.2.2 = b.2) (fun _ _ => True)
    (holders (tab μ w ω) closedCall) (acting μ) where
  starts _ _ _ _ _ _ _ _ _ _ := trivial
  rules y := by
    rintro x s _ T ⟨rfl, e⟩
    rw [rules_eq, ← rules_eq μ closedCall]
    exact (same_rules (μ := μ) (I := fun s T => s.2 = T) closedCall outCall y x s T e).mono fun _ _ c =>
      ⟨congrArg Prod.fst c.1, congrArg Prod.snd c.1, c.2⟩
  sends m j u last := by
    rintro x s _ T - ⟨rfl, e⟩
    rw [sends_eq, held_tab]
    exact .pure ⟨rfl, rfl, e⟩
  commits m j u y := by
    rintro x s _ T - ⟨rfl, e⟩
    rw [commits_tab]
    exact (same_commits (μ := μ) (closed_real w ω) m j u y x s T e).mono fun _ _ c => ⟨congrArg Prod.fst c.1, congrArg Prod.snd c.1, c.2⟩
  reveals j g root := by
    rintro x s _ T ⟨rfl, e⟩
    exact .pure ⟨rfl, rfl, e⟩
  passes j g E := by
    rintro x s _ T ⟨rfl, e⟩
    exact (same_passes (μ := μ) (closed_real w ω) j g E x s T e).mono fun _ _ c => ⟨congrArg Prod.fst c.1, congrArg Prod.snd c.1, c.2⟩
  proves m j g S := by
    rintro x s _ T - - - ⟨rfl, e⟩
    simp only [proves_eq, held_tab, cells_tab]
    refine Pair.map ?_
    rw [Pair, real_prove, masked_hands]
    exact (same_prove closed_call S _ g s T e).mono fun _ _ c => ⟨c.1, rfl, c.2⟩
  answers m l y sm := by
    rintro x s _ T - - - ⟨rfl, e⟩
    simp only [answers_eq, held_tab, cells_tab]
    refine .of_images (.pure ()) _ _ (PMF.pure_map (fun _ => (_, s)) ()).symm
      ((lawWith_map ..).trans ((congrArg _ (real_answer ..)).trans ((PMF.pure_map ..).trans (PMF.pure_map (fun _ => _) ()).symm))) fun _ => ?_
    exact ⟨answer_points.symm, rfl, e⟩
end Real

theorem real_le (E : Rho → Mat) (F : Ends X.ρ α → ℝ≥0∞) (hF : ∀ y, F y ≤ 1) :
    mean ((World.plain X.H E).env.law (X.G.onPoints X.ρ _ X.cap X.a X.s B)) F ≤ mean (unif X.G.Streams) fun μ =>
      mean ((unif (Masks X × Veils X)).bind fun w => (Env.random X.G.uniform).law ((caller μ B).via (Accounting.real folds w.1 w.2)))
        fun r => F (ends r) := by
  show mean (Env.closed.law (sample (unif X.G.Streams) >>= fun hid => aside X.G.uniform (ends <$> B.serve
    (Engine.front (fun y => call (R := Two (fun _ => Unit) Hash.Ans) (Sum.inl y)) closedCall (fun y => pure (X.H y)) X.pk
      (holders hid closedCall)) (start X)))) F ≤ _
  rw [Env.law_sample_seq, mean_bind, mean_tab]
  refine mean_mono _ fun μ _ => ?_
  rw [mean_bind]
  refine mean_mono _ fun w _ => ?_
  rw [Env.mean_law, Env.mean_law]
  refine (mean_pure _ _).le.trans (le_trans ?_ (Eq.ge (mean_pure _ _)))
  refine (SlotRuns.Proof.Hop.mean_aside _ _ _ _ _).le.trans (le_trans ?_ (real_eq μ B w.1 w.2 _).ge)
  rw [mean_lawWith_map, mean_lawWith_serve]
  have := (twin_real μ w.1 w.2).run (m := (start X).1) (x := (start X).2) (s := ((), fun _ => none)) Seated.start ⟨rfl, rfl⟩ X.pk
    (fun z _ s _ T e => (closed_real w.1 w.2 z s T e.2).mono fun _ _ c => ⟨c.1, e.1, c.2⟩) X.H
    (up := fun y => call (R := Two (fun _ => Unit) Hash.Ans) (Sum.inl y)) (up' := (·.elim)) (·.elim) B
    (fun r => F (ends (r.1, r.2.1))) (fun r => F (ends (r.1, r.2.1))) (fun _ => hF _) fun a b c => by
      rw [ends, ends, c.1, show a.2.1.2 = b.2.1.2 from c.2.2.2.1]
  rwa [one_mul, add_zero] at this

/-! ## The simulation -/

theorem sim_call (z : X.G.Hash) (L : X.G.accounts.Log) (T : X.Tb) :
    lawWith (simHost X) (outCall z) (L, T) = (ro X.G.uniform z T).map fun r => (r.1, L, r.2) := by
  rw [outCall, lawWith_call, simHost, under, Accounting.ideal, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
theorem sim_same (d) (z : X.G.Hash) : Same (simHost X) (ro X.G.uniform) (fun s T => s.1.said = d ∧ s.2 = T) (outCall z) (call z) := by
  rintro ⟨L, T⟩ _ ⟨e, rfl⟩
  exact .of_images (ro X.G.uniform z T) _ id (sim_call z L T) ((lawWith_call ..).trans (PMF.map_id _).symm) fun _ => ⟨rfl, e, rfl⟩
/-- The simulated message of an account. -/
abbrev drawnTalk (S : X.G.accounts.Statement) (g : X.G.Dg) : Prog X.G.Hash Hash.Ans (Option X.G.accounts.Talk) :=
  Checks.talk S folds (fun t => sample (Accounting.drawn S t)) (Checks.depth S + 2) g []
/-- The log after a message, and after an answer. -/
def noteProof {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} (L : G.Log) (j : H) (g : G.Dg) (S : G.Statement) (h : H → G.Hand)
    (t : Option G.Talk) : G.Log :=
  { L with proved := update L.proved j (update (L.proved j) g (some (S, h, t))), foul := L.foul ∨ L.Fouls (.prove j g S h) }
def noteAnswer {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} (L : G.Log) (j : H) (sm : G.Sm) (l : H) (y : G.Masks → H → G.veils.Vals)
    (z : G.veils.Vals) : G.Log :=
  { L with said := L.said.note j sm l z, first := update L.first j (update (L.first j) sm (some y)), foul := L.foul ∨ L.Fouls (.answer j sm l y) }
theorem sim_prove (j g S h) (L : X.G.accounts.Log) (T : X.Tb) : lawWith (simHost X) (call (R := Both.Ans X) (.inr (.prove j g S h))) (L, T) =
    (lawWith (ro X.G.uniform) (drawnTalk S g) T).map fun r => (r.1, noteProof L j g S h r.1, r.2) := by
  rw [lawWith_call, simHost, under, Accounting.ideal, bind_pure_comp, lawWith_map, PMF.map_comp]
  rfl
theorem sim_answer (j sm l y) (L : X.G.accounts.Log) (T : X.Tb) :
    lawWith (simHost X) (call (R := Both.Ans X) (.inr (.answer j sm l y))) (L, T) = (unif X.G.accounts.veils.Vals).map fun u =>
      (L.said.next j sm l (fun i => y 0 i) u, noteAnswer L j sm l y (L.said.next j sm l (fun i => y 0 i) u), T) := by
  rw [lawWith_call, simHost, under, Accounting.ideal, bind_pure_comp, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]
  exact congrArg₂ PMF.map rfl (by congr 1; exact Subsingleton.elim _ _)
theorem twin_sim : Twin (simHost X) (ro X.G.uniform) (fun a b => a.1 = b.1.1 ∧ a.2.1.said = b.1.2 ∧ a.2.2 = b.2) (fun _ _ => True)
    (acting μ) (X.withAccounts (fun z => call z) (holders μ fun z => call z)) where
  starts _ _ _ _ _ _ _ _ _ _ := trivial
  rules y := by
    rintro x s ⟨_, d⟩ T ⟨rfl, e⟩
    have := same_rules (μ := μ) (h := simHost X) (h' := ro X.G.uniform) (I := fun s T => s.1.said = d ∧ s.2 = T) outCall
      (fun z => call z) y x s T e
    rw [← id_map ((acting μ).rules y x)]
    exact .map (this.mono fun _ _ c => ⟨congrArg Prod.fst c.1, congrArg Prod.snd c.1, c.2⟩)
  sends m j u last := by
    rintro x s ⟨_, d⟩ T - ⟨rfl, e⟩
    exact .pure ⟨rfl, rfl, e⟩
  commits m j u y := by
    rintro x s ⟨_, d⟩ T - ⟨rfl, e⟩
    rw [← id_map ((acting μ).commits m j u y x)]
    exact .map ((same_commits (μ := μ) (sim_same d) m j u y x s T e).mono fun _ _ c => ⟨congrArg Prod.fst c.1, congrArg Prod.snd c.1, c.2⟩)
  reveals j g root := by
    rintro x s ⟨_, d⟩ T ⟨rfl, e⟩
    exact .pure ⟨rfl, rfl, e⟩
  passes j g E := by
    rintro x s ⟨_, d⟩ T ⟨rfl, e⟩
    rw [← id_map ((acting μ).passes j g E x)]
    exact .map ((same_passes (μ := μ) (sim_same d) j g E x s T e).mono fun _ _ c => ⟨congrArg Prod.fst c.1, congrArg Prod.snd c.1, c.2⟩)
  proves m j g S := by
    rintro x ⟨L, T⟩ ⟨_, d⟩ _ - - - ⟨rfl, e, rfl⟩
    refine Pair.map (.of_images _ _ (fun r => ((r.1, Log.start), r.2)) (sim_prove ..) (lawWith_map ..) fun _ => ⟨rfl, rfl, e, rfl⟩)
  answers m l y sm := by
    rintro x ⟨L, T⟩ ⟨_, d⟩ _ - - - ⟨rfl, rfl, rfl⟩
    have e : (fun i : X.G.accounts.veils.corrupt => points μ m x.1 y sm 0 i) = fun (i : X.G.accounts.veils.corrupt) c =>
        y.Δ c (m.store i.1, cells m.streams i.1 c) + veil (X.G.ptsK c) ((X.G.slotsK c).a 0) y.j (m.streams.veil y.j sm c) i.1 :=
      funext fun i => points_corrupt i.2
    refine Pair.map (.of_images _ _ _ (sim_answer ..) (PMF.bind_pure_comp _ _) fun u => ?_)
    rw [e]
    exact ⟨rfl, rfl, rfl, rfl⟩
theorem ideal_eq (φ : ((α × X.Mem × X.St × Tl X) × X.G.accounts.Log) × X.Tb → ℝ≥0∞) :
    mean (lawWith (ro X.G.uniform) ((caller μ B).serve (Accounting.ideal folds) .start) fun _ => none) φ =
      mean (lawWith (game μ) B (gameStart X)) fun r => φ (((r.1, r.2.1), r.2.2.1), r.2.2.2) := by
  rw [mean_lawWith_serve, caller, mean_lawWith_serve]; rfl
theorem game_le (F : Ends X.ρ α → ℝ≥0∞) (hF : ∀ y, F y ≤ 1) : mean (lawWith (game μ) B (gameStart X)) (fun r => F (ends (r.1, r.2.1))) ≤
    mean (lawWith (X.first μ) B X.firstStart) fun r => F (r.1, r.2.1.2.1.1.signed, r.2.1.2.1.1.given, r.2.1.2.1.1.values) := by
  have := (twin_sim μ).run (m := (start X).1) (x := (start X).2) (x' := X.partyStart) (s := (.start, fun _ => none)) Seated.start
    ⟨rfl, rfl, rfl⟩ X.pk (fun z _ s x' T e => (sim_same x'.2 z s T e.2).mono fun _ _ c => ⟨c.1, e.1, c.2⟩) X.H
    (up := (·.elim)) (up' := (·.elim)) (·.elim) B (fun r => F (ends (r.1, r.2.1)))
    (fun r => F (r.1, r.2.1.2.1.1.signed, r.2.1.2.1.1.given, r.2.1.2.1.1.values)) (fun _ => hF _) fun a b c => by
      rw [ends, c.1, show a.2.1.2 = b.2.1.2.1 from c.2.2.2.1]
  rwa [one_mul, add_zero] at this
/-- The calls on summaries in the simulation. -/
theorem caller_calls {n : ℕ} (h : B.Calls counted n) : ((caller μ B).serve (Accounting.ideal folds) .start).Calls summing n := by
  have out (z : X.G.Hash) : (outCall z).Calls (Sum.elim summing fun _ => false) (1 * (summing z).toNat) := (Prog.Calls.call _).mono (by simp)
  have a : (caller μ B).Calls (Sum.elim summing fun _ => false) (1 * n) := Prog.Calls.serve (fun x s => front_calls (side := acting μ) out
    (fun _ _ => (quiet_memory ..).map) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => .ite (quiet_code (fun z => out (.tally z)) _).map trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => (quiet_code (fun z => out (.tally z)) _).map) (fun _ _ _ _ _ => .map (.call_zero rfl _))
    (fun _ _ _ _ _ => .map (.call_zero rfl _)) x s) h _
  refine (Prog.Calls.serve (k := 1) (fun x L => ?_) a _).mono (by omega)
  rcases x with z | _ | _
  · exact .map ((Prog.Calls.call _).mono (by simp))
  · exact (quiet_talk _ (fun _ _ _ => .call_zero rfl _) (fun _ => .sample _ _) ..).bind (b := 0) fun _ => trivial
  · exact .sample_bind fun _ => trivial
end ExactSeeds.Robust.Proof.Acc
