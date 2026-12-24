import RobustTables.Proof.PassesJoined.Orders
import RobustTables.Proof.Passes.Foul.SwornSums

/-! # Blame with joined accounts and the run on messages: whole runs under fixed functions -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
namespace Ending
open RobustTables.Blame (until_bind coupled_supp idealRun sound_empty)
open RobustTables.Sworn (under_inv)
set_option linter.unusedSectionVars false
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {Z : J.Cheats C} {b : Keys J.Y} {H : Bytes → Out} {next : Books p → Turn p}

/-- A sound end of the ideal run is a sound end of the simulated one. -/
theorem sound_of_tied {σ : Left' Z} {τ : Right' U w g Z b} (h : Tied U w key g Z b none 0 σ τ) {B : Books p} {m}
    (s : Firm.Sound C next H key B τ.1 τ.2.2 m) :
    Firm.Sound C next H key B σ.1.toNet (σ.2.state.1, { toCore := σ.2.state.2.1.toCore }, σ.2.state.2.2) m := by
  have e := h.near.state
  have core : σ.2.state.2.1.toCore = τ.2.2.2.1.toCore := congrArg (·.2.1.toCore) e
  have vault : σ.2.state.2.2 = τ.2.2.2.2 := congrArg (·.2.2) e
  refine ⟨s.blame, ?_, s.joined, ?_, s.listed, fun y hy c => s.clean y hy fun j hj => ?_, s.events⟩
  · simpa only [core] using s.batches
  · simpa only [vault] using s.lists
  · obtain ⟨l, t, d, r, a₁, a₂, a₃, a₄, a₅⟩ := c j hj
    have own := h.own.roots (X.batch (.attempt y.attempt))
    rw [h.held] at own
    exact ⟨l, t, d, r, (congrFun own.1 j).trans a₁, own.2 _ _ a₂, a₃, a₄, own.2 _ _ a₅⟩
/-- A clean attempt of the ideal run is clean in the simulated one. -/
theorem clean_back {σ : Left' Z} {τ : Right' U w g Z b} (h : Tied U w key g Z b none 0 σ τ) {a m} (c : Clean C τ.1 a m) : Clean C σ.1.toNet a m := fun j hj => by
  obtain ⟨l, t, d, r, a₁, a₂, a₃, a₄, a₅⟩ := c j hj
  have own := (h.own.roots (X.batch (.attempt a))).1
  have back := h.own.back.2 (X.batch (.attempt a))
  rw [h.held] at own back
  exact ⟨l, t, d, r, (congrFun own j).symm.trans a₁, back _ _ trivial a₂, a₃, a₄, back _ _ trivial a₅⟩
theorem within_of_tied {σ : Left' Z} {τ : Right' U w g Z b} (h : Tied U w key g Z b none 0 σ τ) {h₀ h' m : ℕ} (c : σ.2.count ≤ (h₀, h', m)) :
    τ.2.1 ≤ (h₀, h' + m, (J.Y.most + 2) * m) := by
  obtain ⟨c₁, c₂, c₃⟩ : σ.2.count.1 ≤ h₀ ∧ σ.2.count.2.1 ≤ h' ∧ σ.2.count.2.2 ≤ m := c
  refine ⟨h.near.hash.trans c₁, h.near.tries.trans (add_le_add c₂ c₃), ?_⟩
  have := h.near.others
  have e : τ.2.1.2.2 ≤ (J.Y.most + 2) * σ.2.count.2.2 := by zify; push_cast at this; linarith
  exact e.trans (Nat.mul_le_mul_left _ c₃)
theorem under_counting (U : Sets p.Party p.f) (Q : ℕ) (key : Key) (g : Fns J C) :
    under (fun x s => fixed (low g) (Firm.host C U.1 Q key x s)) (counting moveFee) = onMove U Q key g := by
  funext x v
  simp only [under, counting, lawWith_map, lawWith_call, PMF.map_comp, onMove]; rfl
theorem fresh_start (b : Keys J.Y) : Fresh (∅ : Set Name) (Sim.start (C := C) b) := fun _ _ => ⟨id, rfl, rfl, rfl, fun _ => rfl⟩

variable (J C U) in
/-- The claims that the last steps read, with the premises. -/
structure Kit (ε : ℝ) (next : Books p → Turn p) : Prop where
  (recorded : Recorded) (counted : Counted) (first : First) (stages : Stages) (walk : Walk)
  (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : J.Room C next)
variable {ε : ℝ} (k : Kit J C U ε next) (hb : b ∈ (J.Y.Γ.start p.N).support) {n h h' m : ℕ} (calls : (Knit.together Z Q next n).Calls h h' m)
include k hb calls
/-- The ends of both runs. -/
theorem ends_coupled : Coupled (fun r r' => r.2.2.Bad ∨ r.1 = r'.1 ∧ ((r.1 = {} ∧ r.2.1.off ⊆ C ∧ ¬ r.2.1.stalled) ∨
      Tied U w key g Z b none 0 r.2 r'.2 ∧ r'.2.2.1 ≤ (h, h' + m, (J.Y.most + 2) * m))) 1 0
    (lawWith (simOrder U w Q key Z g) (coordinator X Q next n) ({ own := Z.start }, .start b))
    (lawWith (idealOrder U w Q key Z g b) (coordinator X Q next n) ({ own := (cheats U w Z (extras g) b).start }, 0, {}, {}, {})) := by
  have stays (x σ) (e : Sim.Bad σ.2) : ∀ r ∈ (simOrder U w Q key Z g x σ).support, r.2.2.Bad :=
    under_inv (P := Sim.Bad) (fun x u e r hr => (k.recorded p X J C U w Q ε key g k.fine k.ok x u r.1 r.2 hr).2.1 e) _ x σ e
  have fresh := (k.stages p X J C U w Q ε key g k.fine k.ok Z ({ own := Z.start }, .start b) ∅ (fresh_start b)).1 (.inr .key) nofun
  have one := (coupled_supp (k.first p X J C U w Q ε key g k.fine k.ok Z b hb _ _ ⟨rfl, rfl⟩)).mono
    (Rel' := fun r r' => r.2.2.Bad ∨ r.1 = r'.1 ∧ ((r.2.1.off ⊆ C ∧ ¬ r.2.1.stalled) ∧ (r.1 ≠ none → Tied U w key g Z b none 0 r.2 r'.2)) ∧ Fresh ∅ r.2.2)
    (fun r r' e => e.1.imp_right fun a => ⟨a.1, a.2, fresh r (by have := e.2.1; rwa [order, lawWith_call] at this)⟩) le_rfl le_rfl
  have both := until_bind (B := fun σ : Left' Z => σ.2.Bad) stays (f := fun k : Option Public => k.elim (pure {}) fun k => session k Q next n {})
    (f' := fun k : Option Public => k.elim (pure {}) fun k => session k Q next n {})
    (R' := fun r r' => r.1 = r'.1 ∧ ((r.1 = {} ∧ r.2.1.off ⊆ C ∧ ¬ r.2.1.stalled) ∨ Tied U w key g Z b none 0 r.2 r'.2)) one (by
      rintro ⟨y, σ⟩ ⟨_, τ⟩ ⟨rfl, ⟨off, tied⟩, f⟩
      cases y with
      | none => exact .pure (.inr ⟨rfl, .inl ⟨rfl, off⟩⟩)
      | some y =>
        exact Coupled.mono (k.walk p X J C U w Q ε key g k.fine k.ok Z b y next n {} k.room σ τ ⟨tied nofun, fun c _ => f c id⟩)
          (fun _ _ e => e.imp_right fun e => ⟨e.1, .inr e.2⟩) le_rfl le_rfl)
  have count : ∀ r ∈ (lawWith (simOrder U w Q key Z g) (coordinator X Q next n) ({ own := Z.start }, .start b)).support, r.2.2.count ≤ (h, h', m) := fun r hr => by
    refine k.counted p X J C U w Q ε key g k.fine k.ok _ _ (fun _ _ _ _ => pure True) h h' m b calls (True, r.2.2) ?_
    refine mem_fixed_bind.2 ⟨((r.1, r.2.1), r.2.2), ?_, mem_fixed_map.2 ⟨True, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩⟩
    rw [Pairs.fixed_serve]
    exact Luck.mem_under.1 hr
  exact (coupled_supp both).mono (fun r r' e => e.1.imp_right fun a => ⟨a.1, a.2.imp_right fun t => ⟨t, within_of_tied t (count r e.2.1)⟩⟩) le_rfl le_rfl

/-- **The two runs under fixed functions,** for the test on soundness. -/
theorem fails_le : mean (fixed g (watchedFrom U w Q key (Knit.together Z Q next n) (Joint.fails C U.1 H key next) b)) (fun r => ind (r.1 ∧ ¬ r.2.Bad)) ≤
    mean (fixed (low g) (idealRun C U.1 Q key H (cheats U w Z (extras g) b) next n)) fun r => ind (r.1 ∧ r.2 ≤ (h, h' + m, (J.Y.most + 2) * m)) := by
  have both := ends_coupled (w := w) (key := key) (g := g) k hb calls
  simp only [watchedFrom, idealRun, Luck.played_eq, fixed_bind, mean_bind, Pairs.fixed_serve, Knit.together, Firm.together, ← bind_pure_comp, Pairs.fixed_lift, Joint.fails]
  have one {Z' α : Type} {V : Z' → Type} (f : (z : Z') → V z) (a : α) (φ : α → ℝ≥0∞) : mean (fixed f (pure a)) φ = φ a := mean_pure _ _
  simp only [one]
  rw [mean_lawWith_serve, mean_lawWith_serve]
  erw [under_counting]
  rw [mean_lawWith_serve]
  refine (both _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨B, N, u⟩ ⟨_, τ⟩ (bad | ⟨rfl, ⟨rfl, off⟩ | ⟨tied, few⟩⟩)
  · exact (mean_le _ fun _ _ => (ind_neg fun e => e.2 bad).le).trans zero_le
  · exact (mean_le _ fun _ _ => (ind_neg fun e => e.1 ⟨sound_empty .., off⟩).le).trans zero_le
  · have e := tied.near.state
    have front : u.state.1 = τ.2.2.1 := congrArg (·.1) e
    have vault : u.state.2.2 = τ.2.2.2.2 := congrArg (·.2.2) e
    dsimp only
    rw [← front, ← vault]
    exact mean_mono _ fun y _ => ind_mono fun f => ⟨fun s => f.1 ⟨sound_of_tied tied s, tied.off⟩, few⟩

omit k hb calls in
variable (U w Q key) in
/-- The run from the keys `b`, with the count at its end. -/
def talliedFrom (A : J.Player C (Books p × J.Net Z.σ)) (b : Keys J.Y) : J.Code C (ℕ × Sim J C) := do
  let r ← A.serve (watch U w Q key) (.start b)
  (·, r.2) <$> lift (lift (fouls C U.1 key (·.toNet) r.1 r.2.state.1 r.2.state.2.2))
/-- The same for the tests on the count. -/
theorem foul_le (i : ℕ) : mean (fixed g (talliedFrom U w Q key (Knit.together Z Q next n) b)) (fun r => ind (i < r.1 ∧ ¬ r.2.Bad)) ≤
    mean (fixed (low g) (idealFoul C U.1 Q key (cheats U w Z (extras g) b) next n)) fun r => ind (i < r.1 ∧ r.2 ≤ (h, h' + m, (J.Y.most + 2) * m)) := by
  have both := ends_coupled (w := w) (key := key) (g := g) k hb calls
  simp only [talliedFrom, idealFoul, Luck.played_eq, fixed_bind, mean_bind, Pairs.fixed_serve, Knit.together, Firm.together, ← bind_pure_comp, Pairs.fixed_lift, fouls]
  have one {Z' α : Type} {V : Z' → Type} (f : (z : Z') → V z) (a : α) (φ : α → ℝ≥0∞) : mean (fixed f (pure a)) φ = φ a := mean_pure _ _
  simp only [one]
  rw [mean_lawWith_serve, mean_lawWith_serve]
  erw [under_counting]
  rw [mean_lawWith_serve]
  refine (both _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨B, N, u⟩ ⟨_, τ⟩ (bad | ⟨rfl, ⟨rfl, -⟩ | ⟨tied, few⟩⟩)
  · exact (mean_le _ fun _ _ => (ind_neg fun e => e.2 bad).le).trans zero_le
  · exact (mean_le _ fun _ _ => (ind_neg fun e => Nat.not_lt_zero _ e.1).le).trans zero_le
  · have e := tied.near.state
    have front : u.state.1 = τ.2.2.1 := congrArg (·.1) e
    have vault : u.state.2.2 = τ.2.2.2.2 := congrArg (·.2.2) e
    dsimp only
    rw [← front, ← vault]
    refine mean_mono _ fun y _ => ind_mono fun f => ⟨f.1.trans_le (List.countP_mono_left fun x _ c => ?_), few⟩
    exact decide_eq_true fun d => of_decide_eq_true c (clean_back tied d)
end Ending

end RobustTables.Passes.Onward
