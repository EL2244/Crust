import RobustTables.Proof.Passes.Foul.SwornSums
import RobustTables.Proof.Passes.Foul.SwornBack

/-! # Few attempts that are not clean, with accounts as messages: whole runs -/
noncomputable section
namespace RobustTables.Passes
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting)
open RobustTables.Sworn
open RobustTables.Blame
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Fouling
open Luck (mixed lazy_le_of_fixed lazy_le_mixed cellLaw)
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {Z : Y.Cheats C} {b : Keys Y} {next : Books p → Turn p}
variable (C' Q key) in
/-- The run from the keys `b`, with the count at its end. -/
def talliedFrom (A : Y.Player C (Books p × Y.Net Z.σ)) (b : Keys Y) : Y.Code C (ℕ × Sim Y C) := do
  let r ← A.serve (watch C' Q key) (.start b)
  (·, r.2) <$> lift (fouls C C' key (·.toNet) r.1 r.2.state.1 r.2.state.2.2)
variable (C' Q key) in
def tallied (A : Y.Player C (Books p × Y.Net Z.σ)) : Y.Code C (ℕ × Sim Y C) := do talliedFrom C' Q key A (← sample (Y.Γ.start p.N))
theorem watched_eq (A : Y.Player C (Books p × Y.Net Z.σ)) (i : ℕ) :
    Blame.watched C' Q key A (exceeds C C' key i (·.toNet)) = (fun r => (i < r.1, r.2)) <$> tallied C' Q key A := by
  simp only [Blame.watched, watchedFrom, tallied, talliedFrom, exceeds_eq, lift, via_map, _root_.map_bind, Functor.map_map]
/-- A clean attempt of the ideal run is clean in the simulated one. -/
theorem clean_back {σ : Left' Z} {τ : Right' C' g Z b} (h : Tied C' key g Z b none 0 σ τ) (k : Backing.Both' C' g Z b τ.1) {a m} (c : Clean C τ.1 a m) :
    Clean C σ.1.toNet a m := fun j hj => by
  obtain ⟨l, t, d, r, a₁, a₂, a₃, a₄, a₅⟩ := c j hj
  have own := (h.own.roots (X.batch (.attempt a))).1
  have back := k.2.2 (X.batch (.attempt a))
  rw [h.held] at own back
  exact ⟨l, t, d, r, (congrFun own j).symm.trans a₁, back _ _ trivial a₂, a₃, a₄, back _ _ trivial a₅⟩

/-- **The two runs under fixed functions.** -/
theorem fixed_le (recorded : Recorded) (counted : Blame.Counted) (first : Blame.First) (walk : Blame.Walk) {ε : ℝ} (fine : X.Fine C C' ε) (ok : Y.Ok C)
    (hb : b ∈ (Y.Γ.start p.N).support) {n h h' m : ℕ} (calls : (Ledger.together Z Q next n).Calls h h' m) (i : ℕ) :
    mean (fixed g (talliedFrom C' Q key (Ledger.together Z Q next n) b)) (fun r => ind (i < r.1 ∧ ¬ r.2.Bad)) ≤
      mean (fixed (low g) (idealFoul C C' Q key (cheats C' Z (extras g) b) next n)) fun r => ind (i < r.1 ∧ r.2 ≤ (h, h' + m, (Y.most + 2) * m)) := by
  have stays (x σ) (e : Sim.Bad σ.2) : ∀ r ∈ (simOrder C' Q key Z g x σ).support, r.2.2.Bad :=
    under_inv (P := Sim.Bad) (fun x u e r hr => (recorded p X Y C C' Q ε key g fine ok x u r.1 r.2 hr).2.1 e) _ x σ e
  have both := until_bind (B := fun σ : Left' Z => σ.2.Bad) stays (f := fun k : Option Public => k.elim (pure {}) fun k => session k Q next n {})
    (f' := fun k : Option Public => k.elim (pure {}) fun k => session k Q next n {})
    (R' := fun r r' => r.1 = r'.1 ∧ (r.1 = {} ∨ Tied C' key g Z b none 0 r.2 r'.2))
    (first p X Y C C' Q ε key g fine ok Z b hb _ _ ⟨rfl, rfl⟩) (by
      rintro ⟨k, σ⟩ ⟨_, τ⟩ ⟨rfl, off, tied⟩
      cases k with
      | none => exact .pure (.inr ⟨rfl, .inl rfl⟩)
      | some k =>
        exact Coupled.mono (walk p X Y C C' Q ε key g fine ok Z b k next n {} σ τ (tied nofun))
          (fun _ _ e => e.imp_right fun e => ⟨e.1, .inr e.2⟩) le_rfl le_rfl)
  have count : ∀ r ∈ (lawWith (simOrder C' Q key Z g) (coordinator X Q next n) ({ own := Z.start }, .start b)).support, r.2.2.count ≤ (h, h', m) := fun r hr => by
    refine counted p X Y C C' Q ε key g fine ok _ _ (fun _ _ _ _ => pure True) h h' m b calls (True, r.2.2) ?_
    refine mem_fixed_bind.2 ⟨((r.1, r.2.1), r.2.2), ?_, mem_fixed_map.2 ⟨True, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩⟩
    rw [Pairs.fixed_serve]
    exact Luck.mem_under.1 hr
  simp only [talliedFrom, idealFoul, Luck.played_eq, fixed_bind, mean_bind, Pairs.fixed_serve, Ledger.together, Firm.together, ← bind_pure_comp, fixed_lift, fouls]
  have one {Z' α : Type} {V : Z' → Type} (f : (z : Z') → V z) (a : α) (φ : α → ℝ≥0∞) : mean (fixed f (pure a)) φ = φ a := mean_pure _ _
  simp only [one]
  rw [mean_lawWith_serve, mean_lawWith_serve, under_counting, mean_lawWith_serve]
  refine ((coupled_supp both) _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨B, N, u⟩ ⟨_, τ⟩ ⟨bad | ⟨rfl, rfl | tied⟩, hr, hr'⟩
  · exact (mean_le _ fun _ _ => (ind_neg fun e => e.2 bad).le).trans zero_le
  · exact (mean_le _ fun _ _ => (ind_neg fun e => Nat.not_lt_zero _ e.1).le).trans zero_le
  · have e := tied.near.state
    have front : u.state.1 = τ.2.2.1 := congrArg (·.1) e
    have vault : u.state.2.2 = τ.2.2.2.2 := congrArg (·.2.2) e
    have back := Backing.both_end (coordinator X Q next n) _ _ hr'
    dsimp only
    rw [← front, ← vault]
    refine mean_mono _ fun y _ => ind_mono fun f => ⟨f.1.trans_le (List.countP_mono_left fun x _ k => ?_), within_of_tied tied (count _ hr)⟩
    exact decide_eq_true fun c => of_decide_eq_true k (clean_back tied back c)

/-- The tests that hold with no bad event, summed. -/
theorem sum_le (budget : FoulBudget) (recorded : Recorded) (counted : Blame.Counted) (first : Blame.First) (walk : Blame.Walk) {ε ρ : ℝ} {β : ℕ} (H : Bytes → Out)
    (ν : Shares → PMF Pair) {n h h' m : ℕ} (fine : X.Fine C C' ε) (ok : Y.Ok C) (calls : (Ledger.together Z Q next n).Calls h h' m) (h1 : X.luck ε < 1) (hρ : 0 ≤ ρ)
    (rule : X.Audits next β ρ) (L : ℕ) :
    ∑ i ∈ range L, mean (Sworn.drawn (fun z => pure (H z), ν) (Blame.watched C' Q key (Ledger.together Z Q next n) (exceeds C C' key i (·.toNet)))) (fun r => ind (r.1 ∧ ¬ r.2.Bad)) ≤
      .ofReal (p.f * (ρ + β * X.luck ε) / (1 - X.luck ε) + (L * X.slip ε (h' + m : ℕ) ((Y.most + 2) * m) + (Q - L : ℕ) * levy ε (h' + m) ((Y.most + 2) * m))) := by
  simp only [watched_eq, Sworn.drawn, Luck.lazy_map, mean_map]
  rw [← mean_sum]
  refine lazy_le_mixed _ (·.isRight) _ _ fun g => ?_
  rw [tallied, mean_lawWith_sample_seq]
  refine mean_le _ fun b hb => ?_
  rw [← mean_map (f := Prod.fst) (g := fun r : ℕ × Sim Y C => ∑ i ∈ range L, ind (i < r.1 ∧ ¬ r.2.Bad)), mixed_planted]
  refine le_trans ?_ (budget p X C C' (cheats C' Z (extras g) b) Q L ε ρ β H ν key next n h (h' + m) ((Y.most + 2) * m) fine h1 hρ rule)
  have laws : (fun z => laws Y C (fun z => pure (H z), ν) (.inl z)) = cellLaw H ν := by
    funext z; rcases z with ((z | z) | z) | z <;> rfl
  rw [laws]
  refine lazy_le_of_fixed _ _ _ _ _ fun a => ?_
  rw [fixed_planted, mean_sum]
  refine (sum_le_sum fun i _ => fixed_le (g := joint a g) recorded counted first walk fine ok hb calls i).trans ?_
  rw [← mean_sum]
  exact mean_mono _ fun r _ => sum_tests ..
end Fouling

end RobustTables.Passes
