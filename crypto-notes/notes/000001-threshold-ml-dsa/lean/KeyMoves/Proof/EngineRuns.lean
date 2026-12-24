import KeyMoves.Proof.EngineRunsNormal
import MoulinTables.Proof.Engine.Whole

/-! # From the functionality to ideal batches, for any caller and any last test -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame MoulinTables.Run.Over MoulinTables.Run.Late
open MoulinTables.Run.Kernel MoulinTables.Run.Unread
open scoped ENNReal
attribute [local instance] exactDraws

/-- A bound under each fixed function holds under random oracles, from any table. -/
theorem lift_at {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (x x' : Prog Z V Prop) (T : Common.Tab V)
    (h : ∀ o, fixed o x True ≤ fixed o x' True) : lazy ν x T True ≤ lazy ν x' T True := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  simp only [← Whole.avg_true, lazy_eq_integral] at h ⊢
  exact MeasureTheory.lintegral_mono fun o => h _

namespace Team
variable (t : Team) (Q : ℕ) (key : KeyOnly.Key) (g : Bytes → Out) {α : Type} (P : t.F.RunPlayer t.C t.C' α) (φ : α → List Bytes → Prop)
theorem onFunc_left (υ) : t.onFunc Q key false υ = Over.host (left Q t.X key υ) := by
  funext c s
  rcases c with z | x
  · simp only [onFunc, host, Over.host, serve_map, Frame.hashed, serve_call, Normal.runsCode, Functor.map_map]
  · have : t.host Q key (t.F.runPorts t.C t.C') false υ (.inr x) s.1 = turnBy Q (t.F.runPorts t.C t.C') key υ x s.1 := by cases x <;> rfl
    rw [onFunc, this]; rfl
/-- A whole run beside a host, with the last test. -/
def ending {σ : Type} (k : (x : Move' t.F t.C t.C') → σ → O t.F t.C t.C' (x.Reply ℕ (Adv.Ans _) × σ)) (book : σ → Book t.p) (s : σ) : O t.F t.C t.C' Prop :=
  P.serve (Over.host k) s >>= fun r => pure (φ r.1 (book r.2).signed)
theorem early_late : (do
    let υ ← sample (unif (t.F.Dg → t.F.Rounds)); let h ← sample (unif (t.F.Dg → t.F.Sources × t.F.Values))
    t.ending P φ (left Q t.X key υ) (·.1.desk.book) ({}, first h)).Same (t.ending P φ (lateBy Q t.X touchP key) (·.1.desk.book) firstLeft) := by
  have a := serve_fill (k := Over.host (early Q t.X key)) (k' := Over.host (lateBy Q t.X touchP key)) (unif (Cells t.F)) fill Late.Inv
    (by rintro (z | x) u h
        exacts [leaves_map (leaves_all _ fun _ => h), Late.keeps Q t.X key x u h])
    (by rintro (z | x) u h
        · simp only [Over.host, map_eq_pure_bind]; exact Prog.Same.sample_comm _ _ _
        · exact Late.step Q t.X key x u h) P firstLeft ⟨by simp [firstLeft, first], by simp [firstLeft, first], by simp [firstLeft]⟩
  have b := a.left fun r => (pure (φ r.1 r.2.1.1.desk.book.signed) : O t.F t.C t.C' Prop)
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc] at b
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind] at b
  refine .trans ?_ (b.trans (Prog.Same.right _ fun r => Prog.Same.sample_const _ (pure (φ r.1 r.2.1.desk.book.signed))))
  refine (Prog.Same.sample_pair _ _ _).trans ?_
  rw [← unif_prod]
  refine (Prog.Same.sample_unif_equiv (Equiv.arrowProdEquivProdArrow ..) _).symm.trans (.of_eq (congrArg _ (funext fun c => ?_)))
  rw [ending, show fill c firstLeft = (({}, first fun r => (c r).2), fun r => (c r).1) from rfl, serve_early, bind_map_left]
  rfl
theorem late_tables : lazy ν (t.ending P φ (lateBy Q t.X touchP key) (·.1.desk.book) firstLeft) (t.filledHash g) True ≤
    lazy ν (t.ending P φ (lateLeft Q t.X key) (·.1.desk.book) firstLeft) (t.filledHash g) True := by
  rw [late_eq, Normal.lazy_true, Normal.lazy_true]
  have S : MoulinCores.Sim (fun a b : Left t.F t.C t.C' × Common.Tab (ZV t.F t.C t.C') => a.1 = b.1 ∧ Tabs a.1.2.2 a.2 b.2)
      (Common.under (ro ν) (Over.host (lateBy Q t.X touchP key))) (Common.under (ro ν) (Over.host (lateBy Q t.X touchL key))) := by
    rintro (z | x) ⟨u, T⟩ ⟨_, T'⟩ ⟨rfl, e⟩
    · simp only [Common.under, Over.host, lawWith_map, PMF.map_comp]
      exact Coupled.map ((quiet_tabs (x := Frame.hashed z) (Prog.Calls.call_zero rfl 0) e).mono (fun _ _ e => ⟨e.1, rfl, e.2⟩) le_rfl le_rfl)
    · exact Coupled.map ((move_tabs Q t.X key x u e).mono (fun _ _ e => ⟨by rw [e.1], by rw [e.1], e.2⟩) le_rfl le_rfl)
  let ψ (r : α × Left t.F t.C t.C' × Common.Tab (ZV t.F t.C t.C')) := ind (φ r.1 r.2.1.1.desk.book.signed)
  have := S.run P (s := (firstLeft, t.filledHash g)) (t := (firstLeft, t.filledHash g)) ⟨rfl, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩ ψ ψ
    (fun _ => ind_le_one _) fun a b e => by simp only [ψ, e.1, e.2.1, le_refl]
  rw [one_mul, add_zero] at this
  simp only [ending, mean_lawWith_seq, mean_lawWith_pure]
  exact (mean_lawWith_serve _ _ _ _ _ fun r => ψ (r.1.1, r.1.2, r.2)).trans_le
    (this.trans_eq (mean_lawWith_serve _ _ _ _ _ fun r => ψ (r.1.1, r.1.2, r.2)).symm)
theorem late_right {ε} (G : Given t.X ε) (o) : fixed o (t.ending P φ (lateLeft Q t.X key) (·.1.desk.book) firstLeft) True ≤
    fixed o (t.ending P φ (right Q t.X key) (·.2.1.book) firstRight) True := by
  rw [ending, ending, fixed_bind, fixed_bind, fixed_served, fixed_served, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind]
  have S : MoulinCores.Sim (Rel t.X o key) (fun x s => fixed o (Over.host (lateLeft Q t.X key) x s)) fun x s => fixed o (Over.host (right Q t.X key) x s) := by
    rintro (z | x) l r R
    · simp only [Over.host, fixed_map]
      exact Coupled.map ((Coupled.refl _).mono (fun a b e => ⟨e, R⟩) le_rfl le_rfl)
    · suffices Agree Q t.X o key x from this l r R
      cases x
      case read | start => exact simTouch lawTouch _ _ _ _ t.X Q o key ε _ G trivial
      case engine => exact simEngine valuesShown _ _ _ _ t.X Q o key ε _ G trivial
      case collect => exact simCollect valuesOut _ _ _ _ t.X Q o key ε _ G trivial
      case commit | «show» | late => exact simLate _ _ _ _ t.X Q o key ε _ G trivial
      all_goals exact simSmall _ _ _ _ t.X Q o key ε _ G trivial
  have := S.run P (rel_first t.X o key) (fun r => ind (φ r.1 r.2.1.desk.book.signed)) (fun r => ind (φ r.1 r.2.2.1.book.signed))
    (fun r => ind_le_one _) fun a b e => by rw [e.1, e.2.desks.book]
  simpa only [one_mul, add_zero, fixed_pure, mean_pure] using this
end Team

theorem runsToWire : RunsToWire := fun t Q key g α P φ k ε J => by
  have a : t.onRuns Q key g false P φ = lazy ν (t.ending P φ (lateBy Q t.X touchP key) (·.1.desk.book) firstLeft) (t.filledHash g) True := by
    rw [← (t.early_late Q key P φ).lazy_eq, Team.runs_normal, Normal.lazy_true]
    simp only [mean_lawWith_sample_seq]
    simp only [Team.onFunc_left, Team.ending, mean_lawWith_seq, mean_lawWith_pure]
  have b : t.onWire Q key g (translate t.X P) φ = lazy ν (t.ending P φ (right Q t.X key) (·.2.1.book) firstRight) (t.filledHash g) True := by
    rw [Team.wire_normal, Normal.lazy_true]
    simp only [Team.ending, mean_lawWith_seq, mean_lawWith_pure]
  rw [a, b]
  exact (t.late_tables Q key g P φ).trans (lift_at ν _ _ _ (t.late_right Q key P φ ⟨J.profile, J.rings, J.frame, J.rules, J.sets.2⟩))

end KeyMoves.OnEngine
