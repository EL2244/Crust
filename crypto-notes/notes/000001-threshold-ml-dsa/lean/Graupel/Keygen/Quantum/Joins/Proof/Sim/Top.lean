import Graupel.Keygen.Quantum.Joins.Proof.Sim.Moves
import Graupel.Keygen.Quantum.Proof.Late.SimTop
/-! # The last store gives no more than the simulator in the game on ideal channels -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Finset Function Common Whole Links _root_.Graupel.Keygen.Joins
open Common.Channels (win)
open Late (Clash held fit sided celled)
open scoped ENNReal
namespace Sim
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α}
  (A : Links.Joins.Adversary Λ T N C loads F)
/-- The run of the simulator from given sealed points, before its private functions are drawn. -/
def begun (sealed : Party → Party → Point) : Prog (_ ⊕ Late.Cell) (Two (Tamper.Named (Whole.Joins.Call.Ans F) Names) Late.Cell.Ans) α :=
  Prod.fst <$> (A ()).serve (simulator T N C F).host
  (false, Seat.blank, ⟨default, 0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, sealed, fun _ _ => none⟩)
def played (s : Whole.Run) (sealed : Party → Party → Point) : Whole.Code Prop := do
  let r ← (aside Late.Cell.law (begun A sealed)).serve (Links.Joins.engine T N C loads F) (false, s, fun _ => none, none, F.init)
  (Whole.Joins.host T N C loads F).last r.1 r.2.2
theorem starts : mean (unif Links.Early) (fun v => win (ro dist) (played A (firstRun v) (Mid.init (Λ := Λ) v).t.sealed) fun _ => none) =
    .ofReal (Whole.Joins.forge T N C loads F (simulate T N C F A)) := by
  have same : (Whole.Joins.host T N C loads F).ν = dist := funext fun z => by cases z <;> rfl
  rw [Tapes.unif_eq]
  refine (Tapes.mean_early fun f x K sealed =>
    win (ro dist) (played A ⟨f, x, K, 0, fun _ => 21, fun _ _ => none, 0, 0, 0, none⟩ sealed) fun _ => none).trans ?_
  rw [Whole.Joins.forge, Host.chance, Env.ofReal_pr, Env.law_true, same]
  refine Eq.symm ((mean_pure ..).trans ?_)
  refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  iterate 3 refine (mean_bind ..).trans (congrArg₂ _ (Tapes.unif_eq _) (funext fun _ => ?_))
  rfl
/-- The chance of the last test of the game on ideal channels. -/
def ending (r : α × Links.Joins.Played F × Whole.Answers) : ℝ≥0∞ := mean (lawWith (ro dist)
  ((r.2.1.2.1.stored.isSome ∧ ·) <$> onOracle (F.last r.1 r.2.1.2.2.2.2)) r.2.2) fun y => ind y.1
attribute [local irreducible] begun aside in
theorem played_eq (s sealed) : win (ro dist) (played A s sealed) (fun _ => none) = mean (lazy Late.Cell.law ((begun A sealed).serve
    (sided (Links.Joins.game T N C loads F)) ((false, s, fun _ => none, none, F.init), fun _ => none)) fun _ => none) ending := by
  rw [← Late.mean_aside]
  refine (mean_lawWith_seq ..).trans ?_
  erw [mean_lawWith_serve]
  rfl
theorem at_fixed (le : T ≤ N) (v g) : mean (fixed g ((watched A).serve (celled N C v) (fun _ => none, .init v))) (fun r => ind r.1) ≤
    mean (fixed g ((begun A (Mid.init (Λ := Λ) v).t.sealed).serve (sided (Links.Joins.game T N C loads F))
      ((false, firstRun v, fun _ => none, none, F.init), fun _ => none))) ending := by
  have run := Exact.run (h := leftAt T N C loads F v g) (h' := rightAt T N C loads F g) (Bad := fun s => Clash s.1.2)
    (Inv := Close T N C F v g) clash_stays (step_at fun z no => by
      rcases z with (x | z | x | ⟨i, y⟩) | σ
      exacts [Links.Joins.keeps_move x, Links.Joins.keeps_oracle z, (no x rfl).elim, Links.Joins.keeps_order le i y, Links.Joins.keeps_name σ]) (A ())
    (s := (((false, Seat.blank, fun _ => none, F.init), []), fun _ => none, .init v))
    (t := ((false, Seat.blank, (Mid.init v).t), (false, firstRun v, fun _ => none, none, F.init), fun _ => none))
    ⟨fun _ => none, fun _ => none, fun _ => none, ⟨nofun, nofun, nofun⟩, nofun, rfl, rfl, rfl, rfl, rfl, nofun,
      congrArg (fun s => ({ (Mid.init v).t with said := s } : Tables Λ)) (update_eq_self 31 _).symm, fun _ _ => rfl,
      fun _ => ⟨rfl, rfl, fun _ => rfl⟩, _, core_first T N C v⟩
  have a : mean (fixed g ((watched A).serve (celled N C v) (fun _ => none, .init v))) (fun r => ind r.1) =
      mean (lawWith (leftAt T N C loads F v g) (A ()) (((false, Seat.blank, fun _ => none, F.init), []), fun _ => none, .init v)) fun r =>
        mean (lawWith (held N C v g) (Links.Joins.closing Λ F r.1 r.2.1.1.2) r.2.2) fun y => ind (y.1 ∧ ¬ Clash r.2.1.2) := by
    rw [Late.fixed_serve, watched, mean_lawWith_map, logged, mean_lawWith_seq]
    erw [mean_lawWith_serve]
    exact congrArg _ (funext fun _ => mean_lawWith_map ..)
  have b : mean (fixed g ((begun A (Mid.init (Λ := Λ) v).t.sealed).serve (sided (Links.Joins.game T N C loads F))
      ((false, firstRun v, fun _ => none, none, F.init), fun _ => none))) ending = mean (lawWith (rightAt T N C loads F g) (A ())
      ((false, Seat.blank, (Mid.init v).t), (false, firstRun v, fun _ => none, none, F.init), fun _ => none)) fun r => ending (r.1, r.2.2) := by
    rw [Late.fixed_serve, begun, mean_lawWith_map]
    erw [mean_lawWith_serve]
    rfl
  rw [a, b]
  refine (run _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans (by rw [one_mul, add_zero])
  rintro ⟨f, ⟨⟨n, s, c', l⟩, lg⟩, o, m⟩ ⟨f', ⟨n', b, t⟩, ⟨n'', u, c, org, l'⟩, o'⟩ (bad | ⟨e, P, D, B, -, -, tie⟩)
  · exact (mean_le _ fun y _ => (ind_neg fun q => q.2 bad).le).trans zero_le
  simp only [Links.Joins.Tie] at tie e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, -, -, log, core⟩ := tie
  subst e
  have e := Late.run_fit (N := N) (C := C) (v := v) (g := g) (P := P) (D := D) (B := B) (p := Links.Joins.closing Λ F f (s, c, l'))
    (.map (.via (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _)) o' m
  have e' : mean (lawWith (held N C v g) (Links.Joins.closing Λ F f (s, c, l')) (o', m)) (fun y => ind (y.1 ∧ ¬ Clash lg)) =
      mean (lawWith (lower N C v) (Links.Joins.closing Λ F f (s, c, l')) (o', fit m P D B False)) fun y => ind (y.1 ∧ ¬ Clash lg) := by
    rw [e, mean_map]
  refine le_of_eq_of_le e' ?_
  rw [Links.Joins.closing, mean_lawWith_map, lower_signing, mean_map, ending, mean_lawWith_map]
  refine mean_mono _ fun y _ => ind_mono fun ⟨⟨⟨i, e⟩, p⟩, _⟩ => ⟨?_, p⟩
  by_contra q
  exact core.empty (Option.not_isSome_iff_eq_none.1 q) i e
end Sim
theorem simulates : Simulates := fun Λ T N C loads α F A le _ => by
  rw [← Sim.starts]
  refine mean_mono _ fun v _ => (Late.lastOpen_le _).trans ?_
  rw [Sim.played_eq]
  exact averaged _ _ _ _ Late.Cell.law _ _ _ _ (Sim.at_fixed A le v)
end Graupel.Keygen.Quantum.Joins
