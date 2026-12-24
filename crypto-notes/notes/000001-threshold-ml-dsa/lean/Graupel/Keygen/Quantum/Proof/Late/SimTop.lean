import Graupel.Keygen.Quantum.Proof.Late.SimCells
import Graupel.Keygen.Quantum.Proof.Late.SimMoves
import Graupel.Keygen.Links.Proof.Spare
import Graupel.Keygen.Links.Proof.Starts
/-! # The last store gives no more than the simulator in the ideal game -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Finset Function Common Common.Threshold Whole Links
open Common.Channels (win)
open scoped ENNReal

section
variable {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type}
theorem fixed_serve (g : (z : Q') → R' z) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind' g _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
/-- The private functions may stand inside the host or around it. -/
theorem mean_aside (h : Hosting R σ) (p : Prog (Q ⊕ Cell) (Two R Cell.Ans) α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (aside Cell.law p) s) φ = mean (lazy Cell.law (p.serve (sided h) s) fun _ => none) φ := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve, lazy_eq_lawWith, mean_map]
  refine .trans ?_ (mean_lawWith_serve (ro Cell.law) _ _ _ _ _).symm
  refine .trans ?_ (congrArg (mean · _) (lawWith_abs (h := under h (keeps Cell.law)) (h' := under (ro Cell.law) (sided h)) Prod.swap
    (fun x u => ?_) p (fun _ => none, s)))
  · rw [mean_map]; rfl
  rcases x with x | c
  · simp only [under, sided, keeps, lawWith_sample, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · rcases e : u.1 c with _ | y
    · simp only [under, sided, keeps, e, lawWith, lawWith_map, lawWith_sample, PMF.map_bind, Prod.fst_swap, Prod.snd_swap, ro_none _ e,
        PMF.bind_map, PMF.map_comp, comp_def, PMF.pure_map]; rfl
    · simp only [under, sided, keeps, e, lawWith, lawWith_pure, PMF.pure_map, Prod.fst_swap, Prod.snd_swap, ro_some _ e, PMF.pure_bind]; rfl
end
instance : (c : Cell) → Countable c.Ans | .print _ | .pad _ | .base _ => inferInstance
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  (A : Links.Adversary Λ T N C loads F)
/-- The run of the simulator from given sealed points, before its private functions are drawn. -/
def opened (sealed : Party → Party → Point) : Prog (_ ⊕ Cell) (Two (Tamper.Named (Whole.Call.Ans T N F) Names) Cell.Ans) (Forgery types) :=
  Prod.fst <$> (A ()).serve (simulator Λ T N C F).host
  (false, Seat.blank, ⟨default, 0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, sealed, fun _ _ => none⟩)
def played (s : Whole.Run) (sealed : Party → Party → Point) : Whole.Code Prop := do
  let r ← (aside Cell.law (opened A sealed)).serve (Links.engine T N C loads F) (false, s, firstConfig T N C F, [])
  (host T N C loads F).last r.1 r.2.2
theorem starts : mean (unif Links.Early) (fun v => win (ro dist) (played A (firstRun v) (Mid.init (Λ := Λ) v).t.sealed) fun _ => none) =
    .ofReal (Whole.forge T N C loads F (simulate T N C F A)) := by
  have same : (host T N C loads F).ν = dist := funext fun z => by cases z <;> rfl
  rw [Tapes.unif_eq]
  refine (Tapes.mean_early fun f x K sealed =>
    win (ro dist) (played A ⟨f, x, K, 0, fun _ => 21, fun _ _ => none, 0, 0, 0, none⟩ sealed) fun _ => none).trans ?_
  rw [Whole.forge, Host.chance, Env.ofReal_pr, Env.law_true, same]
  refine Eq.symm ((mean_pure ..).trans ?_)
  refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  iterate 3 refine (mean_bind ..).trans (congrArg₂ _ (Tapes.unif_eq _) (funext fun _ => ?_))
  rfl
/-- The chance of the last test of the ideal game. -/
def ending (r : Forgery types × Played T N F × Answers) : ℝ≥0∞ := mean (lawWith (ro dist)
  ((r.2.1.2.1.stored.isSome ∧ ·) <$> onOracle (Graupel.Release.goal F T N r.2.1.2.2.2 r.1 r.2.1.2.2.1)) r.2.2) fun y => ind y.1
attribute [local irreducible] opened aside in
theorem played_eq (s sealed) : win (ro dist) (played A s sealed) (fun _ => none) = mean (lazy Cell.law ((opened A sealed).serve
    (sided (game T N C loads F)) ((false, s, firstConfig T N C F, []), fun _ => none)) fun _ => none) ending := by
  rw [← mean_aside]
  refine (mean_lawWith_seq ..).trans ?_
  erw [mean_lawWith_serve]
  rfl
theorem at_fixed (le : T ≤ N) (v g) : mean (fixed g ((watched A).serve (celled N C v) (fun _ => none, .init v))) (fun r => ind r.1) ≤
    mean (fixed g ((opened A (Mid.init (Λ := Λ) v).t.sealed).serve (sided (game T N C loads F))
      ((false, firstRun v, firstConfig T N C F, []), fun _ => none))) ending := by
  obtain ⟨Within, w₀, t₀, store, sign⟩ := spare T N C E F
  have run := Exact.run (h := leftAt T N C loads F v g) (h' := rightAt T N C loads F g) (Bad := fun s => Clash s.1.2)
    (Inv := Near' T N C F v g Within) clash_stays (step_at fun z no => by
      rcases z with (x | z | x | ⟨i, y⟩) | σ
      exacts [keeps_move (fun g w => (sign g w).1) x, keeps_stream z, (no x rfl).elim, keeps_order rounds le store i y, keeps_name σ]) (A ())
    (s := (((false, Seat.blank, firstConfig T N C F, []), []), fun _ => none, .init v))
    (t := ((false, Seat.blank, (Mid.init v).t), (false, firstRun v, firstConfig T N C F, []), fun _ => none))
    ⟨fun _ => none, fun _ => none, fun _ => none, ⟨nofun, nofun, nofun⟩, nofun, rfl, rfl, rfl, rfl, t₀.symm, w₀,
      congrArg (fun s => ({ (Mid.init v).t with said := s } : Tables Λ)) (update_eq_self 31 _).symm, fun _ _ => rfl,
      fun _ => ⟨rfl, rfl, fun _ => rfl⟩, _, core_first T N C v⟩
  have a : mean (fixed g ((watched A).serve (celled N C v) (fun _ => none, .init v))) (fun r => ind r.1) =
      mean (lawWith (leftAt T N C loads F v g) (A ()) (((false, Seat.blank, firstConfig T N C F, []), []), fun _ => none, .init v)) fun r =>
        mean (lawWith (held N C v g) (closing Λ T N F r.1 r.2.1.1.2) r.2.2) fun y => ind (y.1 ∧ ¬ Clash r.2.1.2) := by
    rw [fixed_serve, watched, mean_lawWith_seq]
    erw [mean_lawWith_serve]
    exact congrArg _ (funext fun _ => mean_lawWith_map ..)
  have b : mean (fixed g ((opened A (Mid.init (Λ := Λ) v).t.sealed).serve (sided (game T N C loads F))
      ((false, firstRun v, firstConfig T N C F, []), fun _ => none))) ending = mean (lawWith (rightAt T N C loads F g) (A ())
      ((false, Seat.blank, (Mid.init v).t), (false, firstRun v, firstConfig T N C F, []), fun _ => none)) fun r => ending (r.1, r.2.2) := by
    rw [fixed_serve, opened, mean_lawWith_map]
    erw [mean_lawWith_serve]
    rfl
  rw [a, b]
  refine (run _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans (by rw [one_mul, add_zero])
  rintro ⟨f, ⟨⟨n, s, c', l⟩, lg⟩, o, m⟩ ⟨f', ⟨n', b, t⟩, ⟨n'', u, c, l'⟩, o'⟩ (bad | ⟨e, P, D, B, -, -, tie⟩)
  · exact (mean_le _ fun y _ => (ind_neg fun q => q.2 bad).le).trans zero_le
  simp only [Tie] at tie e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, w, rfl, -, -, log, core⟩ := tie
  subst e
  have e := run_fit (N := N) (C := C) (v := v) (g := g) (P := P) (D := D) (B := B) (p := closing Λ T N F f (s, trim T N F c, l'))
    (.map (.via (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _)) o' m
  have e' : mean (lawWith (held N C v g) (closing Λ T N F f (s, trim T N F c, l')) (o', m)) (fun y => ind (y.1 ∧ ¬ Clash lg)) =
      mean (lawWith (lower N C v) (closing Λ T N F f (s, trim T N F c, l')) (o', fit m P D B False)) fun y => ind (y.1 ∧ ¬ Clash lg) := by
    rw [e, mean_map]
  refine le_of_eq_of_le e' ?_
  rw [closing, (sign c w).2, mean_lawWith_map, lower_signing, mean_map, ending, mean_lawWith_map]
  refine mean_mono _ fun y _ => ind_mono fun ⟨⟨⟨i, e⟩, p⟩, _⟩ => ⟨?_, p⟩
  by_contra q
  exact core.empty (Option.not_isSome_iff_eq_none.1 q) i e
theorem simulates : Simulates := fun Λ T N C loads E F A le _ => by
  rw [← starts]
  refine mean_mono _ fun v _ => (lastOpen_le _).trans ?_
  rw [played_eq]
  exact averaged _ _ _ _ Cell.law _ _ _ _ (at_fixed A le v)
end Graupel.Keygen.Quantum.Late
