import MoulinTables.Proof.Two.Engine.Relation
import MoulinTables.Proof.Two.Engine.Kernel
import Common.KeyOnly.Proof.Fixed
import Common.KeyOnly.Proof.Recover

/-! # The steps joined -/
noncomputable section
namespace MoulinTables.Two.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame Over
open scoped ENNReal

theorem fixed_served {Z Q σ α : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (R x × σ))
    (D : Prog Q R α) (s : σ) : fixed g (D.serve k s) = lawWith (fun x s => fixed g (k x s)) D s := by
  induction D generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x f ih =>
    show fixed g (k x s >>= fun r => (f r.1).serve k r.2) = _
    rw [fixed_bind]; exact congrArg (PMF.bind _) (funext fun r => ih r.1 r.2)

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
/-- Hosts that agree on each move, with books that show the same key and messages, give the same chance. -/
theorem whole_le {σ τ : Type} (g : (z : Z F C C') → ZV F C C' z) (P : F.RunPlayer C C' (Bytes × Sig)) (key : Key)
    {k : (x : Move' F C C') → σ → O F C C' (x.Reply ℕ (Adv.Ans _) × σ)} {k' : (x : Move' F C C') → τ → O F C C' (x.Reply ℕ (Adv.Ans _) × τ)}
    {book : σ → Book p} {book' : τ → Book p} {R : σ → τ → Prop}
    (h : ∀ x s t, R s t → Coupled (fun a b => a.1 = b.1 ∧ R a.2 b.2) 1 0 (fixed g (k x s)) (fixed g (k' x t)))
    (b : ∀ s t, R s t → (book s).key = (book' t).key ∧ (book s).signed = (book' t).signed) {s t} (r : R s t) :
    fixed g (whole P key k book s) True ≤ fixed g (whole P key k' book' t) True := by
  rw [whole_eq, whole_eq, fixed_bind, fixed_bind, fixed_served, fixed_served, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind]
  have S : MoulinCores.Sim R (fun x s => fixed g (host k x s)) fun x s => fixed g (host k' x s) := by
    rintro (z | x) s t r
    · simp only [Over.host, fixed_map]
      exact Coupled.map ((Coupled.refl _).mono (fun a b e => ⟨e, r⟩) le_rfl le_rfl)
    · exact h x s t r
  have := S.run P r (fun r => mean (fixed g (last key r.1 (book r.2))) ind) (fun r => mean (fixed g (last key r.1 (book' r.2))) ind)
    (fun r => mean_le_one _ ind_le_one) fun a a' e => by simp only [Over.last, e.1, (b _ _ e.2).1, (b _ _ e.2).2, le_refl]
  rwa [one_mul, add_zero] at this

variable (X : F.Rules C C') (g : (z : Z F C C') → ZV F C C' z)
/-- The relation holds at the start. -/
theorem rel_first (key : Key) : Rel X g key firstLeft firstRight := by
  have sound (s : Pair) : Sound X s (first fun _ => (default, 0)) fun _ => none := by
    constructor
    case even => exact fun P rid => by rw [Frame.under, dif_pos ⟨P⟩]; rfl
    all_goals simp [first]
  refine ⟨rfl, rfl, rfl, sound _, sound _, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp [firstLeft, firstRight, first, StandRel]
  · constructor <;> simp [firstLeft, first]
  · constructor <;> simp [firstLeft, firstRight]
  · constructor <;> simp [firstLeft, firstRight, Over.Lists]

theorem stepSim_of (a : SimSmall) (b : SimTouch) (c : SimEngine) (d : SimCollect) (e : SimLate) : StepSim := by
  intro p F C C' X N P ε g G
  rw [gameLL, gameR, fixed_bind, fixed_bind, fixed_sample, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind]
  refine mean_mono _ fun key _ => ?_
  rw [fixed_bind, fixed_bind, fixed_sample, mean_bind, mean_bind]
  refine mean_mono _ fun w _ => ?_
  rw [mean_ind_true, mean_ind_true]
  refine whole_le g (P w) key (R := Rel X g key) (fun x l r R => ?_) (fun l r R => by rw [R.desks.book]; exact ⟨rfl, rfl⟩) (rel_first X g key)
  cases x
  case read | start => exact b p F C C' X N g key ε _ G trivial l r R
  case engine => exact c p F C C' X N g key ε _ G trivial l r R
  case collect => exact d p F C C' X N g key ε _ G trivial l r R
  case commit | «show» | late => exact e p F C C' X N g key ε _ G trivial l r R
  all_goals exact a p F C C' X N g key ε _ G trivial l r R

omit [Draws] in
instance (z : Z F C C') : Countable (ZV F C C' z) := by
  rcases z with (z | z) | z
  · cases z <;> exact Finite.to_countable
  · exact Finite.to_countable
  · rcases z with (_ | _) | (_ | _ | _) | _ | _ <;> exact Finite.to_countable

theorem over_by (n : Normal) (l : StepLate) (s : StepSim) {X : F.Rules C C'} (N : ℕ) (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) {k ε}
    (J : Joined X k ε) : onRunsBy N X P ≤ Pr (gameBy C C'.1 N fun w => translate X (P w)) := by
  obtain ⟨e₁, e₂⟩ := n p F C C' X N P
  rw [e₁, e₂]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((l p F C C' X N P).trans ?_)
  have z (g : (z : Z F C C') → ZV F C C' z) : fixed g (pure False : O F C C' Prop) True = 0 := by
    rw [fixed_pure]; exact PMF.pure_apply_of_ne _ _ (by simp)
  have z' : lazy ν (pure False : O F C C' Prop) (fun _ => none) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have := Whole.lift ν (gameLL N X P) (gameR N X P) (pure False) (pure False) 1 0 fun g => by
    simpa [z] using s p F C C' X N P ε g ⟨J.profile, J.rings, J.frame, J.rules, J.sets.2⟩
  simpa [z'] using this

end MoulinTables.Two.Run
