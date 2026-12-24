import RobustTables.Proof.Batches.Over.Until

/-! # The steps joined -/
noncomputable section
namespace RobustTables.Batch.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {α β : Type}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key}

theorem last_le (o : Ora Y) (B : Book p) (y) : last o key B y ≤ 1 := PMF.coe_le_one ..
/-- The chance of a forgery is the sum of its parts over the guesses that are true in the end. -/
theorem win_parts {σ : Type} (o : Ora Y) (P : Player Y E (Bytes × Sig)) (k : (x : Turn Y E) → σ → PMF (x.Reply × σ)) (book : σ → Book p) (s : σ)
    (fn : σ → (F.setting C C').Func) : win o key P k book s =
    ∑ c : Guess F, mean (lawWith (host o k) P s) fun r => ind (guessOf (fn r.2) = c) * last o key (book r.2) r.1 := by
  rw [win, ← mean_sum]
  refine congrArg _ (funext fun r => ?_)
  rw [← sum_mul, sum_eq_single (guessOf (fn r.2)) (fun c _ h => ind_neg h.symm) fun h => (h (mem_univ _)).elim, ind_pos rfl, one_mul]
/-- The relation holds at the start. -/
theorem rel_first {c υ t ω} (L : Linked g c υ t ω) : Rel X g key c υ ω (firstL t) firstR := by
  refine ⟨L, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp [firstL, firstFunc]
  · constructor <;> simp [firstL, firstR, firstFunc, StandRel]
  · constructor <;> simp [firstL, firstR]
  · constructor <;> simp [firstL, firstFunc]
  · constructor <;> simp [firstL, firstR, firstFunc, Recorded]
  · constructor <;> simp [firstL, firstR]
  · constructor <;> simp [firstL, firstR]
theorem guess_eq {c} {f f' : (F.setting C C').Func} (t : Twin c f f') : guessOf f' = guessOf f := by rw [t.same]; rfl
/-- Under one guess, the left part is at most the right part. -/
theorem part_le {c υ t ω} (S : Shared g) (L : Linked g c υ t ω) (A : ∀ x, Agree X N g key c υ ω x) (P : Player Y E (Bytes × Sig)) :
    mean (lawWith (host g.left (left X N g key υ)) P (firstL t)) (fun r => ind (guessOf r.2.2.2 = c) * last g.left key r.2.1.held.desk.book r.1) ≤
      mean (lawWith (host g.right (ahead X N g key true ω)) P firstR) fun r => ind (guessOf r.2.1.func = c) * last g.right key r.2.2.2.1.desk.book r.1 := by
  have H : g.left.H = g.right.H := funext fun z => S.same _ id
  have run := run_until (h := host g.left (left X N g key υ)) (h' := host g.right (ahead X N g key true ω)) (D := fun l => Dead c l.2.2)
    (Rel := Rel X g key c υ ω) (o := fun _ => false) ?_ ?_ P (calls_none P) (rel_first L)
  · refine (run _ _ (fun r => mul_le_one' (ind_le_one _) (last_le ..)) ?_).trans_eq (by rw [one_mul, add_zero])
    rintro a b (d | ⟨e, r⟩)
    · rw [ind_neg fun e => not_dead _ (e ▸ d), zero_mul]; exact zero_le
    · rw [guess_eq r.twin, e, last, last, H, r.desks.held]; exact le_rfl
  · rintro (z | x) l d
    · intro a ha; cases (PMF.mem_support_pure_iff _ _).1 ha; exact d
    · exact left_dead g key υ x l d
  · rintro (z | x) l r - R
    · exact Coupled.pure (.inr ⟨congrFun H z, R⟩)
    · exact A x l r R
theorem shared_set (S : Shared g) (ρ τ) : Shared ((g.lay ρ).keyed τ) := by
  refine ⟨fun z h => (S.same z h).trans ?_, S.leaf, S.root⟩
  rcases z with (((z | z | z | z | z)) | z) | z <;> first | rfl | exact (h trivial).elim

theorem over_of (n : Normal) (e : Eager) (l : Local) (w : LawGuess) (a₁ : SimSmall) (a₂ : SimTouch) (a₃ : SimCollect) (a₄ : SimCover) (a₅ : SimFront)
    (a₆ : SimLate) : OverRuns := by
  intro p F Y C C' E X N ν P ε J
  refine n p F Y C C' E X N ε J ν P fun g S => ?_
  have A (g : Fns Y E) (S : Shared g) (key c υ ω) (x : Turn Y E) : Agree X N g key c υ ω x := by
    cases x
    case read | start => exact a₂ p F Y C C' E X N ε J g key c υ ω _ S trivial
    case collect => exact a₃ p F Y C C' E X N ε J g key c υ ω _ S trivial
    case cover => exact a₄ p F Y C C' E X N ε J g key c υ ω _ S trivial
    case move x =>
      cases x
      case pass => exact a₄ p F Y C C' E X N ε J g key c υ ω _ S trivial
      case late => exact a₆ p F Y C C' E X N ε J g key c υ ω _ S trivial
      all_goals exact a₅ p F Y C C' E X N ε J g key c υ ω _ S trivial
    all_goals exact a₁ p F Y C C' E X N ε J g key c υ ω _ S trivial
  simp only [valueL, valueR]
  rw [mean_comm, mean_comm (unif (Place F → CoinKeys F.R × KitKeys F.R))]
  refine mean_mono _ fun key _ => ?_
  rw [mean_comm, mean_comm (unif (Place F → CoinKeys F.R × KitKeys F.R))]
  refine mean_mono _ fun v _ => ?_
  calc _ = mean (unif (FirstL F)) fun a => winL X N (g.lay a.1) key a.2.1 a.2.2 (P v) := by
        rw [mean_unif_prod]; exact congrArg _ (funext fun ρ => (mean_unif_prod fun a : _ × _ => winL X N (g.lay ρ) key a.1 a.2 (P v)).symm)
    _ ≤ mean (unif (FirstR F)) fun b => winBy (g.keyed b.1) key (ahead X N (g.keyed b.1) key true b.2) (P v) := by
        simp only [winL, winBy]
        simp only [win_parts (σ := Left Y E) (fn := fun l => l.2.2), win_parts (σ := Right Y E) (fn := fun r => r.1.func), mean_sum]
        refine sum_le_sum fun c _ => ?_
        refine (w p F Y C C' E X N ε J g c _ _ (fun _ => mean_le_one _ fun r => mul_le_one' (ind_le_one _) (last_le ..)) fun a b L => ?_).trans_eq
          (by rw [one_mul, add_zero])
        exact part_le (shared_set S a.1 b.1) L (A _ (shared_set S a.1 b.1) key c _ _) (P v)
    _ ≤ _ := by
        rw [mean_unif_prod]
        refine mean_mono _ fun τ _ => le_trans ?_ (e p F Y C C' E X N ε J (g.keyed τ) key (P v))
        exact mean_mono _ fun ω _ => l p F Y C C' E X N ε J (g.keyed τ) key ω (P v)

end RobustTables.Batch.Over
