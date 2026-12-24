import Graupel.Keygen.Links.Statement.Stored
import Graupel.Keygen.Links.Proof.Top
import Graupel.Keygen.Links.Proof.Lays
import Graupel.Keygen.Links.Proof.Flattens
import Graupel.Keygen.Links.Proof.Switches
import Graupel.Keygen.Links.Proof.Delays
import Graupel.Keygen.Links.Proof.NamedPads
import Graupel.Keygen.Links.Proof.Planted
import Graupel.Keygen.Links.Proof.Vows
import Graupel.Keygen.Links.Proof.Starts
import Graupel.Keygen.Links.Proof.Spare
import Graupel.Keygen.Links.Proof.Simulates
import Graupel.Keygen.Links.Proof.Tidy
import Graupel.Keygen.Links.Proof.Opens
/-! # A test on the last state passes from the real game to the ideal game -/
noncomputable section
namespace Graupel.Keygen.Links.Ending
open Classical Finset Function Common Common.Threshold Whole Counts
open Common.Channels (win)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

theorem calls_left {Q α β γ : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (g : α → γ)
    (h : Law.Calls o (p >>= f) n) : Law.Calls o (p >>= fun a => pure (g a)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem chance_last {α : Type} (H : Host α) (A : H.Adversary) (test : H.S → Prop) :
    Host.chance N C { H with last := fun _ s => pure (test s) } A = (Env.random H.ν).Pr
      (H.init >>= fun y => (A y.1).serve (H.ideal N C) (false, y.2) >>= fun r => pure (test r.2.2)) := by
  rw [show H.ideal N C = Host.ideal N C { H with last := fun _ s => pure (test s) } from funext fun x => by cases x <;> rfl]; rfl
variable (A : Adversary Λ T N C loads F) (test : Floor Λ T N F → Prop)
/-- The program over the key store, with the test as its last step. -/
def tested : Steps Λ Prop :=
  (A ()).serve (upper Λ T N C loads F) (false, Seat.blank, firstConfig T N C F, []) >>= fun r => pure (test r.2.2)
theorem opens : .ofReal (ending A test) = win (store Λ N C) (tested A test) (.init Λ, fun _ => none) := by
  have e : Prod.fst <$> (tested A test).serve (below Λ N C) (.init Λ) = (wire Λ T N C loads F).init >>= fun y =>
      (A y.1).serve ((wire Λ T N C loads F).ideal N C) (false, y.2) >>= fun r => pure (test r.2.2.1) := by
    refine serve_below (fun u : (Bool × Floor Λ T N F) × Ring Λ => (u.1.1, u.1.2, u.2)) (k := (wire Λ T N C loads F).ideal N C)
      (l := fun r => pure (test r.2.2)) (g := upper Λ T N C loads F) (h := below Λ N C)
      (l' := fun r => pure (test r.2.2.1)) (fun x ⟨⟨b, f⟩, w⟩ => ?_) (fun _ _ => rfl) (A ()) _ _
    rcases x with x | σ
    · exact below_front x b f w
    · cases b <;> rfl
  rw [ending, chance_last (wire Λ T N C loads F) A fun s => test s.1, ← e]
  refine (Env.ofReal_pr ..).trans ((Env.law_true ..).trans ?_)
  exact (mean_pure _ _).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))
variable {A test}
/-- The real game is the program over the last store, but for the guesses. -/
theorem le_last {qH q M : ℕ} (h : Counted A qH q M) (l : T ≤ N) {e : ℝ} (a : 0 ≤ e)
    (last : mean (unif Early) (lastStore N C · (tested A test)) ≤ .ofReal e) : ending A test ≤ e + guesses q M := by
  obtain ⟨-, tests, vows⟩ := tidy Λ T N C loads E F A qH q M h l
  have fresh : Fresh Λ N C (tested A test) ∅ := fresh_serve l _ ⟨fun _ => rfl, fun _ _ => rfl, fun _ => False.elim⟩ fun _ _ => trivial
  have tests : Law.Calls (isTest Λ) (tested A test) _ := calls_left _ tests
  have vows : Law.Calls (isVow Λ) (tested A test) _ := calls_left _ vows
  have b : 0 ≤ guesses q M := by unfold guesses; positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg a b), opens, ENNReal.ofReal_add a b, ofReal_guesses, ← add_assoc]
  refine (lays Λ N C _ fresh).trans ((hides Vows.claim Λ N C _ _ _ tests vows).trans (add_le_add_left ((delays ..).trans ?_) _))
  exact (plants Named.claim Prints.claim Plant.claim Λ N C _ _ vows).trans
    (add_le_add_left ((mean_mono _ fun v _ => flattens ..).trans last) _)
/-- The last states of the simulator in the ideal game. -/
abbrev ends (A : Adversary Λ T N C loads F) (v : Early) := lawWith (right T N C loads F) (A ()) (firstRight T N C F v)
/-- The relation carries the test from the last store to the ideal game. -/
theorem last_le (l : T ≤ N) (v : Early) {test' : Right (Λ := Λ) T N F → Prop}
    (h : ∀ Within x, ∀ y ∈ (ends A v).support, Tie T N C F v Within x y.2 → test x.1.2 → test' y.2) :
    lastStore N C v (tested A test) ≤ mean (ends A v) fun r => ind (test' r.2) := by
  obtain ⟨Within, -, run⟩ := tied_run spare C loads F v l (Λ := Λ)
  have a : lastStore N C v (tested A test) = mean (lawWith (left T N C loads F v) (A ()) (firstLeft T N C F v)) fun r =>
      ind (test r.2.1.2 ∧ ¬ r.2.2.2.lost) := by
    rw [lastStore, tested, mean_lawWith_seq]; simp only [mean_lawWith_pure]; exact mean_lawWith_serve ..
  rw [a]
  exact (Exact.imp (run (A ())) (fun x _ y m r (p : test x.2.1.2 ∧ ¬ x.2.2.2.lost) => h Within _ y m (r.resolve_left p.2).2 p.1) _ _
    (fun _ => ind_le_one _) fun _ _ => ind_mono).trans (by rw [one_mul, add_zero])
/-- The drawn values have the laws of the ideal game. -/
theorem starts (test : (host T N C loads F).S → Prop) : (mean (unif Early) fun v => mean (ends A v) fun r => ind (test r.2.1.2.2)) =
    .ofReal (Host.chance N C { host T N C loads F with last := fun _ s => pure (test s) } (simulate T N C F A)) := by
  have same : (host T N C loads F).ν = dist := funext fun z => by cases z <;> rfl
  let run (f x K sealed) : Whole.Code Prop := (Prod.fst <$> (A ()).serve (simulated T N C F) (false, Seat.blank,
      ⟨default, 0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, sealed, fun _ _ => none⟩)).serve ((host T N C loads F).ideal N C)
      (false, ⟨f, x, K, 0, fun _ => 21, fun _ _ => none, 0, 0, 0, none⟩, firstConfig T N C F, []) >>= fun r => pure (test r.2.2)
  have b (v : Early) : (mean (ends A v) fun r => ind (test r.2.1.2.2)) = win (ro dist) (run (drawOf v) (fun i j => (v (.stream i j)).2.1)
      (keyOf v) fun i j => (v (.sealed i j)).2.1) fun _ => none := by
    refine Eq.symm ((mean_lawWith_seq ..).trans ?_)
    simp only [mean_lawWith_pure]
    erw [serve_map, serve_serve_pair, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve]
    rfl
  simp only [b]
  rw [Tapes.unif_eq]
  refine (Tapes.mean_early fun f x K sealed => win (ro dist) (run f x K sealed) fun _ => none).trans ?_
  rw [chance_last, Env.ofReal_pr, Env.law_true, same]
  refine Eq.symm ((mean_pure ..).trans ?_)
  refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  iterate 3 refine (mean_bind ..).trans (congrArg₂ _ (Tapes.unif_eq _) (funext fun _ => ?_))
  rfl
/-- A test that the relation carries to the ideal game holds there as often, but for the guesses. -/
theorem le_ideal {qH q M : ℕ} (h : Counted A qH q M) (l : T ≤ N) (test' : (host T N C loads F).S → Prop)
    (tie : ∀ v Within x, ∀ y ∈ (ends A v).support, Tie T N C F v Within x y.2 → test x.1.2 → test' y.2.1.2.2) : ending A test ≤
      Host.chance N C { host T N C loads F with last := fun _ s => pure (test' s) } (simulate T N C F A) + guesses q M :=
  le_last h l (chance_last (host T N C loads F) _ test' ▸ Env.pr_nonneg ..)
    ((mean_mono _ fun v _ => last_le l v (test' := fun y => test' y.1.2.2) (tie v)).trans (starts test').le)
end Graupel.Keygen.Links.Ending
