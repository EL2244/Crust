import Rep3.Spec.QuantumComposition
import Potluck.Quantum.LiftStatic
/-! A quantum adversary against an unbounded classical one that acts as it does, and against one that has the same paths. -/
namespace Faest.Rep3.E2E.QLift
open Prog hiding pure bind
open Faest.Quantum
open Faest.Quantum.Lift (qProbWith_eq ev_ex b2r_ind)
variable {S S' : Sig} {m d : Nat} {α β σ : Type}

section acts
variable {H : Fn m} {dead : α → Prop} {ψ : QState d} {p : QProg S m d α} {P : Prog S α}

theorem acts_lift (a : Lift.Acts H dead ψ p P) (g : (q : S.Q) → Prog S' (S.R q)) : Lift.Acts H dead ψ (p.lift g) (P.lift g) := fun σ h s F hF => by
  have e : (p.lift g).simulate h (fun _ _ => none) s = p.simulate (fun q s => (g q).simulate h s) (fun _ _ => none) s := by
    clear a
    induction p generalizing s <;> simp only [QProg.lift, QProg.simulate, QProg.simulate_bind, QProg.simulate_ofProg, *]
  rw [e, simulate_lift]; exact a _ _ s F hF

theorem ev_zero {X : Prog (RO m) α} {F : α → Rat} (h : All (F · = 0) X) : X.ev H F = 0 := by
  induction X with
  | pure a => exact h
  | unif n k ih => exact (avg_congr fun i => ih i (h i)).trans (avg_const 0)
  | query q k ih => exact ih _ (h _)

theorem acts_tail (a : Lift.Acts H dead ψ p P) (f : α → Prog S β) {dead' : β → Prop} (hf : ∀ x, dead x → All dead' (f x)) :
    Lift.Acts H dead' ψ (p.bind fun x => .ofProg (f x)) (P.bind f) := fun σ h s F hF => by
  simp only [QProg.simulate_bind, simulate_bind, runK_bind, ev_bind, QProg.simulate_ofProg, runK_ofProg, Prog.ev_mul_right]
  exact a σ h s _ fun r e => ev_zero (((hf _ e).simulate h r.2).mono hF)

theorem acts_probWith {p : QProg (RO m) m d Bool} {P} (a : Lift.Acts H (· = false) (qinit d) p P) :
    qProbWith H p = qnorm (qinit d) * probWith H P := by
  have e : p.simulate (fun q (s : Unit) => (ask q).bind fun r => .pure (r, s)) (fun _ _ => none) () = p.bind fun x => .pure (x, ()) := by
    clear a
    induction p with
    | query q k ih => exact congrArg (QProg.query q) (funext ih)
    | _ => simp only [QProg.simulate, QProg.bind, Option.getD_none, *]
  have := a Unit (fun q s => (ask q).bind fun r => .pure (r, s)) () (fun r => b2r r.1) fun r h => by rw [h]; rfl
  rw [e, simulate_forward, lift_id, runK_bind, ev_bind] at this
  rw [qProbWith_eq, Thr.probWith_eq, ← ev_ex, ← b2r_ind]; exact this

theorem probWith_closed (P : Prog Sig.empty Bool) (g) : probWith H (P.lift g) = P.prob := by
  unfold probWith
  rw [lift_lift]; congr 1
  exact (congrArg P.lift (funext fun q => Empty.elim q)).trans (lift_id P)

theorem acts_prob {p : QProg Sig.empty m d Bool} {P} (a : Lift.Acts H (· = false) (qinit d) p P) :
    quantumProb H p = qnorm (qinit d) * P.prob := by
  rw [quantumProb, acts_probWith (acts_lift a _), probWith_closed]

theorem acts_ofProg (P : Prog S α) : Lift.Acts H dead ψ (.ofProg P) P := fun σ h s F _ => by
  rw [QProg.simulate_ofProg, runK_ofProg, Prog.ev_mul_right, Rat.mul_comm]

theorem acts_run (a : Lift.Acts H dead ψ p P) (g : Handler S S' σ) (s : σ) :
    Lift.Acts H dead ψ ((p.against g s).bind (.pure ·.1)) ((P.simulate g s).bind (.pure ·.1)) := (a.simulate g s).map (·.1) fun _ h => h

end acts

theorem staticGame_eq {G : Group} (E : Static.Setup G) {H} {A : Static.QuantumForger G} {B : Static.Forger G}
    (hB : ∀ pk l, Lift.Acts H (·.2 = []) (qinit A.d) (A.run pk l) (B pk l)) (F strong) :
    qProbWith H (Static.quantumGame E F strong A) = qnorm (qinit A.d) * probWith H (Static.game E F strong B) := by
  have a : Lift.Acts H (·.2.1.2 = []) (qinit A.d) (Static.quantumPlay E A) (Static.play E B) :=
    Lift.Acts.after G.C.keyGen fun kp => Lift.Acts.after (Static.hashing (G.C.label kp.2)) fun lbl => Lift.Acts.after (G.deal ⟨kp.1⟩) fun sh =>
      ((hB kp.2 (E.leak sh)).simulate (Static.oracles E kp.1 kp.2 lbl sh) {}).map (fun r => (kp.2, r.1, Static.Glue.view E r.2)) fun _ h => h
  have b : Lift.Acts H (· = false) (qinit A.d) (Static.quantumExperiment E strong A) (Static.experiment E strong B) := by
    refine acts_tail a _ ?_
    rintro ⟨pk, ⟨msg, σs⟩, s⟩ (rfl : σs = [])
    exact all_bind.2 (all_of_forall (fun _ => by simp) _)
  exact acts_probWith (acts_run b _ _)

section game
variable (D : Scenario) (M : Simulation D.C) {A : QuantumAdversary D.C} {B : Adversary D.C}
  (hB : ∀ start, Lift.Acts D.H (·.2 = []) (qinit A.d) (A.run start) (B start))
include hB

theorem acts_experiment (strong) : Lift.Acts D.H (· = false) (qinit A.d) (D.quantumExperiment strong A) (D.experiment strong B) :=
  Lift.Acts.after D.drawOwner fun o => (((hB _).simulate (D.parties o) {}).simulate (keys D.C) []).map
    (fun r => D.wins o strong r.1.1 r.1.2) fun r (h : r.1.1.2 = []) => by simp [Scenario.wins, h]

theorem advantage_eq (strong) : D.quantumAdvantage strong A = qnorm (qinit A.d) * D.advantage strong B :=
  acts_prob (acts_run (acts_experiment D hB strong) _ _)

theorem distinguisher_eq (strong g) : quantumProb D.H ((D.quantumDistinguisher M strong A).lift (S := Streams) g) =
    qnorm (qinit A.d) * ((D.distinguisher M strong B).lift (S := Streams) g).prob :=
  acts_prob (acts_lift (acts_run (acts_experiment D hB strong) _ _) g)

theorem forger_eq (strong) : qProbWith D.H (Static.quantumGame D.setup D.prf strong (D.quantumForger M A)) =
    qnorm (qinit A.d) * probWith D.H (Static.game D.setup D.prf strong (D.forger M B)) :=
  staticGame_eq D.setup (A := D.quantumForger M A) (B := D.forger M B) (fun _ _ => Lift.Acts.after _ fun _ => acts_run (hB _) _ _) _ _

end game

/-! ## Paths -/

/-- The classical program that tosses a coin for each measurement. -/
def shadow : QProg S m d α → Prog S α
  | .pure a => .pure a
  | .unif n k => .unif n fun i => shadow (k i)
  | .query q k => .query q fun r => shadow (k r)
  | .measure _ k => .unif 1 fun i => shadow (k (i == 0))
  | .gate _ _ k | .qquery _ _ _ k => shadow k

theorem shadow_bind (p : QProg S m d α) (f : α → QProg S m d β) : shadow (p.bind f) = (shadow p).bind fun a => shadow (f a) := by
  induction p <;> simp only [shadow, QProg.bind, Prog.bind, *]
theorem shadow_ofProg (P : Prog S α) : shadow (.ofProg P : QProg S m d α) = P := by
  induction P <;> simp only [shadow, QProg.ofProg, *]
theorem shadow_simulate (h : Handler S S' σ) (ov) (p : QProg S m d α) (s) : shadow (p.simulate h ov s) = (shadow p).simulate h s := by
  induction p generalizing s <;> simp only [shadow, QProg.simulate, Prog.simulate, shadow_bind, shadow_ofProg, *]

theorem shadow_atMost {c : S.Q → Bool} {p : QProg S m d α} {n} : (shadow p).AtMost c n ↔ p.AtMost c (fun _ => false) n := by
  induction p generalizing n with
  | measure b k ih =>
    simp only [shadow, Prog.AtMost, QProg.AtMost, ih]
    exact ⟨fun h r => by cases r; exact h 1; exact h 0, fun h _ => h _⟩
  | _ => simp [shadow, Prog.AtMost, QProg.AtMost, *]

variable (D : Scenario) (M : Simulation D.C) (A : QuantumAdversary D.C)

theorem shadow_distinguisher (strong) : shadow (D.quantumDistinguisher M strong A) = D.distinguisher M strong fun s => shadow (A.run s) := by
  simp only [Scenario.quantumDistinguisher, Scenario.quantumExperiment, Scenario.distinguisher, Scenario.experiment, shadow_bind,
    shadow_ofProg, shadow_simulate, shadow, bind_eq, pure_eq]

theorem shadow_forger (pk l) : shadow ((D.quantumForger M A).run pk l) = D.forger M (fun s => shadow (A.run s)) pk l := by
  simp only [Scenario.quantumForger, Scenario.forger, shadow_bind, shadow_ofProg, shadow_simulate, shadow, bind_eq, pure_eq]

end Faest.Rep3.E2E.QLift
