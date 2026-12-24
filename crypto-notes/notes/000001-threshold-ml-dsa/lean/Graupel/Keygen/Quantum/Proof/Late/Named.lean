import Graupel.Keygen.Quantum.Statement.Late
import Graupel.Keygen.Quantum.Proof.Reduces
import Graupel.Keygen.Links.Proof.Costs
import Graupel.Keygen.Links.Proof.ManyCosts
/-! # The two games answer calls pointwise, and the two reductions pass calls -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Finset Function Common Common.Threshold Whole Links Links.Counts
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_ite costs_elim costs_drawn costs_via costs_serve costs_call sided)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {a b e Q g : ℕ}

theorem answers_wire : Program.Quantum.Answers (wire Λ T N C loads F) fun x => mark (.inl x) := by
  rintro ((z | _ | _ | _) | z | x | _) ⟨⟨s, c, l⟩, w⟩ hx <;> cases hx
  · exact ⟨.ask (Sum.inl (Sum.inl (Sum.inl z))) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, by
      simp only [wire, front, if_true]; rfl⟩
  · exact ⟨.ask (Sum.inl (Sum.inl (Sum.inr z))) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (Sum.inl (Sum.inr x)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem answers_many : Program.Quantum.Answers (many Λ T N C loads F Q) fun x => shared (.inl x) := by
  rintro (z | _ | _) u hx <;> cases hx
  exact ⟨.ask (Sum.inl z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩

/-! ## The simulator -/
theorem leans_look {Q' : Type} {R' : Q' → Type} {o' : Q' → Bool} (t : Tables Λ) (x) :
    Leans (R' := R') o' ((look C t x).via fun z => .ask (.inr z) .ret) 2 := by
  unfold look; split
  · exact ⟨two_pos, fun _ => ⟨one_pos, fun _ => trivial⟩⟩
  · cases t.com x; exacts [⟨two_pos, fun _ => trivial⟩, trivial]
theorem leans_simulator (x s) (hx : mark x) : ∃ f, Leans (Whole.isOracle T N F) f 2 ∧ (simulator Λ T N C F).host x s = (·, s) <$> f := by
  rcases x with ((z | _ | _ | _) | z | x | _) | _ <;> cases hx
  · exact ⟨.ask (Sum.inl (Sum.inl (Sum.inl (.oracle z)))) .ret, ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩
  · exact ⟨.ask (Sum.inl (Sum.inl (Sum.inr (Sum.inl z)))) .ret, ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩
  · exact ⟨_, leans_look s.2.2 x, rfl⟩
theorem profile_simulator : (simulator Λ T N C F).Profile mark (Whole.isOracle T N F) (max · 2) := fun x s hx => by
  rcases x with ((z | _ | _ | _) | z | x | _) | _ <;> cases hx
  · exact ⟨.ask (Sum.inl (Sum.inl (Sum.inl (.oracle z)))) .ret, rfl, fun _ => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  · exact ⟨.ask (Sum.inl (Sum.inl (Sum.inr (Sum.inl z)))) .ret, rfl, fun _ => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  · refine ⟨_, rfl, fun k => ?_⟩
    unfold look; split
    · exact ⟨show 1 ≤ max k 2 by omega, fun _ => ⟨show 1 ≤ max k 2 - 1 by omega, fun _ => trivial⟩⟩
    · cases s.2.2.com x; exacts [⟨show 1 ≤ max k 2 by omega, fun _ => trivial⟩, trivial]
theorem weighs_look (t : Tables Λ) (x) : Weighs (fun _ => e) (look C t x) (2 * e) := by
  unfold look; split
  · exact ⟨by simp only; omega, fun _ => ⟨by simp only; omega, fun _ => trivial⟩⟩
  · exact costs_elim ⟨by simp only; omega, fun _ => trivial⟩ fun _ => trivial
theorem weighs_fetch (s) (t : Tables Λ) (p) : Weighs (fun _ => e) (fetch N C s t p) (256 * e) := by
  unfold fetch; split
  · exact costs_then (weighs_among (n := e) fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (by omega)
  · exact costs_then (weighs_among fun _ _ => weighs_look ..) (by omega)
  · trivial
theorem weighs_simulated (x d) (hx : ¬ mark x) : Weighs (Counts.ideal a b) (simulated (Λ := Λ) T N C F x d) (a * 3 + b) := by
  obtain ⟨_, s, t⟩ := d
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  · refine ⟨?_, fun _ => trivial⟩
    cases x <;> first | exact absurd rfl hx | exact Nat.le_add_left ..
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact costs_ite (fun _ => trivial) (costs_map (weighs_relay ..))
  · exact ⟨Nat.le_add_left .., fun _ => trivial⟩
/-- A move that is not marked costs three calls of oracles, one message and 256 private calls at most. -/
theorem weighs_simulator (x s) (hx : ¬ mark x) :
    Weighs (sided (Counts.ideal a b) e) ((simulator Λ T N C F).host x s) (a * 3 + b + 256 * e) := by
  have below (x d) (hx : ¬ mark x) : Weighs (sided (Z := Cell) (Counts.ideal a b) e)
      ((simulated (Λ := Λ) T N C F x d).via (R' := Two _ Cell.Ans) fun y => .ask (.inl y) .ret) (a * 3 + b) :=
    costs_via (fun _ => ⟨le_rfl, fun _ => trivial⟩) (weighs_simulated x d hx)
  obtain ⟨n, s, t⟩ := s
  rcases x with (x | z | x | ⟨i, _ | _⟩) | σ
  any_goals exact (below _ _ hx).mono (Nat.le_add_right ..)
  · exact absurd rfl hx
  · exact costs_le (costs_via (w := fun _ => e) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (weighs_fetch ..)) (fun _ => below _ _ hx) (by omega)
  · exact (below (.inr σ) (n, s, t) hx).mono (Nat.le_add_right ..)
theorem passes_simulator : Passes (simulator Λ T N C F) mark (Whole.isOracle T N F) 2 259 1 := by
  refine ⟨leans_simulator, ⟨fun _ => True, fun _ _ _ => trivial, fun x s hx _ => Law.calls_iff.1 ?_, fun _ _ _ => trivial⟩,
    fun _ => True, fun _ _ _ => trivial, fun x s hx _ => Law.calls_iff.1 ?_, fun _ _ _ => trivial⟩
  · refine (weighs_simulator (a := 1) (b := 0) (e := 1) x s hx).calls ?_
    rintro (y | _)
    · simp only [Sum.elim_inl, Counts.ideal]; cases Whole.isOracle T N F y <;> simp
    · exact le_rfl
  · refine (weighs_simulator (a := 0) (b := 1) (e := 0) x s hx).calls ?_
    rintro (y | _)
    · simp only [Sum.elim_inl, Counts.ideal]; cases Whole.isOracle T N F y <;> simp
    · exact le_rfl

/-! ## The guess of the session -/
theorem run_guesser (A : (many Λ T N C loads F Q).Adversary) : (guesser Λ T N C loads F Q g).run A = atRun g A := rfl
theorem leans_guesser (x s) (hx : shared x) : ∃ f, Leans mark f 0 ∧ (guesser Λ T N C loads F Q g).host x s = (·, s) <$> f := by
  rcases x with (((z | z) | z) | _ | _) | _ <;> cases hx
  all_goals exact ⟨_, by exact ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩
/-- The weights a for calls in superposition and b for messages. -/
def rate (a b : ℕ) (x : Links.Call Λ T N F ⊕ Names) : ℕ := if mark x then a else b
theorem weighs_answer (x : Links.Call Λ T N F) (y) :
    Weighs (reads a e e e) ((wire Λ T N C loads F).answer x y) (8960 * a + 385 * e) := by
  obtain ⟨⟨s, c, l⟩, w⟩ := y
  refine costs_map (costs_serve (w := (paid a e e e).weight) weighs_below ?_ w)
  rcases x with x | z | x | ⟨i, o⟩
  · refine costs_ite (fun _ => costs_then (weighs_oracles (fun _ => le_rfl) (weighs_move a x c)) ?_) trivial
    split <;> omega
  · exact ⟨show a ≤ _ by omega, fun _ => trivial⟩
  · exact ⟨show a ≤ _ by omega, fun _ => trivial⟩
  · exact costs_ite (fun _ => trivial) (costs_map (((paid a e e e).rated ..).step (k := a + 257 * e)
      (by simp only [Rates.Fits, paid]; omega) o))
theorem weighs_guesser (x s) (hx : ¬ shared x) :
    Weighs (sided (rate a b) e) ((guesser Λ T N C loads F Q g).host x s) ((8960 * a + b + 385 * e) * (moves x).toNat) := by
  have out (z) : Weighs (sided (rate a b) e) (outside Λ T N F z) (reads a e e e z) := by
    rcases z with ((z | z) | z) | z | z
    iterate 3 exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
  have pass (y : Links.Call Λ T N F ⊕ Names) : rate a b y ≤ (8960 * a + b + 385 * e) * true.toNat := by
    unfold rate; split <;> simp <;> omega
  rcases x with (z | n | ⟨n, x⟩) | σ
  · exact absurd rfl hx
  · trivial
  · refine costs_ite (fun _ => trivial) ?_
    split
    exacts [costs_then (costs_via out (weighs_answer ..)) (by simp [moves]), ⟨pass _, fun _ => trivial⟩, trivial]
  · exact costs_ite (fun _ => trivial) (costs_ite (fun _ => ⟨pass _, fun _ => trivial⟩) fun _ _ => trivial)
theorem passes_guesser : Passes (guesser Λ T N C loads F Q g) shared mark 0 9345 1 := by
  refine ⟨leans_guesser, ⟨fun _ => True, fun _ => trivial, fun x s hx _ => Law.calls_iff.1 ?_, fun _ _ _ => trivial⟩,
    fun _ => True, fun _ => trivial, fun x s hx _ => Law.calls_iff.1 ?_, fun _ _ _ => trivial⟩
  · refine Law.calls_mono ((weighs_guesser (a := 1) (b := 0) (e := 1) x s hx).calls ?_) (by cases moves x <;> simp)
    rintro (y | _)
    · simp only [Sum.elim_inl, rate]; cases mark y <;> simp
    · exact le_rfl
  · refine Law.calls_mono ((weighs_guesser (a := 0) (b := 1) (e := 0) x s hx).calls ?_) (by cases moves x <;> simp)
    rintro (y | _)
    · simp only [Sum.elim_inl, rate]; cases mark y <;> simp
    · exact le_rfl
theorem named : Named := fun _ _ _ _ _ _ _ =>
  ⟨answers_wire, ⟨passes_simulator, profile_simulator⟩, fun _ => ⟨answers_many, fun _ => ⟨run_guesser, passes_guesser⟩⟩⟩
end Graupel.Keygen.Quantum.Late
