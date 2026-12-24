import Graupel.Proof.IdealKeygen.Join
import Graupel.Proof.IdealKeygen.Seeds
import Graupel.Statement.IdealKeygen.Tied
import Quantum.Proof.BaseServe
/-! # Graupel after the ideal key generation: the bounds for tied seeds -/
noncomputable section
namespace Graupel.IdealKeygen.Tied
open Classical Finset Function Common Common.Threshold Quantum
open Graupel.Tamper.Release (Opens Test)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (s : Key) (t : Table)

theorem exchange_calls (x b) : Law.Calls (isOracle F T N) (exchange F T N s t x b) (isOracle F T N x).toNat ∧
    Law.Calls (!isOracle F T N ·) (exchange F T N s t x b) (!isOracle F T N x).toNat := by
  constructor <;> rcases x with ((z | _ | _ | _) | _) | _ <;> (try cases z) <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem exchange_pointwise : Law.Pointwise (isOracle F T N) (isOracle F T N) 1 (exchange F T N s t) := by
  rintro (((z | _ | _ | _) | _) | _) b hx <;> try cases hx
  cases z <;> exact ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
/-- A tree under exchange keeps its counts. -/
theorem caps_exchange {S : Regs} {p : Tree S (Call F T N) (Reply F T N) (Forgery types)} {q d h}
    (u : p.Caps (isOracle F T N) (Law.Plain (isOracle F T N) · 1) q d h) (b) :
    (p.serve (exchange F T N s t) (fun f _ => pure f) b).Caps (isOracle F T N) (Law.Plain (isOracle F T N) · 1) q d h := by
  induction p generalizing b q d h with
  | ret a => trivial
  | draw μ k ih => exact fun c hc => ih c (u c hc) b
  | ask x k ih =>
    exact caps_after.2 (Law.spends_of_calls (exchange_calls F T N s t x b).1 u.1 fun r m l =>
      (ih r.1 (u.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl l)
  | act m op k ih => exact ⟨u.1, fun i => ih i (u.2 i) b⟩
  | layer l f k ih => exact ⟨fun x => plain_served (exchange_pointwise F T N s t) (u.1 x) b, u.2.1, u.2.2.1, ih u.2.2.2 b⟩
theorem alike_exchange {S : Regs} {p : Tree S (Call F T N) (Reply F T N) (Forgery types)} {q d h}
    (u : p.Caps (isOracle F T N) (Law.Plain (isOracle F T N) · 1) q d h) (ψ b) :
    Alike ((p.serve (exchange F T N s t) (fun f _ => pure f) b).shadow ψ) (Prod.fst <$> (p.shadow ψ).serve (exchange F T N s t) b) :=
  (shadow_serve _ u (fun _ => stays_plain (exchange_pointwise F T N s t)) ψ b).symm
theorem calls_exchange {c : Call F T N → Bool} (same : ∀ x b, Law.Calls c (exchange F T N s t x b) (c x).toNat) {α : Type}
    (p : Prog (Call F T N) (Reply F T N) α) : ∀ n b, Law.Calls c p n → Law.Calls c (Prod.fst <$> p.serve (exchange F T N s t) b) n := by
  refine fun n b u => Law.calls_map.2 ?_
  induction p generalizing n b with
  | ret a => trivial
  | draw q k ih => exact fun y m => ih y n b (u y m)
  | ask y k ih =>
    have := Hop.calls_add (same y b) fun r => ih r.1 _ r.2 (u.2 r.1)
    rwa [Nat.add_sub_cancel' u.1] at this
theorem law_alike {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V α} (h : Alike p p') :
    (Env.random ν).law p = (Env.random ν).law p' := congrArg (fun f => PMF.bind _ f) (funext fun W => congrArg _ (h.lawWith_eq _ W))
theorem forge_alike (test) {A A' : Adversary F T N} (h : ∀ x, Alike (A x) (A' x)) : forge F T N C test A = forge F T N C test A' :=
  congrArg (fun p : PMF Prop => (p True).toReal) (law_alike _ (Alike.bind_right _ fun y => Alike.bind_left ((h y.1).serve_left _ _) _))
theorem keeps : Keeps := fun E F T N seeds B q d h M caps sends => by
  have same (x) : Alike ((quantum seeds F T N B).shadow x) (reseeded seeds F T N B.shadow x) :=
    Alike.draw _ fun s _ => alike_exchange F T N s x.1 (caps.2 _) _ _
  exact ⟨⟨caps.1, fun y s _ => caps_exchange F T N s y.1 (caps.2 _) _⟩, fun x => ((same x).calls_iff M).2 fun s _ =>
    calls_exchange F T N s x.1 (fun y b => (exchange_calls F T N s x.1 y b).2) _ _ _ (sends _), same⟩
/-- At each of the two tests, the game on tied seeds lies under the game of Claim for the adversary reseeded. -/
theorem tied_le {seeds} (blind : Blind E) (A : Adversary F T N) {test} (m : test ∈ tests E) :
    forgeTied seeds F T N C test A ≤ forge F T N C Opens (reseeded seeds F T N A) := by
  obtain ⟨e, o, a, -⟩ := reseeds E F T N C seeds A blind
  rcases m with rfl | rfl
  exacts [(e _ o).le, (e _ a).trans_le (answered E F T N C _ Opens)]
theorem unforgeable : Unforgeable := fun E F T N C ε seeds A qH M tn most few pos right blind b test m => by
  obtain ⟨-, -, -, -, n⟩ := reseeds E F T N C seeds A blind
  exact (tied_le F T N C blind A m).trans (IdealKeygen.unforgeable E F T N C ε _ qH M tn most few pos right
    fun x => ⟨(n qH).1 (fun x => (b x).1) x, (n M).2 (fun x => (b x).2) x⟩)
theorem quantumUnforgeable : QuantumUnforgeable := fun E F T N C ε seeds B q d h M tn most few pos right blind caps sends test m => by
  obtain ⟨caps', sends', same⟩ := keeps E F T N seeds B q d h M caps sends
  exact (tied_le F T N C blind _ m).trans ((forge_alike F T N C _ same).ge.trans
    (IdealKeygen.quantumUnforgeable E F T N C ε _ q d h M tn most few pos right caps' sends'))
theorem lifted : Lifted := fun E F T N C seeds B q d h M caps sends =>
  let ⟨caps', sends', _⟩ := keeps E F T N seeds B q d h M caps sends
  Solver.lifted E F T N C _ q d h M caps' sends'
end Graupel.IdealKeygen.Tied
