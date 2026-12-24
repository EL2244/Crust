import Graupel.Keygen.Quantum.Statement.Ideal
import Graupel.Keygen.Quantum.Proof.Reduces
import Graupel.Keygen.Whole.Proof.Costs
import Graupel.Proof.IdealKeygen.Tied
/-! # The reduction to the game after the ideal key generation passes calls -/
noncomputable section
namespace Graupel.Keygen.Quantum.Ideal
open Classical Common Common.Threshold Common.Hop Whole _root_.Quantum
open Whole.Counting
open IdealKeygen.Tied (exchange_calls exchange_pointwise)
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)

instance (z : Oracle) : Nonempty z.Ans := ⟨z.dist.support_nonempty.some⟩
instance (z : Stream) : Nonempty z.Ans := ⟨z.dist.support_nonempty.some⟩
instance : (x : Move (scheme F T N)) → Nonempty x.Reply
  | .oracle _ => inferInstanceAs (Nonempty (Oracle.Ans _)) | .step .. | .corrupt _ | .ideal .. => ⟨none⟩
instance : (x : Whole.Call T N F ⊕ Names) → Nonempty (Tamper.Named (Whole.Call.Ans T N F) Names x)
  | .inl (.inl _) | .inl (.inr (.inl _)) => inferInstance | .inl (.inr (.inr _)) => ⟨none⟩ | .inr _ => ⟨()⟩
instance : (x : IdealKeygen.Call F T N) → Nonempty (IdealKeygen.Reply F T N x)
  | .inl (.inl _) => inferInstance | .inl (.inr _) => ⟨()⟩ | .inr _ => ⟨none⟩
instance : Nonempty (Forgery types) := ⟨⟨⟨⟨0, 0, 0⟩, committee 0 0⟩, [], [], 0, fun _ => false⟩⟩

/-! ## The two layers -/
theorem either {β : Type 1} {P : β → Prop} {c : Prop} {_ : Decidable c} {a b : β} (u : P a) (v : P b) : P (if c then a else b) := by
  split <;> assumption
theorem routine (x s) (hx : isOracle T N F x) : ∃ f, (toIdeal T N C loads F).host x s = (·, s) <$> f ∧
    Leans (IdealKeygen.isOracle F T N) f 1 ∧ ∀ k, Weigh (IdealKeygen.isOracle F T N) k f (max k 1) := by
  obtain ⟨K, named, s⟩ := s
  rcases x with ((z | _ | _ | _) | (ω | ω | ω) | _) | _ <;> try cases hx
  · exact ⟨.ask (.inl (.inl (.inl (.oracle z)))) .ret, congrArg (_ <$> ·) (if_pos trivial), ⟨rfl, fun r => ⟨r, rfl⟩⟩,
      fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  all_goals exact ⟨_, rfl, either (P := fun f => Leans (IdealKeygen.isOracle F T N) f 1 ∧ ∀ k, Weigh (IdealKeygen.isOracle F T N) k f (max k 1))
    ⟨trivial, fun _ => trivial⟩ ⟨⟨one_pos, fun _ => trivial⟩, fun k => ⟨le_max_right .., fun _ => trivial⟩⟩⟩
theorem profile_toIdeal : (toIdeal T N C loads F).Profile (isOracle T N F) (IdealKeygen.isOracle F T N) (max · 1) := fun x s hx =>
  let ⟨f, e, _, w⟩ := routine T N C loads F x s hx; ⟨f, e, w⟩
theorem message_calls (x s) (hx : ¬ isOracle T N F x) :
    Law.Calls (onBelow (IdealKeygen.isOracle F T N)) ((toIdeal T N C loads F).host x s) 3 ∧
    Law.Calls (onBelow (!IdealKeygen.isOracle F T N ·)) ((toIdeal T N C loads F).host x s) 1 := by
  have a := host_calls T N C loads F (c := IdealKeygen.isOracle F T N) (k := 1) (k' := 3) (j := 0) (fun _ => le_rfl) (fun _ => le_rfl)
    le_rfl (fun x => by cases x <;> simp [Move.isOracle]) x s
  have b := host_calls T N C loads F (c := (!IdealKeygen.isOracle F T N ·)) (k := 0) (k' := 1) (j := 1) (fun _ => le_rfl) (fun _ => le_rfl)
    le_rfl (fun x => by cases x <;> simp [Move.isOracle]) x s
  rw [if_neg hx] at a b
  exact ⟨a, b⟩
theorem passes_toIdeal : Passes (toIdeal T N C loads F) (isOracle T N F) (IdealKeygen.isOracle F T N) 1 3 1 := by
  refine ⟨fun x s hx => let ⟨f, e, l, _⟩ := routine T N C loads F x s hx; ⟨f, l, e⟩, ⟨fun _ => True, fun y => ?_, fun x s hx _ => ?_, fun _ _ _ => trivial⟩,
    fun _ => True, fun y => Law.calls_iff.1 (first_calls T N C loads F (fun _ => le_rfl) y),
    fun x s hx _ => Law.calls_iff.1 (message_calls T N C loads F x s hx).2, fun _ _ _ => trivial⟩ <;> refine Law.calls_iff.1 ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _
    exact dite_calls (fun _ => ⟨Nat.zero_le _, fun _ _ _ => trivial⟩) fun _ _ _ => trivial
  obtain ⟨K, named, s⟩ := s
  rcases x with ((z | _ | _ | _) | z | ⟨i, r⟩) | σ <;> try exact absurd rfl hx
  iterate 3 exact Law.calls_map.2 (calls_ite (calls_call _ (Nat.zero_le _)) trivial)
  · refine calls_ite trivial (calls_le (m := 0) (calls_via (k := 1) (step_calls T N C loads s i r) fun z => ?_) (fun y => ?_) le_rfl)
    · rcases z with z | (ω | ω | ω)
      · exact calls_one _
      all_goals exact calls_ite trivial (calls_one _)
    · exact calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial
  · trivial
theorem reseed_calls {c : IdealKeygen.Call F T N → Bool} {b : Empty → Bool}
    (same : ∀ s t x b, Law.Calls c (IdealKeygen.exchange F T N s t x b) (c x).toNat) (x u) :
    Law.Calls (Sum.elim c b) ((reseed T N F).host x u) (c x).toNat :=
  Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (same _ _ x _) fun y => ⟨(one_mul _).ge, fun _ => trivial⟩) (one_mul _).le)
theorem reseed_routine (x u) (hx : IdealKeygen.isOracle F T N x) : ∃ f, (reseed T N F).host x u = (·, u) <$> f ∧
    Leans (IdealKeygen.isOracle F T N) f 0 ∧ ∀ k, Weigh (IdealKeygen.isOracle F T N) k f k := by
  rcases x with ((z | _ | _ | _) | _) | _ <;> try cases hx
  have pass (y : Oracle) (e : y.Ans = z.Ans) : Leans (IdealKeygen.isOracle F T N) (.ask (.inl (.inl (.inl (.oracle y)))) fun r => .ret (cast e r) :
      Prog (_ ⊕ Empty) (Two (IdealKeygen.Reply F T N) Nothing) _) 0 ∧ ∀ k, Weigh (IdealKeygen.isOracle F T N) k
      (.ask (.inl (.inl (.inl (.oracle y)))) fun r => .ret (cast e r) : Prog (_ ⊕ Empty) (Two (IdealKeygen.Reply F T N) Nothing) _) k :=
    ⟨⟨rfl, fun r => ⟨_, rfl⟩⟩, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  cases z <;> first
    | exact ⟨_, rfl, pass (.halvesSk (Equiv.swap u.1.1 u.1.2.seed _)) rfl⟩
    | exact ⟨_, rfl, pass (.halvesOk (Equiv.swap u.1.1 u.1.2.seed _)) rfl⟩
    | exact ⟨_, rfl, pass _ rfl⟩
theorem passes_reseed : Passes (reseed T N F) (IdealKeygen.isOracle F T N) (IdealKeygen.isOracle F T N) 0 0 1 := by
  refine ⟨fun x s hx => let ⟨f, e, l, _⟩ := reseed_routine T N F x s hx; ⟨f, l, e⟩,
    ⟨fun _ => True, fun _ _ _ => trivial, fun x s hx _ => Law.calls_iff.1 ?_, fun _ _ _ => trivial⟩,
    fun _ => True, fun _ _ _ => trivial, fun x s hx _ => Law.calls_iff.1 ?_, fun _ _ _ => trivial⟩
  · exact Law.calls_mono (reseed_calls T N F (fun s t x b => (exchange_calls F T N s t x b).1) x s) (by simp [hx])
  · exact Law.calls_mono (reseed_calls T N F (fun s t x b => (exchange_calls F T N s t x b).2) x s) (Bool.toNat_le _)
theorem profile_front : (front T N C loads F).Profile (isOracle T N F) (IdealKeygen.isOracle F T N) (max · 1) :=
  Pass.profile_comp (c' := id) (profile_toIdeal T N C loads F) fun x s hx => let ⟨f, e, _, w⟩ := reseed_routine T N F x s hx; ⟨f, e, w⟩

/-! ## The second layer is the reduction of the classical claim -/
theorem aside_inl {Q β : Type} {R : Q → Type} (ν) (p : Prog Q R β) (T) :
    Prod.fst <$> (p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Empty) (Two R Nothing) _)).serve (keeps ν) T = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem run_reseed (A : IdealKeygen.Adversary F T N) : (reseed T N F).run A = IdealKeygen.reseeded seeds F T N A := funext fun y => by
  refine Eq.trans (congrArg (fun p => Prod.fst <$> Prog.serve (keeps _) p _) ?_) (aside_inl _ _ _)
  refine congrArg (Prog.draw _) (funext fun s => ?_)
  have (p : Prog _ (IdealKeygen.Reply F T N) (Forgery types)) (b) : (p.serve (reseed T N F).host ((s, y.1), b) >>= fun r => pure r.1) =
      (Prod.fst <$> p.serve (IdealKeygen.exchange F T N s y.1) b).via fun y => .ask (.inl y) .ret := by
    induction p generalizing b with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun c => ih c b)
    | ask x k ih =>
      refine (Law.bind_assoc ..).trans ((Law.map_bind ..).trans (.trans ?_ (congrArg _ (Law.bind_assoc ..).symm)))
      exact (congrArg _ (funext fun r : _ × IdealKeygen.Bodies => ih r.1 r.2)).trans (Common.via_bind _ (IdealKeygen.exchange F T N s y.1 x b) _).symm
  exact this _ _
theorem named : Named := fun T N C loads _ F =>
  ⟨fun _ => (composes ..).trans (run_reseed T N F _), (passes_toIdeal T N C loads F).comp (passes_reseed T N F)⟩
end Graupel.Keygen.Quantum.Ideal
