import Graupel.Keygen.Links.Refused.Statement
import Graupel.Keygen.Links.Main
import Graupel.Keygen.Whole.Refused.Proof
import Common.Threshold.Refused.Proof.Order
/-! # Key generation on real messages, behind the swap -/
noncomputable section
namespace Graupel.Keygen.Links.Refused.Proof
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused Whole
open Graupel.Tamper.Refused.Deaf (deaf entries_step)
open Graupel.Keygen.Whole.Refused.Deaf (ite_map maps map_one ideal_eq)
variable (Λ : Tools) (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
def floor (s : Floor Λ T N F) : Floor Λ T N F := (s.1, void s.2.1, s.2.2)
def inner (s : (wire Λ T N C loads F).S) : (wire Λ T N C loads F).S := (floor Λ T N F s.1, s.2)
theorem onOracles_map {α β : Type} (f : α → β) (p : Prog Oracle Oracle.Ans α) : onOracles Λ (f <$> p) = f <$> onOracles Λ p := via_map ..
theorem follows_front : Threshold.Refused.Follows (pass Λ T N F) (front Λ T N C loads F) (floor Λ T N F) := fun x s => by
  obtain ⟨s, g, l⟩ := s
  rcases x with (z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | z | y | ⟨i, o⟩
  · refine (serve_call ..).trans (ite_map Iff.rfl ?_ rfl)
    rw [oracle_void (deaf F T N), onOracles_map]; exact maps fun _ => rfl
  · refine (serve_call ..).trans (ite_map Iff.rfl ?_ rfl)
    rw [step_void (deaf F T N), onOracles_map]
    exact maps fun r => congrArg (fun k => (r.1, s, void r.2, k ++ l)) (entries_step ..)
  · refine (serve_call ..).trans (ite_map Iff.rfl ?_ rfl)
    rw [corrupt_void (deaf F T N), onOracles_map]; exact maps fun _ => rfl
  · exact x.elim
  · rfl
  · exact (serve_call ..).trans (map_one fun _ => rfl)
  · refine (serve_call ..).trans (ite_map Iff.rfl rfl (map_one fun r => ?_))
    rcases r with ⟨_, _ | _, _⟩ <;> rfl
theorem map_three {Q α β β' γ : Type} {R : Q → Type} {p : Prog Q R α} {f : α → γ} {g : α → β} {g' : β → β'} {f' : β' → γ}
    (e : ∀ a, f a = f' (g' (g a))) : f <$> p = f' <$> g' <$> g <$> p := by
  rw [← comp_map, ← comp_map]; exact congrArg (· <$> p) (funext e)
theorem followsIdeal : Threshold.Refused.Follows (swapBeside (pass Λ T N F)) ((wire Λ T N C loads F).ideal N C)
    fun s => (s.1, inner Λ T N C loads F s.2) := fun x s => by
  rcases x with x | σ
  · have u := follows_front Λ T N C loads F x s.2.1
    rcases x with (z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | z | y | ⟨i, o⟩
    all_goals
      refine (serve_call ..).trans ?_
      refine (congrArg (fun p => _ <$> _ <$> Prog.serve (below Λ N C) p s.2.2) ((serve_call ..).symm.trans u)).trans ?_
      simp only [Host.ideal, wire, serve_map, Functor.map_map]
      first | rfl | exact map_three fun _ => rfl
  · exact (serve_call ..).trans (ite_map Iff.rfl rfl rfl)
theorem marks {c : Call Λ T N F ⊕ Names → Bool}
    (h : ∀ i r x, c (.inl (.inl (.step i r (voided x)))) = c (.inl (.inl (.step i r x)))) (x) :
    Law.Calls (R := Tamper.Named (Call.Ans Λ T N F) Names) c (swapBeside (pass Λ T N F) x) (c x).toNat := by
  rcases x with ((z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | z | y | ⟨i, r⟩) | d
  case inl.inl.step => exact ⟨(congrArg Bool.toNat (h ..)).le, fun _ => trivial⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem host_eq {α : Type} (H : Host α) (l : α → H.S → Prog H.Z H.V Prop)
    (pass : (x : H.Q ⊕ Names) → Prog (H.Q ⊕ Names) (Tamper.Named H.R Names) (Tamper.Named H.R Names x)) (φ : H.S → H.S)
    (u : Threshold.Refused.Follows pass (H.ideal N C) fun s => (s.1, φ s.2)) (y) (v : H.init = pure y) (e : φ y.2 = y.2)
    (w : ∀ a s, l a s = H.last a (φ s)) (A : H.Adversary) :
    Host.game { H with last := l } N C A = H.game N C ((swapBy pass).run A) := by
  obtain rfl : l = fun a s => H.last a (φ s) := funext fun a => funext (w a)
  unfold Host.game
  rw [ideal_eq]
  dsimp only
  rw [v, pure_bind, pure_bind]
  exact u.same A y.1 (s := (false, y.2)) (congrArg (fun g => (false, g)) e) fun r => H.last r.1 r.2.2
theorem host_le {α : Type} (H : Host α) (l : α → H.S → Prog H.Z H.V Prop) (w : ∀ a s, (H.last a s).Le (l a s)) (A : H.Adversary) :
    (H.game N C A).Le (Host.game { H with last := l } N C A) := by
  unfold Host.game
  rw [ideal_eq N C H l]
  exact Prog.Le.bind fun _ => Prog.Le.bind fun r => w r.1 r.2.2
theorem game_eq (A : Adversary Λ T N C loads F) : (strictWire Λ T N C loads F).game N C A = opened (swapped A) :=
  host_eq N C (wire Λ T N C loads F) _ _ _ (followsIdeal Λ T N C loads F) _ rfl
    (congrArg (fun g => ((_, g, []), _)) (void_start ..)) (fun _ _ => rfl) A
theorem goal_le (l f g) : (Graupel.Release.goal F T N l f g).Le ((Graupel.Release.goal F T N l).voided f g) := by
  simp only [Graupel.Release.goal, Goal.voided, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, Threshold.Refused.Proof.protects_voided b⟩, fun y z => by
    rw [Tamper.Refused.Deaf.released_voided]; exact Threshold.Refused.Proof.new_voided (c y z)⟩
theorem game_le (A : Adversary Λ T N C loads F) : (opened A).Le ((strictWire Λ T N C loads F).game N C A) :=
  host_le N C (wire Λ T N C loads F) (strictWire Λ T N C loads F).last (fun _ _ => le_and _ (le_via _ (goal_le T N F _ _ _))) A
theorem keyed_le {O : Type} {RO : O → Type} {X X' : Reader Λ Λ.Name Λ.Hist RO Prop} (h : X.Le X') (W : Env O RO) :
    keyed X W ≤ keyed X' W := by
  have a : (hashing X).Le (hashing X') := le_via _ h
  have b : (toPair X).Le (toPair X') := le_serve _ (le_via _ a) _
  exact Prog.Le.pr W (le_serve _ b _)
theorem counted {A : Adversary Λ T N C loads F} {qH q M} (h : Counted A qH q M) : Counted (swapped A) qH q M :=
  ⟨calls_swapBy (marks Λ T N F fun _ _ _ => rfl) h.1, calls_swapBy (marks Λ T N F fun _ _ _ => rfl) h.2.1,
    calls_swapBy (marks Λ T N F fun _ _ _ => rfl) h.2.2⟩
theorem carries : Carries := fun Λ T N C loads _ F A => by
  refine ⟨?_, keyed_le Λ (game_le Λ T N C loads F A) _, fun _ _ _ => counted Λ T N C loads F⟩
  unfold stricter forgery
  rw [game_eq]
theorem unforgeable : Unforgeable := fun Λ T N C loads E F A qH q M h ε a b c d e f =>
  (carries Λ T N C loads E F A).1.trans_le
    (Main.unforgeable Λ T N C loads E F _ qH q M ((carries Λ T N C loads E F A).2.2 _ _ _ h) ε a b c d e f)
end Graupel.Keygen.Links.Refused.Proof
