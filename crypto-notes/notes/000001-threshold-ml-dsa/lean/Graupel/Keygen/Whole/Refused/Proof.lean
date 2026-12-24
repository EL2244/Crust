import Graupel.Keygen.Whole.Refused.Statement
import Graupel.Keygen.Whole.Main
import Graupel.Tamper.Refused.Follows
/-! # Graupel after its key generation, behind the swap -/
noncomputable section
namespace Graupel.Keygen.Whole.Refused.Deaf
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused
open Graupel.Tamper.Refused.Deaf (deaf entries_step)
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
def inner (s : (host T N C loads F).S) : (host T N C loads F).S := (s.1, void s.2.1, s.2.2)
theorem onOracle_map {α β : Type} (f : α → β) (p : Prog Oracle Oracle.Ans α) : onOracle (f <$> p) = f <$> onOracle p := via_map ..
theorem ite_map {Q α β : Type} {R : Q → Type} {c c' : Prop} {i : Decidable c} {i' : Decidable c'} (e : c ↔ c') {a b : Prog Q R β}
    {a' b' : Prog Q R α} {f : α → β} (u : a = f <$> a') (v : b = f <$> b') : @ite _ c i a b = f <$> @ite _ c' i' a' b' := by
  by_cases h : c
  · rw [if_pos h, if_pos (e.1 h), u]
  · rw [if_neg h, if_neg (mt e.2 h), v]
theorem maps {Q α β β' γ : Type} {R : Q → Type} {p : Prog Q R α} {g : α → β} {f : β → γ} {g' : α → β'} {f' : β' → γ}
    (e : ∀ a, f (g a) = f' (g' a)) : f <$> g <$> p = f' <$> g' <$> p := by
  rw [← comp_map, ← comp_map]; exact congrArg (· <$> p) (funext e)
theorem map_one {Q α β γ : Type} {R : Q → Type} {p : Prog Q R α} {f : α → γ} {g' : α → β} {f' : β → γ}
    (e : ∀ a, f a = f' (g' a)) : f <$> p = f' <$> g' <$> p := by
  rw [← comp_map]; exact congrArg (· <$> p) (funext e)
theorem follows : Threshold.Refused.Follows (pass T N F) (host T N C loads F).answer (inner T N C loads F) := fun x s => by
  obtain ⟨s, g, l⟩ := s
  rcases x with (z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | z | ⟨i, r⟩
  · refine (serve_call ..).trans (ite_map Iff.rfl ?_ rfl)
    rw [oracle_void (deaf F T N), onOracle_map]; exact maps fun _ => rfl
  · refine (serve_call ..).trans (ite_map Iff.rfl ?_ rfl)
    rw [step_void (deaf F T N), onOracle_map]
    exact maps fun r => congrArg (fun k => (r.1, s, void r.2, k ++ l)) (entries_step ..)
  · refine (serve_call ..).trans (ite_map Iff.rfl ?_ rfl)
    rw [corrupt_void (deaf F T N), onOracle_map]; exact maps fun _ => rfl
  · exact x.elim
  · rfl
  · refine (serve_call ..).trans (ite_map Iff.rfl rfl (map_one fun r => ?_))
    rcases r with ⟨_ | _ | _, _⟩ <;> rfl
theorem followsIdeal : Threshold.Refused.Follows (swapBeside (pass T N F)) ((host T N C loads F).ideal N C)
    fun s => (s.1, inner T N C loads F s.2) := fun x s => by
  rcases x with x | σ
  · have u := follows T N C loads F x s.2
    rcases x with (z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | z | ⟨i, r⟩
    all_goals
      exact (serve_call ..).trans ((congrArg (_ <$> ·) ((serve_call ..).symm.trans u)).trans (maps fun _ => rfl))
  · exact (serve_call ..).trans (ite_map Iff.rfl rfl rfl)
theorem marks {c : Call T N F ⊕ Names → Bool}
    (h : ∀ i r x, c (.inl (.inl (.step i r (voided x)))) = c (.inl (.inl (.step i r x)))) (x) :
    Law.Calls (R := Tamper.Named (Call.Ans T N F) Names) c (swapBeside (pass T N F) x) (c x).toNat := by
  rcases x with ((z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | z | ⟨i, r⟩) | d
  case inl.inl.step => exact ⟨(congrArg Bool.toNat (h ..)).le, fun _ => trivial⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem init_void : Leaves (fun y => inner T N C loads F y.2 = y.2) (host T N C loads F).init :=
  fun _ _ _ => congrArg (fun g => (_, g, [])) (void_start ..)
theorem ideal_eq {α : Type} (H : Host α) (l : α → H.S → Prog H.Z H.V Prop) :
    Host.ideal N C { H with last := l } = H.ideal N C := by funext x s; cases x <;> rfl
theorem chance_eq {α : Type} (H : Host α) (l : α → H.S → Prog H.Z H.V Prop)
    (pass : (x : H.Q ⊕ Names) → Prog (H.Q ⊕ Names) (Tamper.Named H.R Names) (Tamper.Named H.R Names x)) (φ : H.S → H.S)
    (u : Threshold.Refused.Follows pass (H.ideal N C) fun s => (s.1, φ s.2))
    (v : Leaves (fun y => φ y.2 = y.2) H.init) (w : ∀ a s, l a s = H.last a (φ s)) (A : H.Adversary) :
    Host.chance N C { H with last := l } A = H.chance N C ((swapBy pass).run A) := by
  obtain rfl : l = fun a s => H.last a (φ s) := funext fun a => funext (w a)
  unfold Host.chance
  rw [ideal_eq]
  refine Prog.Same.pr (Proof.same_leaves v fun y e => .of_eq ?_) _
  exact u.same A y.1 (s := (false, y.2)) (congrArg (fun g => (false, g)) e) fun r => H.last r.1 r.2.2
theorem carries : Carries := fun T N C loads _ F A =>
  ⟨chance_eq N C (host T N C loads F) _ _ _ (followsIdeal T N C loads F) (init_void T N C loads F) (fun _ _ => rfl) A,
    fun _ _ h => ⟨calls_swapBy (marks T N F fun _ _ _ => rfl) h.1, calls_swapBy (marks T N F fun _ _ _ => rfl) h.2⟩⟩
theorem unforgeable : Unforgeable := fun T N C loads E F ε A qH M a b c d e f g =>
  (carries T N C loads E F A).1.trans_le
    (Main.unforgeable T N C loads E F ε _ qH M a b c d e f ((carries T N C loads E F A).2 _ _ g))
theorem chance_le {α : Type} (H : Host α) (l : α → H.S → Prog H.Z H.V Prop) (w : ∀ a s, (H.last a s).Le (l a s)) (A : H.Adversary) :
    H.chance N C A ≤ Host.chance N C { H with last := l } A := by
  unfold Host.chance
  rw [ideal_eq N C H l]
  refine Prog.Le.pr (Env.random H.ν) (p := H.init >>= fun y => (A y.1).serve (H.ideal N C) (false, y.2) >>= fun r => H.last r.1 r.2.2)
    (q := H.init >>= fun y => (A y.1).serve (H.ideal N C) (false, y.2) >>= fun r => l r.1 r.2.2) ?_
  exact Prog.Le.bind fun _ => Prog.Le.bind fun r => w r.1 r.2.2
theorem last_le (p : Prop) (l f g) : ((p ∧ ·) <$> onOracle (Graupel.Release.goal F T N l f g)).Le
    ((p ∧ ·) <$> onOracle ((Graupel.Release.goal F T N l).voided f g)) := by
  simp only [onOracle, Graupel.Release.goal, Goal.voided, Model.forged, Model.valid, via_bind, via_pure, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨p, ⟨a, b⟩, c⟩ => ⟨p, ⟨a, Proof.protects_voided b⟩, fun y z => by
    rw [Tamper.Refused.Deaf.released_voided]; exact Proof.new_voided (c y z)⟩
theorem atLeast : Stricter := fun T N C loads _ F A => chance_le N C (host T N C loads F) (strictHost T N C loads F).last
  (fun f s => last_le T N F s.1.stored.isSome s.2.2 f s.2.1) A
end Graupel.Keygen.Whole.Refused.Deaf
