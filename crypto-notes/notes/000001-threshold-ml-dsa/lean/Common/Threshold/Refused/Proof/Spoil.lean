import Common.Threshold.Refused.Statement.Spoil
import Common.Threshold.Refused.Proof.Swapped
import Common.Threshold.Proof.Idle
/-! # The win with no word on commands to reshare, and one command before an output -/
noncomputable section
namespace Common.Threshold.Refused.Spoil
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused Common.Threshold.Refused.Proof
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}
/-- The win with no word on commands to reshare. -/
def Clean (M : Model S) (level : Fin 5) (w : Log S) (f : Forgery τ) : Prop :=
  w.Born f.origin ∧ M.Fit w f.origin ∧ ¬ M.Trivial w w.Approved false f.origin f.msg level
theorem clean_iff {M : Model S} (tol : ∀ c B, M.tolerates c B → #B < c.T) (level) (w : Log S) (f) (v : Prop) :
    ((v ∧ M.Protects w.voided (strictAt level) f.origin) ∧ M.New w.voided w.voided.Approved false level f) ↔ v ∧ Clean M level w f := by
  rw [protects_voided_iff tol, approved_voided]
  refine ⟨fun ⟨⟨a, b, c⟩, n⟩ => ⟨a, b, c, trivial_voided (M := M) (w := w) ▸ n _ .first⟩, fun ⟨a, b, c, n⟩ => ⟨⟨a, b, c⟩, fun h l => ?_⟩⟩
  rw [trivial_voided, line_voided.1 l]; exact n
theorem clean_of {M : Model S} (level) (w : Log S) (f) (p : M.Protects w (strictAt level) f.origin) (n : M.New w w.Approved false level f) :
    Clean M level w f := ⟨p.1, p.2 _ .first, n _ .first⟩
theorem clean_add (M : Model S) (level) (w : Log S) (f) (i r h new aux no) :
    Clean M level (w.add (.step i r (.inl (.reshare h new aux)) no [])) f ↔ Clean M level w f := by
  have k (w : Log S) : Clean M level (w.heeded no) f ↔ Clean M level w f := by
    simp only [Clean, born_heeded, fit_heeded, trivial_heeded, approved_heeded]
  rw [← k, heeded_add, if_pos ⟨rfl, rfl⟩, k]
theorem spoil_same (M : Model S) {no} (never : S.NeverReshares no) (C) (win : Goal S α) (a : α) (i h new aux)
    (keep : ∀ g : Config S, win a { g with log := g.log.add (.step i 0 (.inl (.reshare h new aux)) no []) } = win a g) (E) :
    M.adv E C win (spoil i h new aux a) = M.adv E C win (fun _ => pure a) := by
  unfold Model.adv Model.game Model.play
  refine Prog.Same.pr ?_ E
  simp only [LawfulMonad.bind_assoc]
  refine Prog.Same.right _ fun d => ?_
  generalize e : (⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩ : Config S) = g
  show ((M.answer (.step i 0 (.inl (.reshare h new aux))) g >>= fun y => pure (a, y.2)) >>= fun y => win y.1 y.2).Same (win a g)
  rw [answer_step]
  split_ifs
  · refine Prog.Same.trans (.of_eq ?_) (Prog.Same.sample_const S.coins (win a g))
    simp only [LawfulMonad.bind_assoc, Config.step, pure_bind]
    refine congrArg _ (funext fun c => ?_)
    refine Eq.trans ?_ (keep g)
    rw [never]
    show win a ⟨_, update g.state i (g.state i), _⟩ = _
    rw [update_eq_self]
  · exact .refl _
theorem spoil_zero (M : Model S) {no} (never : S.NeverReshares no) (C : Finset τ.Id) (win : Goal S α) (a : α) (i h new aux) (hi : i ∉ C)
    (al : ∀ w, M.allows w i 0 (.inl (.reshare h new aux)))
    (needs : ∀ g : Config S, g.log.Started i 0 (.reshare h new aux) → Leaves (fun v => ¬ v) (win a g)) (E) :
    M.adv E C win (spoil i h new aux a) = 0 := by
  refine Common.Threshold.Witness.Idle.pr_zero _ _ ?_
  unfold Model.game Model.play
  simp only [LawfulMonad.bind_assoc]
  refine Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun d _ => ?_
  generalize e : (⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩ : Config S) = g
  show Leaves _ ((M.answer (.step i 0 (.inl (.reshare h new aux))) g >>= fun y => pure (a, y.2)) >>= fun y => win y.1 y.2)
  rw [answer_step, if_pos ⟨by subst e; simpa [Log.Corrupt] using hi, al _, fun _ t ⟨o, n, m⟩ => by subst e; simp at m⟩]
  simp only [LawfulMonad.bind_assoc, Config.step, pure_bind]
  intro c
  show Leaves _ (Prog.serve _ (S.step i 0 (.inl (.reshare h new aux)) c (g.state i)) g.shared >>= _)
  rw [never]
  exact needs ⟨g.log.add (.step i 0 (.inl (.reshare h new aux)) no []), update g.state i (g.state i), g.shared⟩ ⟨_, _, List.mem_cons_self ..⟩
theorem lost_zero (M : Model S) (tol : ∀ c B, M.tolerates c B → #B < c.T) (w : Log S) (h : Holding τ) (l aux) (i : τ.Id) (r)
    (mem : S.card w.pub i ∈ h.com.parties) (s : w.Started i r (.reshare h ⟨0, ∅, l⟩ aux)) : ¬ M.Protects w false h :=
  fun p => Nat.not_lt_zero _ (tol _ _ (p.2 ⟨h.key, ⟨0, ∅, l⟩⟩ (.next .first ⟨aux, by rw [if_neg (by simp)]; exact ⟨_, mem, i, rfl, r, s⟩⟩)))
theorem via_form {Q : Type} {R : Q → Type} (M : Model S) (k : (x : O) → Prog Q R (RO x)) (level f) (c : Config S) :
    (M.unapproved level f c).via k = (S.verify c.log.pub f.origin.key f.msg f.sig).via k >>= fun v =>
      pure ((v ∧ M.Protects c.log (strictAt level) f.origin) ∧ M.New c.log c.log.Approved false level f) := by
  simp only [Model.unapproved, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, Witness.Pg.via_bind]; rfl
end Common.Threshold.Refused.Spoil
