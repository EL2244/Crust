import Common.Threshold.Refused.Proof.BearingChannels
import Common.Threshold.Refused.Proof.BearingJudge
import Common.Channels.Statement.Apart
import Common.Channels.Statement.Exchanged
/-! # Two programs with one tree, whose results are related -/
noncomputable section
namespace Common.Threshold.Refused.Proof
open Classical Common Common.Threshold Common.Channels
variable {Q Q' α β γ δ σ : Type} {R : Q → Type} {R' : Q' → Type}
inductive Paired (T : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : T a b → Paired T (.ret a) (.ret b)
  | draw {ι : Type} (q : PMF ι) {k k'} : (∀ x, Paired T (k x) (k' x)) → Paired T (.draw q k) (.draw q k')
  | ask (x : Q) {k k'} : (∀ r, Paired T (k r) (k' r)) → Paired T (.ask x k) (.ask x k')
namespace Paired
variable {T : α → β → Prop} {U : γ → δ → Prop} {p : Prog Q R α} {p' : Prog Q R β}
theorem bind (h : Paired T p p') {f : α → Prog Q R γ} {g : β → Prog Q R δ} (k : ∀ a b, T a b → Paired U (f a) (g b)) :
    Paired U (p >>= f) (p' >>= g) := by
  induction h with
  | ret t => exact k _ _ t
  | draw q _ ih => exact .draw q ih
  | ask x _ ih => exact .ask x ih
theorem refl (p : Prog Q R α) : Paired Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw q k ih => exact .draw q ih
  | ask x k ih => exact .ask x ih
theorem right (p : Prog Q R α) {f : α → Prog Q R γ} {g : α → Prog Q R δ} (k : ∀ a, Paired U (f a) (g a)) :
    Paired U (p >>= f) (p >>= g) := (refl p).bind fun a _ e => e ▸ k a
theorem map (h : Paired T p p') {f : α → γ} {g : β → δ} (k : ∀ a b, T a b → U (f a) (g b)) : Paired U (f <$> p) (g <$> p') :=
  h.bind fun _ _ t => .ret (k _ _ t)
theorem via (h : Paired T p p') (r : (x : Q) → Prog Q' R' (R x)) : Paired T (p.via r) (p'.via r) := by
  induction h with
  | ret t => exact .ret t
  | draw q _ ih => exact .draw q ih
  | ask x _ ih => exact right (r x) ih
theorem serve (h : Paired T p p') (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Paired (fun r r' => T r.1 r'.1 ∧ r.2 = r'.2) (p.serve g s) (p'.serve g s) := by
  induction h generalizing s with
  | ret t => exact .ret ⟨t, rfl⟩
  | draw q _ ih => exact .draw q fun x => ih x s
  | ask x _ ih => exact right (g x s) fun r => ih r.1 r.2
theorem served (h : Paired T p p') (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Paired T (Prod.fst <$> p.serve g s) (Prod.fst <$> p'.serve g s) := (h.serve g s).map fun _ _ t => t.1
/-- A host that may also void the win by its state. -/
theorem gated {p p' : Prog Q R Prop} (h : Paired (· → ·) p p') (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) (P : σ → Prop) :
    Paired (· → ·) ((fun r => r.1 ∧ P r.2) <$> p.serve g s) ((fun r => r.1 ∧ P r.2) <$> p'.serve g s) :=
  (h.serve g s).map fun _ _ t u => ⟨t.1 u.1, t.2 ▸ u.2⟩
theorem le {p p' : Prog Q R Prop} (h : Paired (· → ·) p p') : p.Le p' := by
  induction h with
  | ret t => exact Prog.Le.ret t
  | draw q _ ih => exact Prog.Le.bind (p := sample q) ih
  | ask x _ ih => exact Prog.Le.bind (p := call x) ih
theorem pr {p p' : Prog Q R Prop} (h : Paired (· → ·) p p') (E : Env Q R) : E.Pr p ≤ E.Pr p' := h.le.pr E
theorem aside {Z : Type} {V : Z → Type} {p : Prog (Q ⊕ Z) (Two R V) α} {p'} (h : Paired T p p') (ν : (z : Z) → PMF (V z)) :
    Paired T (aside ν p) (aside ν p') := h.served _ _
theorem lazy {p p' : Prog Q R Bool} (h : Paired (fun a b : Bool => a → b) p p') (ν : (x : Q) → PMF (R x)) :
    (lazy ν p (fun _ => none) true).toReal ≤ (lazy ν p' (fun _ => none) true).toReal := by
  have e (p : Prog Q R Bool) : (Common.lazy ν p (fun _ => none) true).toReal = (Env.random ν).Pr ((· = true) <$> p) := by
    rw [Env.Pr, Env.law_map, Env.law_random, PMF.map_apply, tsum_eq_single true fun b n => by simpa using fun u => absurd u n]
    simp
  rw [e, e]
  exact pr (Paired.map (T := fun a b : Bool => a → b) h (U := fun a b : Prop => a → b) (f := fun a : Bool => a = true) (g := fun a : Bool => a = true) fun _ _ t => t) _
theorem laws {p p' : Prog Q R Bool} (h : Paired (fun a b : Bool => a → b) p p') (ν : (x : Q) → PMF (R x)) {μ μ' : PMF Bool}
    (e : μ = Common.lazy ν p fun _ => none) (e' : μ' = Common.lazy ν p' fun _ => none) : (μ true).toReal ≤ (μ' true).toReal :=
  e ▸ e' ▸ h.lazy ν
end Paired
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO}
theorem forged_paired (N : Model S) (level) {P P' : Log S → Forgery τ → Prop} (h : ∀ w f, P w f → P' w f) (f g) :
    Paired (· → ·) (N.forged level P f g) (N.bearing.forged level P' f g) := by
  simp only [Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact .right _ fun _ => .ret fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, protects_bearing.2 b.1⟩, h _ _ c⟩
theorem unanswered_paired (N : Model S) (level f g) : Paired (· → ·) (N.unanswered level f g) (N.bearing.unanswered level f g) :=
  forged_paired N level (fun _ _ => new_bearing.2) f g
theorem unreleased_paired (N : Model S) (level f g) : Paired (· → ·) (N.unreleased level f g) (N.bearing.unreleased level f g) :=
  forged_paired N level (fun _ _ n y => new_bearing.2 (n y)) f g
theorem game_paired (M : Model S) (C) {win win' : Goal S α} (h : ∀ a g, Paired (· → ·) (win a g) (win' a g)) (A) :
    Paired (· → ·) (M.game C win A) (M.game C win' A) := .right _ fun _ => h _ _
theorem decided {p p' : Prog Q R Prop} (h : Paired (· → ·) p p') :
    Paired (fun a b : Bool => a → b) ((decide ·) <$> p) ((decide ·) <$> p') :=
  h.map fun _ _ t u => decide_eq_true (t (of_decide_eq_true u))
variable [LinearOrder τ.Id] {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ} (M : Model P.onBoard) (C : Finset τ.Id)
  {win win' : LogGoal P α}
theorem openGame_paired (h : ∀ a w, Paired (· → ·) (win a w) (win' a w)) (A) :
    Paired (· → ·) (openGame (Γ := Γ) M C win A) (openGame M C win' A) := game_paired _ _ (fun _ _ => (h _ _).via _) _
theorem readGame_paired {X : Type} {RX : X → Type} (h : ∀ a w, Paired (· → ·) (win a w) (win' a w)) (A : Beside P Γ RX α) :
    Paired (· → ·) (readGame M C win A) (readGame M C win' A) := .right _ fun (_, _, _) => .right _ fun (_, _) => (h _ _).via _
theorem realKeys_paired {K X Y : Type} [AddCommGroup Y] {κ : Capsule K} {σ : Slots} (F : K → Half κ σ X → Y) {D D' : Network κ σ O RO X Y}
    (h : ∀ ek, Paired (· → ·) (D ek) (D' ek)) : Paired (· → ·) (realKeys F D) (realKeys F D') := .right _ fun (_, _) => (h _).via _
end Common.Threshold.Refused.Proof
