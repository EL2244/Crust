import MoulinUnaided.Refused.Keyed.Proof.Run
import Common.Tools.Law
/-! # Programs with the same draws and calls, but for draws that have one value -/
noncomputable section
namespace MoulinBlock.Active.Free
open Common
open MoulinUnaided.Active.Keyed (Fine any)
variable {Q Q' σ σ' α β γ δ : Type} {R : Q → Type} {R' : Q' → Type}
inductive Twin (Rel : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : Rel a b → Twin Rel (.ret a) (.ret b)
  | draw {ι : Type} {d : PMF ι} {k k'} : (∀ x, Twin Rel (k x) (k' x)) → Twin Rel (.draw d k) (.draw d k')
  | ask {x k k'} : (∀ r, Twin Rel (k r) (k' r)) → Twin Rel (.ask x k) (.ask x k')
  | skip {p} {k : Unit → Prog Q R β} : Twin Rel p (k ()) → Twin Rel p (.draw (.pure ()) k)
namespace Twin
variable {Rel Rel₂ : α → β → Prop} {Rel' : γ → δ → Prop} {p : Prog Q R α} {q : Prog Q R β}
theorem bind {f : α → Prog Q R γ} {g : β → Prog Q R δ} (h : Twin Rel p q) (hf : ∀ a b, Rel a b → Twin Rel' (f a) (g b)) : Twin Rel' (p >>= f) (q >>= g) := by
  induction h with
  | ret e => exact hf _ _ e
  | draw _ ih => exact .draw ih
  | ask _ ih => exact .ask ih
  | skip _ ih => exact .skip ih
theorem mono (h : Twin Rel p q) (i : ∀ a b, Rel a b → Rel₂ a b) : Twin Rel₂ p q := by
  induction h with
  | ret e => exact .ret (i _ _ e)
  | draw _ ih => exact .draw ih
  | ask _ ih => exact .ask ih
  | skip _ ih => exact .skip ih
theorem map {f : α → γ} {g : β → δ} (h : Twin (fun a b => Rel' (f a) (g b)) p q) : Twin Rel' (f <$> p) (g <$> q) := h.bind fun _ _ e => .ret e
theorem left {f : α → γ} {S : γ → β → Prop} (h : Twin (fun a b => S (f a) b) p q) : Twin S (f <$> p) q := by
  induction h with
  | ret e => exact .ret e
  | draw _ ih => exact .draw ih
  | ask _ ih => exact .ask ih
  | skip _ ih => exact .skip ih
theorem same {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : Twin (fun a b => a = b ∧ P b) p p := by
  induction p with
  | ret => exact .ret ⟨rfl, h⟩
  | draw _ _ ih => exact .draw fun b => ih b (h b)
  | ask _ _ ih => exact .ask fun b => ih b (h b)
theorem refl (p : Prog Q R α) : Twin Eq p p := by
  induction p with
  | ret => exact .ret rfl
  | draw _ _ ih => exact .draw ih
  | ask _ _ ih => exact .ask ih
theorem ite {c c' : Prop} {i : Decidable c} {i' : Decidable c'} {p' q'} (e : c ↔ c') (h : c' → Twin Rel p q) (h' : ¬ c' → Twin Rel p' q') :
    Twin Rel (@_root_.ite _ c i p p') (@_root_.ite _ c' i' q q') := by
  by_cases x : c'
  · rw [if_pos x, if_pos (e.2 x)]; exact h x
  · rw [if_neg x, if_neg (mt e.1 x)]; exact h' x
theorem via (g : (x : Q) → Prog Q' R' (R x)) (h : Twin Rel p q) : Twin Rel (p.via g) (q.via g) := by
  induction h with
  | ret e => exact .ret e
  | draw _ ih => exact .draw ih
  | ask _ ih => exact (refl _).bind fun _ _ e => e ▸ ih _
  | skip _ ih => exact .skip ih
/-- Two hosts, for programs whose calls are good. -/
theorem serve {ok : Q → Prop} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {k' : (x : Q) → σ' → Prog Q' R' (R x × σ')} {I : σ → σ' → Prop}
    (hk : ∀ x s s', ok x → I s s' → Twin (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (k x s) (k' x s')) (h : Twin Rel p q) {P : β → Prop}
    (f : Fine ok any P q) {s s'} (i : I s s') : Twin (fun r r' => Rel r.1 r'.1 ∧ P r'.1 ∧ I r.2 r'.2) (p.serve k s) (q.serve k' s') := by
  induction h generalizing s s' with
  | ret e => exact .ret ⟨e, f, i⟩
  | draw _ ih => exact .draw fun b => ih b (f b) i
  | ask _ ih =>
    refine (hk _ s s' f.1 i).bind ?_
    rintro ⟨r, _⟩ ⟨_, _⟩ ⟨rfl, e⟩
    exact ih r (f.2 r trivial) e
  | skip _ ih => exact .skip (ih (f ()) i)
theorem served (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : Twin Rel p q) (s) :
    Twin (fun r r' => Rel r.1 r'.1 ∧ r.2 = r'.2) (p.serve k s) (q.serve k s) :=
  (serve (ok := fun _ => True) (I := Eq) (fun x s _ _ e => e ▸ (refl (k x s)).mono fun _ _ e => e ▸ ⟨rfl, rfl⟩) h (Fine.all (fun _ => trivial) q) rfl).mono
    fun _ _ e => ⟨e.1, e.2.2⟩
theorem law {p q : Prog Q R α} (h : Twin Eq p q) (k : (x : Q) → σ → PMF (R x × σ)) (s) : lawWith k p s = lawWith k q s := by
  induction h generalizing s with
  | ret e => rw [e]
  | draw _ ih => exact congrArg (PMF.bind _) (funext fun b => ih b s)
  | ask _ ih => exact congrArg (PMF.bind _) (funext fun r => ih r.1 r.2)
  | skip _ ih => rw [ih s, lawWith, PMF.pure_bind]
theorem pr {p q : Prog Q R Prop} (h : Twin Eq p q) (E : Env Q R) : E.Pr p = E.Pr q := by
  simp only [Env.Pr, Env.law, h.law]
end Twin
end MoulinBlock.Active.Free
