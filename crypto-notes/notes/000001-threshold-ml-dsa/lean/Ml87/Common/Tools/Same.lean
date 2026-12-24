import Ml87.Common.Tools.Law
-- A copy of `Common.Tools.Same` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Programs with one distribution under every host -/
noncomputable section
namespace Common
open Classical Function
open scoped ENNReal
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The two programs have one distribution of result and state under every host, from every state. -/
def Prog.Same (p p' : Prog Q R α) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ), lawWith h p s = lawWith h p' s
namespace Prog.Same
@[refl] theorem refl (p : Prog Q R α) : p.Same p := fun _ _ _ => rfl
theorem of_eq {p p' : Prog Q R α} (e : p = p') : p.Same p' := e ▸ refl p
theorem symm {p p' : Prog Q R α} (e : p.Same p') : p'.Same p := fun σ h s => (e σ h s).symm
theorem trans {p p' p'' : Prog Q R α} (e : p.Same p') (e' : p'.Same p'') : p.Same p'' :=
  fun σ h s => (e σ h s).trans (e' σ h s)
instance : Trans (Prog.Same (Q := Q) (R := R) (α := α)) Prog.Same Prog.Same := ⟨trans⟩
theorem bind {p p' : Prog Q R α} {f f' : α → Prog Q R β} (e : p.Same p') (e' : ∀ a, (f a).Same (f' a)) :
    (p >>= f).Same (p' >>= f') := fun σ h s => by
  rw [lawWith_seq, lawWith_seq, e]; exact congrArg _ (funext fun r => e' _ _ _ _)
theorem right (p : Prog Q R α) {f f' : α → Prog Q R β} (e : ∀ a, (f a).Same (f' a)) : (p >>= f).Same (p >>= f') :=
  bind (refl p) e
theorem left {p p' : Prog Q R α} (e : p.Same p') (f : α → Prog Q R β) : (p >>= f).Same (p' >>= f) :=
  bind e fun _ => refl _
theorem sample_pure (a : α) (f : α → Prog Q R β) : (sample (PMF.pure a) >>= f).Same (f a) := fun σ h s => by
  rw [lawWith_sample_seq]; exact PMF.pure_bind _ _
theorem sample_bind (l : PMF α) (g : α → PMF β) (f : β → Prog Q R γ) :
    (sample (l.bind g) >>= f).Same (sample l >>= fun a => sample (g a) >>= f) := fun σ h s => by
  simp only [lawWith_sample_seq]; exact PMF.bind_bind _ _ _
theorem sample_map (l : PMF α) (g : α → β) (f : β → Prog Q R γ) :
    (sample (l.map g) >>= f).Same (sample l >>= fun a => f (g a)) := fun σ h s => by
  simp only [lawWith_sample_seq]; exact PMF.bind_map _ _ _
/-- A draw commutes with a program that does not read it. -/
theorem sample_comm (l : PMF α) (x : Prog Q R β) (f : α → β → Prog Q R γ) :
    (sample l >>= fun a => x >>= f a).Same (x >>= fun b => sample l >>= fun a => f a b) := fun σ h s => by
  rw [lawWith_sample_seq, lawWith_seq]
  simp only [lawWith_seq, lawWith_sample, PMF.bind_map]
  exact PMF.bind_comm _ _ _
/-- Two draws in either order. -/
theorem sample_swap (l : PMF α) (l' : PMF β) (f : α → β → Prog Q R γ) :
    (sample l >>= fun a => sample l' >>= f a).Same (sample l' >>= fun b => sample l >>= fun a => f a b) :=
  sample_comm l (sample l') f
/-- A draw that nothing reads. -/
theorem sample_const (l : PMF α) (x : Prog Q R β) : (sample l >>= fun _ => x).Same x := fun σ h s => by
  rw [lawWith_sample_seq]; exact PMF.bind_const _ _
theorem fixed_eq {Z : Type} {V : Z → Type} {p p' : Prog Z V α} (e : p.Same p') (g : (z : Z) → V z) :
    fixed g p = fixed g p' := by rw [fixed_eq_lawWith, fixed_eq_lawWith]; exact congrArg _ (e Unit _ ())
end Prog.Same

/-- The result of `p` is true at most as often as that of `p'`, under every host and from every state. -/
def Prog.Below (p p' : Prog Q R Prop) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ),
    mean (lawWith h p s) (fun r => ind r.1) ≤ mean (lawWith h p' s) fun r => ind r.1
namespace Prog.Below
@[refl] theorem refl (p : Prog Q R Prop) : p.Below p := fun _ _ _ => le_rfl
end Prog.Below
end Common
