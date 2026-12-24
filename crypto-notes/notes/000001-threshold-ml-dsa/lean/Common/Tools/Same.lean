import Common.Tools.Law
/-! # Programs with one distribution under every host

`p.Same p'` says that the two programs give one joint distribution of result and last state whatever answers their
calls. It lets a proof rewrite a game: reorder independent draws, merge a draw of a draw, drop a draw that nothing
reads. `Prog.Below` is the one-sided form for programs whose result is a proposition. -/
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
theorem map {p p' : Prog Q R α} (e : p.Same p') (f : α → β) : (f <$> p).Same (f <$> p') := left e _
/-- Continuations that agree on the support of the draw. -/
theorem sample_right (l : PMF α) {f f' : α → Prog Q R β} (e : ∀ a ∈ l.support, (f a).Same (f' a)) :
    (sample l >>= f).Same (sample l >>= f') := fun σ h s => by
  simp only [lawWith_sample_seq]; exact bind_congr_support l fun a ha => e a ha σ h s
theorem call_right (x : Q) {f f' : R x → Prog Q R β} (e : ∀ r, (f r).Same (f' r)) :
    (call x >>= f).Same (call x >>= f') := right _ e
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
/-- Two draws as one draw of a pair. -/
theorem sample_pair (l : PMF α) (l' : PMF β) (f : α → β → Prog Q R γ) :
    (sample l >>= fun a => sample l' >>= f a).Same (sample (l.bind fun a => l'.map (a, ·)) >>= fun c => f c.1 c.2) :=
  (fun σ h s => by simp only [lawWith_sample_seq, PMF.bind_bind, PMF.bind_map]; rfl)
/-- A draw through a bijection of a uniform value is a uniform value. -/
theorem sample_unif_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) (f : β → Prog Q R γ) :
    (sample (unif α) >>= fun a => f (e a)).Same (sample (unif β) >>= f) :=
  (sample_map (unif α) e f).symm.trans (by rw [unif_map_equiv])
theorem serve {p p' : Prog Q R α} (e : p.Same p') (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    (p.serve k s).Same (p'.serve k s) := fun τ g t => by
  rw [lawWith_serve, lawWith_serve, e]
theorem serve_host (p : Prog Q R α) {k k' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x s, (k x s).Same (k' x s))
    (s : σ) : (p.serve k s).Same (p.serve k' s) := fun τ g t => by
  rw [lawWith_serve, lawWith_serve]
  congr 2; funext x u; simp only [e x u.1 τ g u.2]
theorem via {p p' : Prog Q R α} (e : p.Same p') (k : (x : Q) → Prog Q' R' (R x)) : (p.via k).Same (p'.via k) :=
  fun τ g t => by rw [lawWith_via, lawWith_via, e]
theorem via_host (p : Prog Q R α) {k k' : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, (k x).Same (k' x)) :
    (p.via k).Same (p.via k') := fun τ g t => by
  rw [lawWith_via, lawWith_via]; congr 1; funext x t; exact e x τ g t
theorem env_law {p p' : Prog Q R α} (e : p.Same p') (E : Env Q R) : E.law p = E.law p' := by
  unfold Env.law; simp only [e _ E.answer]
theorem pr {p p' : Prog Q R Prop} (e : p.Same p') (E : Env Q R) : E.Pr p = E.Pr p' := by
  unfold Env.Pr; rw [e.env_law]
theorem lazy_eq {Z : Type} {V : Z → Type} {p p' : Prog Z V α} (e : p.Same p') (ν : (z : Z) → PMF (V z)) (T : Tab V) :
    lazy ν p T = lazy ν p' T := by rw [lazy_eq_lawWith, lazy_eq_lawWith]; exact congrArg _ (e (Tab V) _ T)
theorem fixed_eq {Z : Type} {V : Z → Type} {p p' : Prog Z V α} (e : p.Same p') (g : (z : Z) → V z) :
    fixed g p = fixed g p' := by rw [fixed_eq_lawWith, fixed_eq_lawWith]; exact congrArg _ (e Unit _ ())
theorem of_alike {p p' : Prog Q R α} (e : Alike p p') : p.Same p' := fun _ h s => e.lawWith_eq h s
end Prog.Same

/-- The result of `p` is true at most as often as that of `p'`, under every host and from every state. -/
def Prog.Below (p p' : Prog Q R Prop) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ),
    mean (lawWith h p s) (fun r => ind r.1) ≤ mean (lawWith h p' s) fun r => ind r.1
namespace Prog.Below
@[refl] theorem refl (p : Prog Q R Prop) : p.Below p := fun _ _ _ => le_rfl
theorem trans {p p' p'' : Prog Q R Prop} (a : p.Below p') (b : p'.Below p'') : p.Below p'' := fun σ h s => (a σ h s).trans (b σ h s)
theorem of_same {p p' : Prog Q R Prop} (e : p.Same p') : p.Below p' := fun σ h s => by rw [e]
theorem pure {P P' : Prop} (i : P → P') : (Pure.pure P : Prog Q R Prop).Below (Pure.pure P') := fun σ h s => by
  simp only [lawWith_pure, mean_pure]; exact ind_mono i
theorem right (p : Prog Q R α) {f f' : α → Prog Q R Prop} (e : ∀ a, (f a).Below (f' a)) : (p >>= f).Below (p >>= f') :=
  fun σ h s => by
  simp only [mean_lawWith_seq]; exact mean_mono _ fun r _ => e r.1 σ h r.2
theorem map (p : Prog Q R α) {A B : α → Prop} (i : ∀ a, A a → B a) : (A <$> p).Below (B <$> p) := fun σ h s => by
  simp only [mean_lawWith_map]; exact mean_mono _ fun r _ => ind_mono (i r.1)
theorem pr {p p' : Prog Q R Prop} (e : p.Below p') (E : Env Q R) : E.Pr p ≤ E.Pr p' := by
  simp only [Env.pr_eq_mean]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_ind_le_one _ _))
    (mean_mono _ fun s _ => e _ E.answer s)
end Prog.Below
end Common
