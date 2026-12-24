import Common.Threshold.Proof.Simulate
import Common.Tools.Prog
import Common.Tools.Calls
import Common.Tools.Law
import Common.Tools.Same
/-! # Programs that run in step -/
noncomputable section
namespace MoulinUnaided.Many
open Common Classical Function
variable {Q Q' α β α' β' σ σ' : Type} {R : Q → Type} {R' : Q' → Type}

theorem le_true (p : Prog Q R Prop) : p.Le (.ret True) := fun σ H z => by
  simp only [lawWith, PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq, if_true]
  exact (MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))
/-- Whatever follows, `p'` wins as often as `p` if what follows does so on related results. -/
def Half (T : α → β → Prop) (p : Prog Q R α) (p' : Prog Q R β) : Prop :=
  ∀ (k : α → Prog Q R Prop) (k' : β → Prog Q R Prop), (∀ a b, T a b → (k a).Le (k' b)) → (p.bind k).Le (p'.bind k')
namespace Half
variable {T T' : α → β → Prop} {U : α' → β' → Prop} {p : Prog Q R α} {p' : Prog Q R β}
theorem ret {a b} (h : T a b) : Half T (.ret a : Prog Q R α) (.ret b) := fun _ _ hk => hk a b h
theorem pure {a b} (h : T a b) : Half T (Pure.pure a : Prog Q R α) (Pure.pure b) := ret h
theorem mono (s : Half T p p') (h : ∀ a b, T a b → T' a b) : Half T' p p' := fun k k' hk => s k k' fun a b t => hk a b (h a b t)
theorem bind {f : α → Prog Q R α'} {f' : β → Prog Q R β'} (s : Half T p p') (h : ∀ a b, T a b → Half U (f a) (f' b)) :
    Half U (p >>= f) (p' >>= f') := fun k k' hk => by
  show ((p.bind f).bind k).Le ((p'.bind f').bind k')
  rw [Prog.bind_assoc, Prog.bind_assoc]; exact s _ _ fun a b t => h a b t k k' hk
theorem map {f : α → α'} {f' : β → β'} (s : Half T p p') (h : ∀ a b, T a b → U (f a) (f' b)) : Half U (f <$> p) (f' <$> p') :=
  s.bind fun a b t => ret (h a b t)
theorem right {f' : β → Prog Q R β'} {V : α → β' → Prop} (s : Half T p p') (h : ∀ a b, T a b → Half V (.ret a) (f' b)) :
    Half V p (p' >>= f') := by
  have := s.bind (f := .ret) h
  rwa [show (p >>= Prog.ret) = p from bind_pure p] at this
theorem draw {γ : Type} (d : PMF γ) {k : γ → Prog Q R α} {k' : γ → Prog Q R β} (h : ∀ c, Half T (k c) (k' c)) :
    Half T (.draw d k) (.draw d k') := fun f f' hk => Prog.Le.draw d fun c => h c f f' hk
theorem ask (x : Q) {k : R x → Prog Q R α} {k' : R x → Prog Q R β} (h : ∀ c, Half T (k c) (k' c)) :
    Half T (.ask x k) (.ask x k') := fun f f' hk => Prog.Le.ask x fun c => h c f f' hk
theorem refl (p : Prog Q R α) : Half Eq p p := by
  induction p with
  | ret => exact ret rfl
  | draw d k ih => exact draw d ih
  | ask x k ih => exact ask x ih
/-- A draw with one value can be added on the right. -/
theorem sure {γ : Type} (c : γ) {k' : γ → Prog Q R β} (s : Half T p (k' c)) : Half T p (.draw (.pure c) k') := fun f f' hk σ h z => by
  refine (s f f' hk σ h z).trans_eq ?_
  simp only [Prog.bind, lawWith, PMF.pure_bind]
theorem sure_left {γ : Type} (c : γ) {k : γ → Prog Q R α} (s : Half T (k c) p') : Half T (.draw (.pure c) k) p' := fun f f' hk σ h z => by
  refine Eq.trans_le ?_ (s f f' hk σ h z)
  simp only [Prog.bind, lawWith, PMF.pure_bind]
/-- What holds of each result of the left program may be used. -/
theorem leaves {P : α → Prop} (s : Half T p p') (l : Leaves P p) : Half (fun a b => T a b ∧ P a) p p' := fun k k' hk => by
  refine (Prog.Le.bind_leaves (k' := fun a => if P a then k a else .ret False) l fun a h => ?_).trans (s _ _ fun a b t => ?_)
  · rw [if_pos h]; exact .refl _
  · split_ifs with h
    exacts [hk a b ⟨t, h⟩, (Prog.Never.ret not_false).le _]
/-- What the relation says of the left result holds in each run of the left program. -/
theorem surely {P : α → Prop} (s : Half T p p') (h : ∀ a b, T a b → P a) : Half (fun a b => a = b ∧ P a) p p := fun k k' hk σ H z => by
  have zero := (s (fun a => .ret (¬ P a)) (fun _ => .ret False) (fun a b t => .ret fun n => n (h a b t)) σ H z).trans_eq
    (Prog.Never.bind (Leaves.of_forall (fun _ => Prog.Never.ret not_false) p') σ H z)
  simp only [← Prog.bind_eq, lawWith_seq, PMF.toOuterMeasure_bind_apply] at zero ⊢
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases c : P r.1
  · exact mul_le_mul_right (hk _ _ ⟨rfl, c⟩ σ H r.2) _
  · have := ENNReal.tsum_eq_zero.1 (le_zero_iff.1 zero) r
    simp only [lawWith, PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq, c, not_false_eq_true, if_true, mul_one] at this
    rw [this, zero_mul, zero_mul]
theorem leaves_right {P : β → Prop} (s : Half T p p') (l : Leaves P p') : Half (fun a b => T a b ∧ P b) p p' := fun k k' hk => by
  refine (s _ (fun b => if P b then k' b else .ret True) fun a b t => ?_).trans (Prog.Le.bind_leaves l fun a h => ?_)
  · split_ifs with h
    · exact hk a b ⟨t, h⟩
    · exact le_true _
  · rw [if_pos h]; exact .refl _
end Half
/-- The same in both directions. -/
def Sim (T : α → β → Prop) (p : Prog Q R α) (p' : Prog Q R β) : Prop := Half T p p' ∧ Half (fun b a => T a b) p' p
namespace Sim
variable {T T' : α → β → Prop} {U : α' → β' → Prop} {p : Prog Q R α} {p' : Prog Q R β}
theorem ret {a b} (h : T a b) : Sim T (.ret a : Prog Q R α) (.ret b) := ⟨.ret h, .ret h⟩
theorem mono (s : Sim T p p') (h : ∀ a b, T a b → T' a b) : Sim T' p p' := ⟨s.1.mono h, s.2.mono fun _ _ => h _ _⟩
theorem bind {f : α → Prog Q R α'} {f' : β → Prog Q R β'} (s : Sim T p p') (h : ∀ a b, T a b → Sim U (f a) (f' b)) :
    Sim U (p >>= f) (p' >>= f') := ⟨s.1.bind fun a b t => (h a b t).1, s.2.bind fun b a t => (h a b t).2⟩
theorem map {f : α → α'} {f' : β → β'} (s : Sim T p p') (h : ∀ a b, T a b → U (f a) (f' b)) : Sim U (f <$> p) (f' <$> p') :=
  s.bind fun a b t => ret (h a b t)
theorem right {f' : β → Prog Q R β'} {V : α → β' → Prop} (s : Sim T p p') (h : ∀ a b, T a b → Sim V (.ret a) (f' b)) :
    Sim V p (p' >>= f') := by
  have := s.bind (f := .ret) h
  rwa [show (p >>= Prog.ret) = p from bind_pure p] at this
theorem draw {γ : Type} (d : PMF γ) {k : γ → Prog Q R α} {k' : γ → Prog Q R β} (h : ∀ c, Sim T (k c) (k' c)) :
    Sim T (.draw d k) (.draw d k') := ⟨.draw d fun c => (h c).1, .draw d fun c => (h c).2⟩
theorem ask (x : Q) {k : R x → Prog Q R α} {k' : R x → Prog Q R β} (h : ∀ c, Sim T (k c) (k' c)) :
    Sim T (.ask x k) (.ask x k') := ⟨.ask x fun c => (h c).1, .ask x fun c => (h c).2⟩
theorem refl (p : Prog Q R α) : Sim Eq p p := ⟨.refl p, (Half.refl p).mono fun _ _ => .symm⟩
theorem sure {γ : Type} (c : γ) {k' : γ → Prog Q R β} (s : Sim T p (k' c)) : Sim T p (.draw (.pure c) k') := ⟨.sure c s.1, .sure_left c s.2⟩
theorem leaves {P : α → Prop} (s : Sim T p p') (l : Leaves P p) : Sim (fun a b => T a b ∧ P a) p p' := ⟨s.1.leaves l, s.2.leaves_right l⟩
/-- The left program may be replaced by one with the same distribution under each host. -/
theorem same {q : Prog Q R α} (s : Sim T p p') (e : q.Same p) : Sim T q p' := by
  have le {a b : Prog Q R α} (e : a.Same b) (k : α → Prog Q R Prop) : (a.bind k).Le (b.bind k) := fun σ h z => by
    rw [show lawWith h (a.bind k) z = lawWith h (b.bind k) z from e.left k σ h z]
  exact ⟨fun k k' h => (le e k).trans (s.1 k k' h), fun k k' h => (s.2 k k' h).trans (le e.symm k')⟩
theorem surely {P : α → Prop} (s : Sim T p p') (h : ∀ a b, T a b → P a) : Sim (fun a b => a = b ∧ P a) p p :=
  ⟨s.1.surely h, (s.1.surely h).mono fun _ _ t => ⟨t.1.symm, t.1 ▸ t.2⟩⟩
theorem also {P : α → Prop} (s : Sim T p p') (l : Sim (fun a b => a = b ∧ P a) p p) : Sim (fun a b => T a b ∧ P a) p p' := by
  refine ⟨fun k k' hk => (l.1 _ (fun a => if P a then k a else .ret False) ?_).trans (s.1 _ _ fun a b t => ?_),
    fun k k' hk => (s.2 _ (fun a => if P a then k' a else .ret True) fun b a t => ?_).trans (l.1 _ _ ?_)⟩
  any_goals rintro a _ ⟨rfl, h⟩; rw [if_pos h]; exact .refl _
  · split_ifs with h
    exacts [hk a b ⟨t, h⟩, (Prog.Never.ret not_false).le _]
  · split_ifs with h
    exacts [hk b a ⟨t, h⟩, le_true _]
theorem serve {h : (x : Q') → σ → Prog Q R (R' x × σ)} {h' : (x : Q') → σ' → Prog Q R (R' x × σ')} {Rel : σ → σ' → Prop} {L : Q' → Bool}
    (step : ∀ x s s', L x = false → Rel s s' → Sim (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x s')) (q : Prog Q' R' α)
    (c : q.Calls L 0) {s s'} (e : Rel s s') : Sim (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (q.serve h s) (q.serve h' s') := by
  induction q generalizing s s' with
  | ret => exact ret ⟨rfl, e⟩
  | draw d k ih => exact draw d fun b => ih b (c b) e
  | ask x k ih =>
    have l : L x = false := by cases l : L x; exacts [rfl, absurd c.1 (by simp [l])]
    exact (step x s s' l e).bind fun r r' t => by rw [← t.1]; exact ih _ (by simpa [l] using c.2 r.1) t.2
end Sim


/-- Two trees with the same draws and calls. Each call meets `L`, and only answers that meet `A` are followed. -/
inductive Twin (L : Q → Prop) (A : (x : Q) → R x → Prop) (T : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : T a b → Twin L A T (.ret a) (.ret b)
  | draw {γ : Type} (d : PMF γ) {k k'} : (∀ c, Twin L A T (k c) (k' c)) → Twin L A T (.draw d k) (.draw d k')
  | ask (x : Q) {k k'} : L x → (∀ c, A x c → Twin L A T (k c) (k' c)) → Twin L A T (.ask x k) (.ask x k')
namespace Twin
variable {L : Q → Prop} {A : (x : Q) → R x → Prop} {T : α → β → Prop}
/-- A common first part whose calls all meet `L`. -/
theorem plain {γ : Type} {o : Q → Bool} {q : Prog Q R γ} (c : q.Calls o 0) (l : ∀ x, o x = false → L x) {k : γ → Prog Q R α}
    {k' : γ → Prog Q R β} (h : ∀ c, Twin L A T (k c) (k' c)) : Twin L A T (q >>= k) (q >>= k') := by
  induction q with
  | ret a => exact h a
  | draw d f ih => exact .draw d fun b => ih b (c b)
  | ask x f ih =>
    have e : o x = false := by cases e : o x; exacts [rfl, absurd c.1 (by simp [e])]
    exact .ask x (l x e) fun r _ => ih r (by simpa [e] using c.2 r)
/-- Twins under two hosts that keep a relation. -/
theorem serve {p : Prog Q R α} {p' : Prog Q R β} (t : Twin L A T p p') {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → σ' → Prog Q' R' (R x × σ')} {Rel : σ → σ' → Prop}
    (step : ∀ x s s', L x → Rel s s' → Sim (fun r r' => r.1 = r'.1 ∧ A x r.1 ∧ Rel r.2 r'.2) (h x s) (h' x s')) {s s'} (e : Rel s s') :
    Sim (fun r r' => T r.1 r'.1 ∧ Rel r.2 r'.2) (p.serve h s) (p'.serve h' s') := by
  induction t generalizing s s' with
  | ret t => exact .ret ⟨t, e⟩
  | draw d _ ih => exact .draw d fun c => ih c e
  | ask x l _ ih => exact (step x s s' l e).bind fun r r' t => by rw [← t.1]; exact ih _ t.2.1 t.2.2
end Twin
end MoulinUnaided.Many
