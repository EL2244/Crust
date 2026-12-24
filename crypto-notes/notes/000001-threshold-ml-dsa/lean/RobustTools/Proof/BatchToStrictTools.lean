import RobustTools.Proof.BatchToPlan
import RobustTools.Proof.TalliesDefs
import RobustTools.Proof.Commits
/-! Programs that run alike until both are marked, and three hosts side by side. -/
noncomputable section
namespace RobustTools.Proof.Batch.Strict
open Finset Function Classical Common
open scoped ENNReal
set_option linter.unusedSectionVars false

section Programs
variable {Q Q' α β β' σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem ends_all {P : α → Prop} (p : Prog Q R α) (h : ∀ a, P a) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem ends_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (h : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem ends_then {P' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) :=
  ends_bind (ends_all p fun _ => trivial) fun a _ => h a
theorem ends_map {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (hp : Leaves P p) (h : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := ends_bind (f := fun a => pure (f a)) hp h
theorem ends_any {P' : β → Prop} (p : Prog Q R α) {f : α → β} (h : ∀ a, P' (f a)) : Leaves P' (f <$> p) :=
  ends_map (ends_all p fun _ => trivial) fun a _ => h a
theorem ends_via {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (k : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via k) := by
  induction p with
  | ret a => exact hp
  | draw l f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact ends_then (k x) fun b => ih b (hp b)
theorem ends_serve {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact ends_then (k x s) fun b => ih b.1 (hp b.1) b.2
theorem ends_ite {P : α → Prop} {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : Leaves P p) (h' : Leaves P p') :
    Leaves P (if c then p else p') := by split <;> assumption

/-- The programs make the same draws and calls and give related results, or both go on to marked results. -/
inductive Like (B : β → Prop) (B' : β' → Prop) (Rel : β → β' → Prop) : Prog Q R β → Prog Q R β' → Prop
  | ret {a b} : Rel a b → Like B B' Rel (.ret a) (.ret b)
  | bad {p p'} : Leaves B p → Leaves B' p' → Like B B' Rel p p'
  | draw {γ : Type} (l : PMF γ) {k k'} : (∀ c, Like B B' Rel (k c) (k' c)) → Like B B' Rel (.draw l k) (.draw l k')
  | ask (x : Q) {k k'} : (∀ c, Like B B' Rel (k c) (k' c)) → Like B B' Rel (.ask x k) (.ask x k')
variable {B : β → Prop} {B' : β' → Prop} {Rel : β → β' → Prop}
theorem Like.symm {p : Prog Q R β} {p' : Prog Q R β'} (h : Like B B' Rel p p') : Like B' B (fun b a => Rel a b) p' p := by
  induction h with
  | ret r => exact .ret r
  | bad a b => exact .bad b a
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem Like.after {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) {f : α → Prog Q R β} {f' : α → Prog Q R β'}
    (h : ∀ a, P a → Like B B' Rel (f a) (f' a)) : Like B B' Rel (p >>= f) (p >>= f') := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact .draw l fun b => ih b (hp b)
  | ask x k ih => exact .ask x fun b => ih b (hp b)
theorem Like.seq (p : Prog Q R α) {f : α → Prog Q R β} {f' : α → Prog Q R β'} (h : ∀ a, Like B B' Rel (f a) (f' a)) :
    Like B B' Rel (p >>= f) (p >>= f') := .after (ends_all p fun _ => trivial) fun a _ => h a
theorem Like.couple {p : Prog Q R β} {p' : Prog Q R β'} (k : Like B B' Rel p p') (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) :
    Coupled (fun r r' => B' r'.1 ∨ (Rel r.1 r'.1 ∧ r.2 = r'.2)) 1 0 (lawWith h p s) (lawWith h p' s) := by
  induction k generalizing s with
  | ret r => exact .pure (.inr ⟨r, rfl⟩)
  | bad _ b => exact .of_forall _ fun y hy _ => .inl (lawWith_leaves b s y hy)
  | draw l _ ih =>
    have := (Coupled.refl l).bind fun a b e => by subst e; exact ih a s
    rwa [mul_one, add_zero] at this
  | ask x _ ih =>
    have := (Coupled.refl (h x s)).bind fun a b e => by subst e; exact ih a.1 a.2
    rwa [mul_one, add_zero] at this

/-- Two hosts that are programs over one host, alike on related states. -/
theorem served_le {Z : Type} {V : Z → Type} {υ : Type} (h : (x : Q) → υ → PMF (R x × υ)) {k : (z : Z) → σ → Prog Q R (V z × σ)}
    {k' : (z : Z) → τ → Prog Q R (V z × τ)} {bad : σ → Prop} {bad' : τ → Prop} {Rel : σ → τ → Prop}
    (like : ∀ z s t, Rel s t → Like (fun r => bad r.2) (fun r => bad' r.2) (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (k z s) (k' z t))
    (stay : ∀ z t, bad' t → Leaves (fun r => bad' r.2) (k' z t)) (same : ∀ s t, Rel s t → bad s → bad' t)
    (A : Prog Z V α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) {s : σ} {t : τ} (hs : Rel s t) (u : υ) :
    mean (lawWith (under h k) A (s, u)) (fun r => if bad r.2.1 then 1 else g r.1) ≤
      mean (lawWith (under h k') A (t, u)) fun r => if bad' r.2.1 then 1 else g r.1 := by
  have := Tallies.until_foul (h := under h k) (h' := under h k') (Rel := fun a b => Rel a.1 b.1 ∧ a.2 = b.2) (bad := fun b => bad' b.1)
    (fun z t b r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact lawWith_leaves (stay z t.1 b) _ y hy)
    (fun z a b e => by
      unfold under
      rw [← e.2]
      exact .map (((like z a.1 b.1 e.1).couple h a.2).mono (fun r r' c => c.imp id fun c => ⟨c.1.1, c.1.2, c.2⟩) le_rfl le_rfl))
    A (s := (s, u)) (t := (t, u)) ⟨hs, rfl⟩ (fun r => if bad r.2.1 then 1 else g r.1) (fun r => if bad' r.2.1 then 1 else g r.1)
    (fun r => by split_ifs; exacts [le_rfl, hg _]) fun r r' c => by
      by_cases b : bad' r'.2.1
      · rw [if_pos b]; split_ifs; exacts [le_rfl, hg _]
      · obtain ⟨e, c, -⟩ := c.resolve_left b
        rw [if_neg b, if_neg fun a => b (same _ _ c a), e]
  rwa [one_mul, add_zero] at this
end Programs

section Three
variable {Q C L σ σ₁ σ₂ α : Type} {R : Q → Type} {RC : C → Type} {RL : L → Type}
  (h : (x : Q) → σ → PMF (R x × σ)) (h₁ : (x : C) → σ₁ → PMF (RC x × σ₁)) (h₂ : (x : L) → σ₂ → PMF (RL x × σ₂))
/-- The first and third host as draws, and the first and second. -/
def outer₁ : (x : Q ⊕ C ⊕ L) → σ × σ₂ → Prog C RC (Two R (Two RC RL) x × σ × σ₂)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> sample (h x s.1)
  | .inr (.inl x), s => (·, s) <$> call x
  | .inr (.inr x), s => (fun r => (r.1, s.1, r.2)) <$> sample (h₂ x s.2)
def outer₂ : (x : Q ⊕ C ⊕ L) → σ × σ₁ → Prog L RL (Two R (Two RC RL) x × σ × σ₁)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> sample (h x s.1)
  | .inr (.inl x), s => (fun r => (r.1, s.1, r.2)) <$> sample (h₁ x s.2)
  | .inr (.inr x), s => (·, s) <$> call x
theorem mean_outer₁ (p : Prog (Q ⊕ C ⊕ L) (Two R (Two RC RL)) α) (s : σ) (s₁ : σ₁) (s₂ : σ₂) (φ : α → ℝ≥0∞) :
    mean (lawWith h₁ (p.serve (outer₁ h h₂) (s, s₂)) s₁) (fun r => φ r.1.1) =
      mean (lawWith (Lock.beside h (Lock.beside h₁ h₂)) p (s, s₁, s₂)) fun r => φ r.1 := by
  rw [mean_lawWith_serve _ _ _ _ _ fun r => φ r.1.1,
    ← lawWith_abs (fun u : (σ × σ₂) × σ₁ => (u.1.1, u.2, u.1.2)) ?_ p ((s, s₂), s₁), mean_map]
  rintro (x | x | x) u <;> refine ext_mean fun g => ?_ <;>
    simp only [under, outer₁, Lock.beside, mean_map, mean_lawWith_sample, mean_lawWith_map, lawWith_call]
theorem mean_outer₂ (p : Prog (Q ⊕ C ⊕ L) (Two R (Two RC RL)) α) (s : σ) (s₁ : σ₁) (s₂ : σ₂) (φ : α → ℝ≥0∞) :
    mean (lawWith h₂ (p.serve (outer₂ h h₁) (s, s₁)) s₂) (fun r => φ r.1.1) =
      mean (lawWith (Lock.beside h (Lock.beside h₁ h₂)) p (s, s₁, s₂)) fun r => φ r.1 := by
  rw [mean_lawWith_serve _ _ _ _ _ fun r => φ r.1.1,
    ← lawWith_abs (fun u : (σ × σ₁) × σ₂ => (u.1.1, u.1.2, u.2)) ?_ p ((s, s₁), s₂), mean_map]
  rintro (x | x | x) u <;> refine ext_mean fun g => ?_ <;>
    simp only [under, outer₂, Lock.beside, mean_map, mean_lawWith_sample, mean_lawWith_map, lawWith_call]
theorem calls_outer₁ {p : Prog (Q ⊕ C ⊕ L) (Two R (Two RC RL)) α} {o : C → Bool} {n : ℕ}
    (hp : p.Calls (Sum.elim (fun _ => false) (Sum.elim o fun _ => false)) n) (s : σ × σ₂) : (p.serve (outer₁ h h₂) s).Calls o n := by
  have := Prog.Calls.serve (o' := o) (k := 1) (h := outer₁ h h₂) ?_ hp s
  · simpa only [one_mul] using this
  · rintro (x | x | x) s
    · exact fun _ => trivial
    · exact ⟨by simp, fun _ => trivial⟩
    · exact fun _ => trivial
theorem calls_outer₂ {p : Prog (Q ⊕ C ⊕ L) (Two R (Two RC RL)) α} {o : L → Bool} {n : ℕ}
    (hp : p.Calls (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) o)) n) (s : σ × σ₁) : (p.serve (outer₂ h h₁) s).Calls o n := by
  have := Prog.Calls.serve (o' := o) (k := 1) (h := outer₂ h h₁) ?_ hp s
  · simpa only [one_mul] using this
  · rintro (x | x | x) s
    · exact fun _ => trivial
    · exact fun _ => trivial
    · exact ⟨by simp, fun _ => trivial⟩
end Three

end RobustTools.Proof.Batch.Strict
