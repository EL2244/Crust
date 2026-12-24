import Graupel.Adaptive.Keygen.Proof.RoundsBack.Primes.Plan
import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Base
/-! # Early reads of cells of points change no mean -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Prime.Spreading
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Links (Tools)
open Graupel.Keygen.Links.Trim (Near Calm)
open Wire (Notes Note noting)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {c : Count} {α β : Type}

abbrev Call (Λ : Tools) (T N : ℕ) (F : Primitives E) := (Solo.Call T N F ⊕ Names) ⊕ Note Λ
theorem law_left (x) (t : Notes Λ) (l) : both T N h F c (.inl x) (t, l) = (single T N h F c x l).map fun r => (r.1, t, r.2) := by
  simp only [both, under, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem law_some {z a} {t : Notes Λ} (e : t z = some a) (l) : both T N h F c (.inr (.read z)) (t, l) = .pure (a, t, l) := by
  simp only [both, under, noting, e, Option.elim_some, lawWith_pure, PMF.pure_map]
theorem law_none {z} {t : Notes Λ} (e : t z = none) (l) :
    both T N h F c (.inr (.read z)) (t, l) = (Wire.Cell.law Λ (.inr z)).map fun a => (a, update t z (some a), l) := by
  simp only [both, under, noting, e, Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem law_write (z a) (t : Notes Λ) (l) : both T N h F c (.inr (.write z a)) (t, l) = .pure ((), update t z a, l) := by
  simp only [both, under, noting, lawWith_pure, PMF.pure_map]
theorem law_fill (z a) (t : Notes Λ) (l) : both T N h F c (.inr (.fill z a)) (t, l) =
    .pure ((t (.inr (.inl z))).getD a, update t (.inr (.inl z)) (some ((t (.inr (.inl z))).getD a)), l) := by
  simp only [both, under, noting, lawWith_pure, PMF.pure_map]
/-- What a search finds. -/
def found (x : Wire.Spot) (t : Notes Λ) : Option MoulinUnaided.Bits :=
  if e : ∃ y : Digest × Keygen.Links.Vow, t (.inl (x.1, x.2.1, y.1)) = some y.2 ∧ y.2.1 = x.2.2 then some e.choose.2.2 else none
theorem law_search (x) (t : Notes Λ) (l) : both T N h F c (.inr (.search x)) (t, l) = .pure (found x t, t, l) := by
  simp only [both, under, noting, lawWith_pure, PMF.pure_map]; rfl

/-- A cell of a point. -/
def Pointed : Wire.Spot ⊕ Wire.Secret Λ → Prop | .inr (.inl (_, _, _, .point ..)) => True | _ => False
/-- No cell of a point is filled. -/
def Plain : Call Λ T N F → Prop | .inr (.fill z _) => ¬ Pointed (.inr (.inl z)) | _ => True
variable (h c) (φ : α → Lone T N F → ℝ≥0∞)
def value (p : Wire.Under T N F Λ α) (u : Notes Λ × Lone T N F) : ℝ≥0∞ := mean (lawWith (both T N h F c) p u) fun r => φ r.1 r.2.2
variable {h c φ}
theorem value_ask (x) (k : _ → Wire.Under T N F Λ α) (u) :
    value h c φ (.ask x k) u = mean (both T N h F c x u) fun r => value h c φ (k r.1) r.2 := mean_bind ..
theorem value_draw {γ : Type} (μ : PMF γ) (k : γ → Wire.Under T N F Λ α) (u) :
    value h c φ (.draw μ k) u = mean μ fun a => value h c φ (k a) u := mean_bind ..
theorem touch {z} (o : Pointed z) {p : Wire.Under T N F Λ α} (calm : Calm Plain p) {t : Notes Λ} (e : t z = none) (l) :
    value h c φ p (t, l) = mean (Wire.Cell.law Λ (.inr z)) fun v => value h c φ p (update t z v, l) := by
  induction p generalizing t l with
  | ret a => simp only [value, lawWith, mean_pure, mean_const]
  | draw μ k ih => simp only [value_draw]; rw [mean_comm]; exact congrArg _ (funext fun a => ih a (calm a) e l)
  | ask x k ih =>
    simp only [value_ask]
    rcases x with x | (y | ⟨y, a⟩ | ⟨y, a⟩ | x)
    · simp only [law_left, mean_map]
      rw [mean_comm]; exact congrArg _ (funext fun r => ih r.1 (calm.2 _) e r.2)
    · by_cases q : y = z
      · subst q
        rw [law_none e, mean_map]
        exact congrArg _ (funext fun v => by rw [law_some (update_self ..), mean_pure])
      rcases m : t y with _ | a
      · have e' (v) := law_none (h := h) (c := c) ((update_of_ne q (some v) t).trans m) l
        simp only [law_none m, e', mean_map]
        rw [mean_comm]
        exact congrArg _ (funext fun a => (ih a (calm.2 _) ((update_of_ne (Ne.symm q) ..).trans e) l).trans
          (congrArg _ (funext fun v => by rw [update_comm q])))
      · have e' (v) := law_some (h := h) (c := c) ((update_of_ne q (some v) t).trans m) l
        simp only [law_some m, e', mean_pure]
        exact ih a (calm.2 _) e l
    · simp only [law_write, mean_pure]
      by_cases q : y = z
      · subst q; simp only [update_idem, mean_const]
      exact (ih () (calm.2 _) ((update_of_ne (Ne.symm q) ..).trans e) l).trans (congrArg _ (funext fun v => by rw [update_comm q]))
    · have q : (.inr (.inl y) : Wire.Spot ⊕ Wire.Secret Λ) ≠ z := fun q => calm.1 (q ▸ o)
      simp only [law_fill, mean_pure, update_of_ne q]
      exact (ih _ (calm.2 _) ((update_of_ne (Ne.symm q) ..).trans e) l).trans (congrArg _ (funext fun v => by rw [update_comm q]))
    · have same (v) : found x (update t z v) = found x t := by
        have ne (y) : (.inl y : Wire.Spot ⊕ Wire.Secret Λ) ≠ z := by rintro rfl; exact o
        simp only [found, update_of_ne (ne _)]
      simp only [law_search, mean_pure, same]
      exact ih _ (calm.2 _) e l

/-- The second program is the first with further reads of cells of points. -/
inductive Padded : Wire.Under T N F Λ α → Wire.Under T N F Λ α → Prop
  | ret a : Padded (.ret a) (.ret a)
  | draw {γ : Type} (μ : PMF γ) {k k'} : (∀ a, Padded (k a) (k' a)) → Padded (.draw μ k) (.draw μ k')
  | ask x {k k'} : (∀ a, Padded (k a) (k' a)) → Padded (.ask x k) (.ask x k')
  | touch {z p k} : Pointed z → (∀ a, Padded p (k a)) → Padded p (.ask (.inr (.read z)) k)
theorem Padded.value {p p' : Wire.Under T N F Λ α} (e : Padded p p') (calm : Calm Plain p) (u) : value h c φ p u = value h c φ p' u := by
  induction e generalizing u with
  | ret a => rfl
  | draw μ _ ih => simp only [value_draw]; exact congrArg _ (funext fun a => ih a (calm a) u)
  | ask x _ ih => simp only [value_ask]; exact congrArg _ (funext fun r => ih r.1 (calm.2 _) r.2)
  | @touch z p k o _ ih =>
    obtain ⟨t, l⟩ := u
    rw [value_ask]
    rcases m : t z with _ | a
    · rw [law_none m, mean_map, Spreading.touch o calm m]; exact congrArg _ (funext fun a => ih a calm _)
    · rw [law_some m, mean_pure]; exact ih a calm _
theorem Padded.refl (p : Wire.Under T N F Λ α) : Padded p p := by
  induction p with
  | ret a => exact .ret a
  | draw μ k ih => exact .draw μ ih
  | ask x k ih => exact .ask x ih
theorem Padded.bind {p p' : Wire.Under T N F Λ α} (e : Padded p p') {f f' : α → Wire.Under T N F Λ β} (e' : ∀ a, Padded (f a) (f' a)) :
    Padded (p >>= f) (p' >>= f') := by
  induction e with
  | ret a => exact e' a
  | draw μ _ ih => exact .draw μ ih
  | ask x _ ih => exact .ask x ih
  | touch o _ ih => exact .touch o ih
/-- A program that reads cells of points alone. -/
inductive Reads : Wire.Under T N F Λ α → Prop
  | ret a : Reads (.ret a)
  | read {z k} : Pointed z → (∀ a, Reads (k a)) → Reads (.ask (.inr (.read z)) k)
theorem Reads.bind {p : Wire.Under T N F Λ α} (e : Reads p) {f : α → Wire.Under T N F Λ β} (e' : ∀ a, Reads (f a)) : Reads (p >>= f) := by
  induction e with
  | ret a => exact e' a
  | read o _ ih => exact .read o ih
theorem Reads.each : ∀ {n : ℕ} {f : Fin n → Wire.Under T N F Λ α}, (∀ i, Reads (f i)) → Reads (each n f)
  | 0, _, _ => .ret _
  | _ + 1, _, e => (e 0).bind fun _ => (Reads.each fun i => e i.succ).bind fun _ => .ret _
theorem Reads.before {q : Wire.Under T N F Λ β} (e : Reads q) (p : Wire.Under T N F Λ α) : Padded p (q >>= fun _ => p) := by
  induction e with
  | ret a => exact .refl p
  | read o _ ih => exact .touch o ih
theorem padded_via {m : (x : Call Λ T N F) → Wire.Under T N F Λ _} (e : ∀ x, Padded (call x) (m x)) (p : Wire.Under T N F Λ α) :
    Padded p (p.via m) := by
  induction p with
  | ret a => exact .ret a
  | draw μ k ih => exact .draw μ ih
  | ask x k ih => exact (e x).bind ih
theorem padded_serve {Q σ : Type} {R : Q → Type} {L L' : (x : Q) → σ → Wire.Under T N F Λ (R x × σ)} (e : ∀ x s, Padded (L x s) (L' x s))
    (p : Prog Q R α) (s) : Padded (p.serve L s) (p.serve L' s) := by
  induction p generalizing s with
  | ret a => exact .ret _
  | draw μ k ih => exact .draw μ fun a => ih a s
  | ask x k ih => exact (e x s).bind fun r => ih r.1 r.2
end Graupel.Adaptive.Keygen.RoundsBack.Prime.Spreading
