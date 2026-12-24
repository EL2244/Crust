import Rime.Proof.KeyGeneration.ShellEufSeed
import Rime.Proof.Tools.PrimLaw
open Common.Hop
noncomputable section
namespace Rime.Shake.Identity.Token
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool
open scoped ENNReal
variable {Z α α' β β' : Type} {V : Z → Type} (g : (z : Z) → V z)
def Cp (R : α → α' → Prop) (p : Prog Z V α) (p' : Prog Z V α') : Prop :=
  ∀ F F' : _ → ℝ≥0∞, (∀ a b, R a b → F a ≤ F' b) → avg (fixed g p) F ≤ avg (fixed g p') F'
def Cq (R : α → α' → Prop) (D : (Key → α) → (Key → α') → Prop) (p : Prog Z V α) (p' : Prog Z V α') : Prop :=
  ∀ F F' : _ → ℝ≥0∞, (∀ a b, R a b → F a ≤ F' b) →
    (∀ u u', D u u' → avg (unif Key) (fun t => F (u t)) ≤ avg (unif Key) fun t => F' (u' t)) →
    avg (fixed g p) F ≤ avg (fixed g p') F'
variable {g} {R : α → α' → Prop} {S : β → β' → Prop} {D : (Key → α) → (Key → α') → Prop} {E : (Key → β) → (Key → β') → Prop}
  {p : Prog Z V α} {p' : Prog Z V α'} {f : α → Prog Z V β} {f' : α' → Prog Z V β'}
theorem avg_fixed_bind (p : Prog Z V α) (f : α → Prog Z V β) (F : β → ℝ≥0∞) :
    avg (fixed g (p >>= f)) F = avg (fixed g p) fun a => avg (fixed g (f a)) F := by rw [fixed_bind, Hyb.avg_bind']
theorem avg_fixed_draw (q : PMF α) (f : α → Prog Z V β) (F : β → ℝ≥0∞) :
    avg (fixed g (.draw q f)) F = avg q fun a => avg (fixed g (f a)) F := Hyb.avg_bind' ..
theorem cp_pure {a : α} {b : α'} (h : R a b) : Cp g R (pure a) (pure b) := fun F F' e => by
  rw [fixed_pure, fixed_pure, avg_pure, avg_pure]; exact e a b h
theorem Cp.bind (h : Cp g R p p') (h' : ∀ a b, R a b → Cp g S (f a) (f' b)) : Cp g S (p >>= f) (p' >>= f') := fun F F' e => by
  rw [avg_fixed_bind, avg_fixed_bind]; exact h _ _ fun a b r => h' a b r F F' e
theorem Cp.map {m : α → β} {m' : α' → β'} (h : Cp g R p p') (h' : ∀ a b, R a b → S (m a) (m' b)) : Cp g S (m <$> p) (m' <$> p') :=
  h.bind fun a b r => cp_pure (h' a b r)
theorem Cp.mono {R' : α → α' → Prop} (h : Cp g R p p') (h' : ∀ a b, R a b → R' a b) : Cp g R' p p' :=
  fun F F' e => h F F' fun a b r => e a b (h' a b r)
theorem cp_same {P : α → Prop} (h : Leaves P p) : Cp g (fun a b => a = b ∧ P a) p p :=
  fun _ _ e => avg_le_avg fun a m => e a a ⟨rfl, Shell.leaves_fixed g h a m⟩
theorem cp_refl (p : Prog Z V α) : Cp g (· = ·) p p := (cp_same (leaves_true p)).mono fun _ _ h => h.1
theorem cp_both {f' : α → Prog Z V β'} (p : Prog Z V α) (h : ∀ a, Cp g S (f a) (f' a)) : Cp g S (p >>= f) (p >>= f') :=
  (cp_refl p).bind fun a _ e => e ▸ h a
theorem cp_maps {m : α → β} {m' : α → β'} (p : Prog Z V α) (h : ∀ a, S (m a) (m' a)) : Cp g S (m <$> p) (m' <$> p) :=
  cp_both p fun a => cp_pure (h a)
theorem cp_each {n : ℕ} {q : Fin n → Prog Z V α} {q' : Fin n → Prog Z V α'} {P : Fin n → α → α' → Prop}
    (h : ∀ j, Cp g (P j) (q j) (q' j)) : Cp g (fun v v' => ∀ j, P j (v j) (v' j)) (each n q) (each n q') := by
  induction n with
  | zero => exact cp_pure fun j => j.elim0
  | succ n ih =>
    exact (h 0).bind fun a b e => (ih (P := fun j => P j.succ) fun j => h j.succ).bind fun v v' u => cp_pure fun j => Fin.cases e u j
theorem Cp.of_eq {Z' : Type} {V' : Z' → Type} {g' : (z : Z') → V' z} {q : Prog Z' V' α} {q' : Prog Z' V' α'} (h : Cp g R p p')
    (e : fixed g' q = fixed g p) (e' : fixed g' q' = fixed g p') : Cp g' R q q' := fun F F' u => by
  rw [e, e']; exact h F F' u
theorem cp_token {k : Key → Prog Z V α} {k' : Key → Key → Prog Z V α'} (h : ∀ t t', Cp g R (k t) (k' t' t)) :
    Cp g R (.draw (unif Key) k) (.draw (unif Key) fun t' => .draw (unif Key) (k' t')) := fun F F' e => by
  simp only [avg_fixed_draw]
  rw [Hyb.avg_comm]
  exact avg_le_avg fun t _ => (avg_const (unif Key) _).ge.trans (avg_le_avg fun t' _ => h t t' F F' e)
theorem cp_draw {q : PMF β} {k : β → Prog Z V α} {k' : β → Prog Z V α'} (h : ∀ t, Cp g R (k t) (k' t)) :
    Cp g R (.draw q k) (.draw q k') := fun F F' e => by
  simp only [avg_fixed_draw]; exact avg_le_avg fun t _ => h t F F' e
theorem Cp.cq (h : Cp g R p p') : Cq g R D p p' := fun F F' e _ => h F F' e
theorem Cp.then (h : Cp g R p p') (h' : ∀ a b, R a b → Cq g S E (f a) (f' b)) : Cq g S E (p >>= f) (p' >>= f') := fun F F' e d => by
  rw [avg_fixed_bind, avg_fixed_bind]; exact h _ _ fun a b r => h' a b r F F' e d
theorem cq_family {u : Key → α} {u' : Key → α'} (h : D u u') :
    Cq g R D (.draw (unif Key) fun t => pure (u t)) (.draw (unif Key) fun t => pure (u' t)) := fun F F' _ d => by
  simp only [avg_fixed_draw, fixed_pure, avg_pure]; exact d u u' h
theorem Cq.bind (h : Cq g R D p p') (h' : ∀ a b, R a b → Cp g S (f a) (f' b))
    (d : ∀ u u', D u u' → Cp g S (.draw (unif Key) fun t => f (u t)) (.draw (unif Key) fun t => f' (u' t))) :
    Cp g S (p >>= f) (p' >>= f') := fun F F' e => by
  rw [avg_fixed_bind, avg_fixed_bind]
  refine h _ _ (fun a b r => h' a b r F F' e) fun u u' r => ?_
  simpa only [avg_fixed_draw] using d u u' r F F' e
theorem Cp.le {p p' : Prog Z V Bool} (h : Cp g (· = ·) p p') : fixed g p true ≤ fixed g p' true := by
  rw [← avg_true, ← avg_true]; exact h _ _ fun _ _ e => e ▸ le_rfl
end Rime.Shake.Identity.Token
