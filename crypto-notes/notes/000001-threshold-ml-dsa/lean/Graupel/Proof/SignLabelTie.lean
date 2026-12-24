import Common.OracleGames.Proof.ReprogramWhole
import Common.Tools.Prog
import Graupel.LockHides.Proof.Each
import Graupel.LockHides.Proof.Law
import Graupel.LockHides.Proof.Lead
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Common Common.Hop Common.Reprogram
noncomputable section
namespace Graupel.Proof.Sign.Labels
open Classical Function Common
open Graupel.Lock (avg_then fixed_play fixed_told told_via told_each)
open Common.Reprogram (unif_prod unif_equiv)
open scoped ENNReal
variable {I Q Z Z' α α' β β' σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

def Tied (S : α → β → Prop) (p : PMF α) (q : PMF β) : Prop :=
  ∀ (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞), (∀ a b, S a b → F a = F' b) → avg p F = avg q F'
def Both (Rel : σ → τ → Prop) (a : α × σ) (b : α × τ) : Prop := a.1 = b.1 ∧ Rel a.2 b.2
variable {S : α → β → Prop} {S' : α' → β' → Prop} {p : PMF α} {q : PMF β}
theorem Tied.pure {a b} (h : S a b) : Tied S (.pure a) (.pure b) := fun F F' u => by rw [avg_pure, avg_pure, u a b h]
theorem Tied.bind {f : α → PMF α'} {g : β → PMF β'} (h : Tied S p q) (k : ∀ a b, S a b → Tied S' (f a) (g b)) :
    Tied S' (p.bind f) (q.bind g) := fun F F' u => by
  rw [avg_then, avg_then]; exact h _ _ fun a b s => k a b s F F' u
theorem Tied.map {f : α → α'} {g : β → β'} (h : Tied S p q) (k : ∀ a b, S a b → S' (f a) (g b)) :
    Tied S' (p.map f) (q.map g) := h.bind fun a b s => .pure (k a b s)
theorem Tied.refl (p : PMF α) : Tied Eq p p := fun _ _ u => congrArg _ (funext fun a => u a a rfl)
theorem Tied.same {f : α → PMF α'} {g : α → PMF β'} (k : ∀ a, Tied S' (f a) (g a)) : Tied S' (p.bind f) (p.bind g) :=
  (Tied.refl p).bind fun a _ e => e ▸ k a
theorem Tied.maps {f : α → α'} {g : α → β'} (k : ∀ a, S' (f a) (g a)) : Tied S' (p.map f) (p.map g) :=
  .same fun a => .pure (k a)
theorem Tied.left {f : α → PMF α'} {r : PMF β'} (k : ∀ a, Tied S' (f a) r) : Tied S' (p.bind f) r :=
  PMF.bind_const p r ▸ .same k
theorem Tied.right {g : β → PMF β'} {r : PMF α'} (k : ∀ b, Tied S' r (g b)) : Tied S' r (q.bind g) :=
  PMF.bind_const q r ▸ .same k
theorem Tied.each {n : ℕ} {p : Fin n → PMF α} {q : Fin n → PMF β} (h : ∀ i, Tied S (p i) (q i)) :
    Tied (fun a b => ∀ i, S (a i) (b i)) (Common.each n p) (Common.each n q) := by
  induction n with
  | zero => exact .pure fun i => i.elim0
  | succ n ih => exact (h 0).bind fun a b s => (ih fun i => h i.succ).bind fun _ _ t => .pure (Fin.cases s t)

theorem val_tied {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ → ℝ≥0∞} (Rel : σ → τ → Prop) (last : ∀ a s t, Rel s t → fin a s = fin' a t)
    (step : ∀ x s t, Rel s t → Tied (Both Rel) (h x s) (h' x t)) (A : Prog Q R α) :
    ∀ s t, Rel s t → val h fin A s = val h' fin' A t := by
  induction A with
  | ret a => intro s t r; rw [val_ret, val_ret, last a s t r]
  | draw p k ih => intro s t r; rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s t r)
  | ask x k ih =>
    intro s t r; rw [val_ask, val_ask]
    exact step x s t r _ _ fun a b u => u.1 ▸ ih a.1 a.2 b.2 u.2
theorem with_tied {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (Rel : σ → τ → Prop)
    (step : ∀ x s t, Rel s t → Tied (Both Rel) (h x s) (h' x t)) (A : Prog Q R α) :
    ∀ s t, Rel s t → Tied (Both Rel) (lawWith h A s) (lawWith h' A t) := by
  induction A with
  | ret a => exact fun s t r => .pure ⟨rfl, r⟩
  | draw p k ih => exact fun s t r => .same fun b => ih b s t r
  | ask x k ih => exact fun s t r => (step x s t r).bind fun a b u => u.1 ▸ ih a.1 a.2 b.2 u.2
theorem fixed_via {g : (z : Z') → V' z} {r : (z : Z) → Prog Z' V' (V z)} {G : (z : Z) → V z}
    (h : ∀ z, fixed g (r z) = .pure (G z)) (A : Prog Z V α) : fixed g (A.via r) = fixed G A := by
  rw [fixed_told, told_via, fixed_told G]; simp only [← fixed_told, h]
theorem fixed_each (g : (z : Z) → V z) {n : ℕ} (f : Fin n → Prog Z V α) : fixed g (each n f) = each n fun i => fixed g (f i) := by
  simp only [fixed_told, told_each]
theorem fixed_sample (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
theorem fixed_call (g : (z : Z) → V z) (z : Z) : fixed g (call z) = .pure (g z) := rfl
theorem on_tied (T : Tables) [∀ z, Countable (V' z)] {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (e : Z → Z')
    (m : (z : Z) → V' (e z) → V z) (inj : Injective e) (law : ∀ z, (ν' (e z)).map (m z) = ν z)
    {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
    {f' : Prog Z' V' (I × τ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {l' : α → τ → Prog Z' V' Bool} (Rel : σ → τ → Prop)
    (first : ∀ g, Tied (Both Rel) (fixed (fun z => m z (g (e z))) f) (fixed g f'))
    (step : ∀ g x s t, Rel s t → Tied (Both Rel) (fixed (fun z => m z (g (e z))) (h x s)) (fixed g (h' x t)))
    (last : ∀ g a s t, Rel s t → fixed (fun z => m z (g (e z))) (l a s) = fixed g (l' a t)) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A = (Game.on ν' f' h' l').chance A := by
  have le (p p' : Prog Z' V' Bool) (u : ∀ g, fixed g p true = fixed g p' true) :
      lazy ν' p (fun _ => none) true ≤ lazy ν' p' (fun _ => none) true := by
    simpa [lazy_pure] using lazy_le ν' p p' (pure false) 1 0 fun g => by rw [u, one_mul, add_zero]; exact le_self_add
  have u (g) : fixed g ((play f h l A).via fun z => m z <$> call (e z)) true = fixed g (play f' h' l' A) true := by
    rw [fixed_via (G := fun z => m z (g (e z))) fun _ => rfl, fixed_play, fixed_play]
    exact first g _ _ fun a b r => r.1 ▸ val_tied Rel (fun a s t r => by rw [last g a s t r]) (step g) _ _ _ r.2
  rw [chance_on, chance_on, ← T.1 _ _ _ _ _ ν ν' e m _ inj law, le_antisymm (le _ _ u) (le _ _ fun g => (u g).symm)]

variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
theorem unif_fst [Fintype (α × β)] : (unif (α × β)).map Prod.fst = unif α := by
  rw [Lock.unif_same _ (instFintypeProd α β)]
  exact (Reprogram.unif_prod _).trans ((congrArg _ (funext fun a => PMF.bind_const _ _)).trans (PMF.bind_pure _))
theorem unif_snd [Fintype (α × β)] : (unif (α × β)).map Prod.snd = unif β := by
  rw [Lock.unif_same _ (instFintypeProd α β)]
  exact (Reprogram.unif_prod _).trans ((PMF.bind_const _ _).trans (PMF.bind_pure _))
theorem unif_each (n : ℕ) [Fintype (Fin n → α)] : unif (Fin n → α) = each n fun _ => unif α := by
  convert Lock.unif_each n α
omit [Fintype α] [Nonempty α] in
theorem rare (p : PMF α) (key : α → β) (law : p.map key = unif β) (E : α → Prop) (h : ∀ a a', E a → E a' → key a = key a') :
    p.map E True ≤ (Fintype.card β : ℝ≥0∞)⁻¹ := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  by_cases x : ∃ a, E a
  · obtain ⟨a, x⟩ := x
    rw [← PMF.uniformOfFintype_apply (key a), ← PMF.toOuterMeasure_apply_singleton, ← show _ = PMF.uniformOfFintype β from law,
      PMF.toOuterMeasure_map_apply]
    exact p.toOuterMeasure.mono fun b hb => h b a (of_eq_true hb) x
  · rw [show E ⁻¹' {True} = ∅ from Set.eq_empty_of_forall_notMem fun a ha => x ⟨a, of_eq_true ha⟩]; simp
end Graupel.Proof.Sign.Labels
