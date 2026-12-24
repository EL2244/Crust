-- Counterpart under static corruption: `MoulinHelped.Proof.LinkStepIdeal`.
import Common.Hops.Proof.On
import Common.Hops.Proof.Table
import MoulinHelped.Adaptive.OnBytes.Proof.LinkWatch
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Step
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
section
variable {I Q α β Z Z' σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
theorem fixed_via (r : (z : Z) → Prog Z' V' (V z)) (g : (z : Z) → V z) (g' : (z : Z') → V' z) (h : ∀ z, fixed g' (r z) = .pure (g z))
    (p : Prog Z V β) : fixed g' (p.via r) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact (fixed_bind g' (r z) _).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem serve_map {γ : Type} (h : (x : Q) → σ → Prog Z V (R x × σ)) (f : β → γ) (p : Prog Q R β) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := Law.serve_bind ..
theorem val_le_lost {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (bad : σ → Prop) (Rel : σ → τ → Prop) (stay : ∀ x s, bad s → ∀ r ∈ (h x s).support, bad r.2) (lost : ∀ a s, bad s → fin a s = 0)
    (step : ∀ x s t F F', Rel s t → (∀ r s', bad s' → F (r, s') = 0) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      avg (h x s) F ≤ avg (h' x t) F') (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t) (p : Prog Q R α) :
    ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have zero (p : Prog Q R α) : ∀ s, bad s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p with
  | ret a => exact fun s t r => by rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => exact fun s t r => by rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t r
  | ask x k ih =>
    intro s t r; rw [val_ask, val_ask]
    exact step x s t _ (fun r => val h' fin' (k r.1) r.2) r (fun r s' b => zero _ _ b) fun r s' t' u => ih r s' t' u
theorem on_le_lost [∀ z, Countable (V' z)] {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (e : Z → Z')
    (m : (z : Z) → V' (e z) → V z) (inj : Injective e) (law : ∀ z, (ν' (e z)).map (m z) = ν z)
    {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
    {f' : Prog Z' V' (I × τ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {l' : α → τ → Prog Z' V' Bool}
    (bad : σ → Prop) (Rel : σ → τ → Prop) (all : ∀ g', let g := fun z => m z (g' (e z))
      (∀ F F', (∀ i s t, Rel s t → F (i, s) ≤ F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g' f') F') ∧
      (∀ x s, bad s → ∀ r ∈ (fixed g (h x s)).support, bad r.2) ∧ (∀ a s, bad s → fixed g (l a s) true = 0) ∧
      (∀ x s t F F', Rel s t → (∀ r s', bad s' → F (r, s') = 0) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
        avg (fixed g (h x s)) F ≤ avg (fixed g' (h' x t)) F') ∧
      ∀ a s t, Rel s t → fixed g (l a s) true ≤ fixed g' (l' a t) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν' f' h' l').chance A := by
  rw [chance_on, chance_on, ← Moment.tables.1 _ _ _ _ _ ν ν' e m _ inj law]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν' ((play f h l A).via fun z => m z <$> call (e z)) (play f' h' l' A) (pure false) 1 0 fun g' => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := all g'
    rw [fixed_via _ (fun z => m z (g' (e z))) g' (fun _ => rfl), play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (a1 _ _ fun i s t r => val_le_lost bad Rel a2 a3 a4 a5 (A i) s t r).trans le_self_add
  simpa [lazy_pure] using this
end
variable {G : Setup} {α β : Type} (k : Kit G)
/-- The steps over ideal channels, where a fall shows what the party held by the numbers of its runs. -/
def stepI : (x : StepCall G) → Stand G → X (x.Reply × Stand G)
  | .move x, z => z.answer (.move x)
  | .reply c r p .., z => z.answer (.move (.reply c r p))
  | .next c r p, z => z.answer (.move (.online (.next c r p)))
  | .fastSign c ts msg x, z => z.answer (.move (.online (.fastSign c ts msg x)))
  | .fastNext c r x, z => z.answer (.move (.online (.fastNext c r x)))
  | .sends .., z => pure (false, z)
  | .fall j, z => (StepCall.fall j).answer z
def lowI : (y : StepCall G ⊕ SecretCall G) → Stand G × HiddenStore G → Mc (Beneath G y × Stand G × HiddenStore G)
  | .inl x, σ => (fun r => (r.1, r.2, σ.2)) <$> onOra (stepI x σ.1)
  | .inr y, σ => (fun r => (r.1, σ.1, r.2)) <$> onCell (σ.2.answer k y)
def ideal (last : α → Stand G → X Bool) : Game (Party G → Bytes) (Vault.Reply (G := G)) α :=
  .on (laws Ora.law Cell.law) ((fun r => (r.1, .init, r.2)) <$> HiddenStore.first k) (fun x σ => (x.answer true).serve (lowI k) σ)
    fun a σ => onOra (last a σ.1)
instance : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
instance : ∀ z : Cell, Countable z.Ans := fun z => by rcases z with (_ | _ | _) | _ | _ | _ | _ <;> infer_instance
instance : ∀ z, Countable (Two Ora.Ans Cell.Ans z) := fun | .inl _ | .inr _ => inferInstance
end MoulinHelped.Adaptive.OnBytes.Linking.Step
