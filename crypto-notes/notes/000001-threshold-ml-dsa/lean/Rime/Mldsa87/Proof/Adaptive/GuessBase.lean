import Common.Hops.Proof.LawVal
import Rime.Mldsa87.Model.AdaptiveGame
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Finset Function Shared.Games Common
open scoped ENNReal

section
variable {Q Q' Q'' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem bind_assoc' (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) : (p >>= f) >>= g = p >>= fun a => f a >>= g :=
  Law.bind_assoc p f g
theorem map_bind' (f : α → β) (p : Prog Q R α) (g : β → Prog Q R γ) : (f <$> p) >>= g = p >>= fun a => g (f a) :=
  Law.bind_assoc ..
theorem bind_map' (f : β → γ) (p : Prog Q R α) (g : α → Prog Q R β) : f <$> (p >>= g) = p >>= fun a => f <$> g a :=
  Law.bind_assoc ..
theorem map_map' (f : β → γ) (g : α → β) (p : Prog Q R α) : f <$> (g <$> p) = (fun a => f (g a)) <$> p :=
  Law.bind_assoc ..
theorem serve_bind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r : α × σ => (f r.1).serve h r.2 := by
  show (p.bind f).serve h s = _
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (congrArg _ (funext fun (r : R x × σ) => ih r.1 r.2)).trans (Law.bind_assoc ..).symm
theorem serve_map (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) :
    (f <$> p).serve h s = (fun r : α × σ => (f r.1, r.2)) <$> p.serve h s := by
  show (p >>= fun a => pure (f a)).serve h s = _
  rw [serve_bind]; rfl
def twice (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : (y : Q') → τ → Prog Q'' R'' (R' y × τ)) :
    (x : Q) → σ × τ → Prog Q'' R'' (R x × (σ × τ)) :=
  fun x u => (fun r : (R x × σ) × τ => (r.1.1, r.1.2, r.2)) <$> (g x u.1).serve h u.2
theorem serve_serve (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : (y : Q') → τ → Prog Q'' R'' (R' y × τ))
    (p : Prog Q R α) (s : σ) (t : τ) :
    (p.serve g s).serve h t = (fun r : α × (σ × τ) => ((r.1, r.2.1), r.2.2)) <$> p.serve (twice g h) (s, t) := by
  induction p generalizing s t with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s t)
  | ask x k ih =>
    show ((g x s).bind fun r => (k r.1).serve g r.2).serve h t = _
    rw [show ((g x s).bind fun r => (k r.1).serve g r.2) = (g x s >>= fun r => (k r.1).serve g r.2) from rfl, serve_bind]
    show _ = _ <$> ((twice g h x (s, t)) >>= fun r => (k r.1).serve (twice g h) r.2)
    simp only [twice, map_bind', bind_map']
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
end

section
variable {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
  {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_le_until (bad : σ → Prop) (Rel : σ → τ → Prop) (stay : ∀ x s, bad s → ∀ r ∈ (h x s).support, bad r.2)
    (lost : ∀ a s, bad s → fin a s = 0) (last : ∀ a s t, ¬ bad s → Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), ¬ bad s → Rel s t →
      (∀ r s' t', ¬ bad s' → Rel s' t' → F (r, s') ≤ F' (r, t')) → (∀ r s', bad s' → F (r, s') = 0) →
      avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, ¬ bad s → Rel s t → Hop.val h fin p s ≤ Hop.val h' fin' p t := by
  have zero (p : Prog Q R α) : ∀ s, bad s → Hop.val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p with
  | ret a => intro s t b e; rw [val_ret, val_ret]; exact last a s t b e
  | draw q k ih => intro s t b e; rw [val_draw, val_draw]; exact avg_le_avg fun c _ => ih c s t b e
  | ask x k ih =>
    intro s t b e; rw [val_ask, val_ask]
    exact step x s t _ _ b e (fun r s' t' b' e' => ih r s' t' b' e') fun r s' b' => zero _ s' b'
end
section
variable {I Q α Z σ τ : Type} {R : Q → Type} {V : Z → Type}
theorem on_le_until [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)}
    {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)}
    {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
    (bad : σ → Prop) (Rel : ((z : Z) → V z) → σ → τ → Prop)
    (first : ∀ g (F : I × σ → ℝ≥0∞) (F' : I × τ → ℝ≥0∞), (∀ i s t, ¬ bad s → Rel g s t → F (i, s) ≤ F' (i, t)) →
      avg (fixed g f) F ≤ avg (fixed g f') F')
    (stay : ∀ g x s, bad s → ∀ r ∈ (fixed g (h x s)).support, bad r.2)
    (lost : ∀ g a s, bad s → fixed g (l a s) true = 0)
    (step : ∀ g x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), ¬ bad s → Rel g s t →
      (∀ r s' t', ¬ bad s' → Rel g s' t' → F (r, s') ≤ F' (r, t')) → (∀ r s', bad s' → F (r, s') = 0) →
      avg (fixed g (h x s)) F ≤ avg (fixed g (h' x t)) F')
    (last : ∀ g a s t, ¬ bad s → Rel g s t → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (first g _ _ fun i s t b r => val_le_until bad (Rel g) (stay g) (lost g) (last g) (step g) (A i) s t b r).trans
      le_self_add
  simpa [lazy_pure] using this
end

variable {ρ : Row} {W : World ρ.n} {Φ : Face (signer ρ W)} (tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans)
abbrev joint (x : Tests) : (y : Φ.O ⊕ Act ρ W) → Kept ρ W × Model.State ρ W →
    Prog Φ.Z Φ.V (Replies Φ y × (Kept ρ W × Model.State ρ W)) :=
  twice (reach tr x) (Model.host x Φ)
def opening' (x : Tests) : Prog Φ.Z Φ.V (Keys ρ W × (Kept ρ W × Model.State ρ W)) :=
  (setup.via Φ.text) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (start tr y.1).serve (Model.host x Φ) y.2
def final' (k : Counts) (least : Prop) (weak : Bool) (f : Output ρ W) (u : Kept ρ W × Model.State ρ W) : Prog Φ.Z Φ.V Bool :=
  (Model.final k least weak (f, 0) u.2).via Φ.text
theorem guess_on (x : Tests) (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) :
    Model.chance x Φ k least weak (guess tr x A) =
      (Game.on Φ.ν (opening' tr x) (joint tr x) (final' k least weak)).chance A := by
  unfold Model.chance Model.game
  rw [chance_on, chance_on]
  congr 2
  unfold play opening' final' guess
  simp only [bind_assoc', map_bind', bind_map', map_map', serve_map, serve_bind, serve_serve]
end Rime.Mldsa87.MaskedForm.Model.Adaptive
