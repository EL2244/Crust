import Common.Hops.Proof.Basic
import Common.OracleGames.Proof.WholeTop
import Common.Tools.Mean
import Common.Tools.Prog
import Quantum.Proof.BaseServe
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Tools.BoxSpec
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Rest.Core.Join
open Classical Function Shared.Games Common
open scoped ENNReal
variable {I I' Q Q' α β σ τ κ Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem val_ret (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞) (a : α) (s : σ) : val h fin (.ret a) s = fin a s :=
  avg_pure _ _
theorem val_draw (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞) (q : PMF β) (k : β → Prog Q R α) (s : σ) :
    val h fin (.draw q k) s = mean q fun b => val h fin (k b) s := avg_bind _ _ _
theorem val_ask (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞) (x : Q) (k : R x → Prog Q R α) (s : σ) :
    val h fin (.ask x k) s = mean (h x s) fun r => val h fin (k r.1) r.2 := avg_bind _ _ _
theorem val_le {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ → ℝ≥0∞} (Rel : σ → τ → Prop) (dead : σ → Prop) (lost : ∀ a s, dead s → fin a s = 0)
    (stays : ∀ x s, dead s → ∀ r ∈ (h x s).support, dead r.2) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ r s', dead s' → F (r, s') = 0) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      mean (h x s) F ≤ mean (h' x t) F') (p : Prog Q R α) :
    (∀ s, dead s → val h fin p s = 0) ∧ ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  induction p with
  | ret a => exact ⟨fun s d => (val_ret ..).trans (lost a s d), fun s t e => by rw [val_ret, val_ret]; exact last a s t e⟩
  | draw q k ih =>
    refine ⟨fun s d => ?_, fun s t e => ?_⟩
    · rw [val_draw]; exact nonpos_iff_eq_zero.1 (mean_le _ fun b _ => ((ih b).1 s d).le)
    · rw [val_draw, val_draw]; exact mean_mono _ fun b _ => (ih b).2 s t e
  | ask x k ih =>
    refine ⟨fun s d => ?_, fun s t e => ?_⟩
    · rw [val_ask]; exact nonpos_iff_eq_zero.1 (mean_le _ fun r hr => ((ih r.1).1 r.2 (stays x s d r hr)).le)
    · rw [val_ask, val_ask]; exact step x s t _ _ e (fun r s' d => (ih r).1 s' d) fun r s' t' e' => (ih r).2 s' t' e'

def ext (h : (y : Q') → τ → PMF (R' y × τ)) : (c : Q' ⊕ Empty) → τ → PMF (Two R' Nothing c × τ)
  | .inl y => h y
  | .inr e => e.elim
theorem lawWith_keeps (h : (y : Q') → τ → PMF (R' y × τ)) (ν : (z : Empty) → PMF (Nothing z))
    (p : Prog (Q' ⊕ Empty) (Two R' Nothing) β) (T) (t : τ) :
    lawWith h (Prod.fst <$> p.serve (keeps ν) T) t = lawWith (ext h) p t := by
  induction p generalizing T t with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T t)
  | ask c k ih =>
    rcases c with y | e
    · exact congrArg (h y t).bind (funext fun r => ih r.1 T r.2)
    · exact e.elim
@[simp] theorem lawWith_pure (h : (y : Q') → τ → PMF (R' y × τ)) (a : β) (t : τ) :
    lawWith h (pure a : Prog Q' R' β) t = pure (a, t) := rfl
theorem lawWith_bind (h : (y : Q') → τ → PMF (R' y × τ)) (p : Prog Q' R' α) (f : α → Prog Q' R' β) (t : τ) :
    lawWith h (p >>= f) t = (lawWith h p t).bind fun r => lawWith h (f r.1) r.2 := Common.lawWith_bind p f t
theorem lawWith_sample (h : (y : Q') → τ → PMF (R' y × τ)) (p : PMF β) (t : τ) :
    lawWith h (sample p : Prog Q' R' β) t = p.map (·, t) := PMF.bind_pure_comp (·, t) p
theorem lawWith_call (h : (y : Q') → τ → PMF (R' y × τ)) (y : Q') (t : τ) :
    lawWith (ext h) (call (Sum.inl y) : Prog (Q' ⊕ Empty) (Two R' Nothing) _) t = h y t := PMF.bind_pure _
theorem fixed_pure (g : (z : Z) → V z) (a : α) : fixed g (pure a : Prog Z V α) = pure a := rfl
theorem fixed_bind (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := fixed_bind' g p f
theorem fixed_map (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f :=
  fixed_bind' g p _
theorem fixed_sample (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p

abbrev bare (lf : I' → Prog (Q' ⊕ Empty) (Two R' Nothing) (I × κ))
    (lh : (x : Q) → κ → Prog (Q' ⊕ Empty) (Two R' Nothing) (R x × κ)) : Layer I R α I' R' α :=
  ⟨κ, Empty, Nothing, fun _ => pure (), lf, lh, fun o _ => pure o⟩
def joint (lh : (x : Q) → κ → Prog (Q' ⊕ Empty) (Two R' Nothing) (R x × κ)) (h : (y : Q') → τ → PMF (R' y × τ)) (x : Q)
    (u : κ × τ) : PMF (R x × κ × τ) := (lawWith (ext h) (lh x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
theorem val_bare (lf : I' → Prog (Q' ⊕ Empty) (Two R' Nothing) (I × κ))
    (lh : (x : Q) → κ → Prog (Q' ⊕ Empty) (Two R' Nothing) (R x × κ)) (h : (y : Q') → τ → PMF (R' y × τ))
    (fin : α → τ → ℝ≥0∞) (B : I → Prog Q R α) (i : I') (t : τ) : val h fin ((bare lf lh).run B i) t =
    mean (lawWith (ext h) (lf i) t) fun y => val (joint lh h) (fun a u => fin a u.2) (B y.1.1) (y.1.2, y.2) := by
  refine (congrArg (avg · _) (lawWith_keeps h _ _ _ t)).trans ?_
  rw [lawWith_bind, avg_eq_mean, mean_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [lawWith_bind, lawWith_serve, mean_bind, mean_map]
  exact congrArg _ (funext fun r => mean_pure _ _)

variable {ν : (z : Z) → PMF (V z)} {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
  {f' : Prog Z V (I' × τ)} {h' : (x : Q') → τ → Prog Z V (R' x × τ)} {l' : α → τ → Prog Z V Bool}
  {lf : I' → Prog (Q' ⊕ Empty) (Two R' Nothing) (I × κ)} {lh : (x : Q) → κ → Prog (Q' ⊕ Empty) (Two R' Nothing) (R x × κ)}
theorem through (T : Tools) [∀ z, Countable (V z)] (Rel : σ → κ × τ → Prop) (dead : σ → Prop)
    (lost : ∀ g a s, dead s → fixed g (l a s) true = 0)
    (stays : ∀ g x s, dead s → ∀ r ∈ (fixed g (h x s)).support, dead r.2)
    (last : ∀ g a s t, Rel s t → fixed g (l a s) true ≤ fixed g (l' a t.2) true)
    (step : ∀ g x s t F F', Rel s t → (∀ r s', dead s' → F (r, s') = 0) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      mean (fixed g (h x s)) F ≤ mean (joint lh (fun y u => fixed g (h' y u)) x t) F')
    (first : ∀ g (F : I × σ → ℝ≥0∞) (F' : I × κ × τ → ℝ≥0∞), (∀ i s, dead s → F (i, s) = 0) →
      (∀ i s t, Rel s t → F (i, s) ≤ F' (i, t)) → mean (fixed g f) F ≤ mean (fixed g f') fun y =>
        mean (lawWith (ext fun y u => fixed g (h' y u)) (lf y.1) y.2) fun r => F' (r.1.1, r.1.2, r.2))
    (B : I → Prog Q R α) : (Game.on ν f h l).chance B ≤ (Game.on ν f' h' l').chance ((bare lf lh).run B) := by
  obtain ⟨a, b, c⟩ := T.fixes _ _ _ _ _ _ _ ν f h l B
  obtain ⟨a', b', -⟩ := T.fixes _ _ _ _ _ _ _ ν f' h' l' ((bare lf lh).run B)
  have := c (play f h l B) (play f' h' l' ((bare lf lh).run B)) (pure false) 1 0 ENNReal.one_ne_top ENNReal.zero_ne_top fun g => by
    rw [a, a', one_mul, add_zero]
    refine le_trans ?_ le_self_add
    simp only [val_bare]
    have v := val_le (h := fun x s => fixed g (h x s)) (h' := joint lh fun y u => fixed g (h' y u))
      (fin := fun a s => fixed g (l a s) true) (fin' := fun a u => fixed g (l' a u.2) true) Rel dead (lost g) (stays g)
      (last g) (step g)
    exact first g _ (fun y => val _ _ (B y.1) y.2) (fun i s d => (v (B i)).1 s d) fun i s t e => (v (B i)).2 s t e
  rw [b, b']
  simpa [lazy, show (pure false : Prog Z V Bool) = .ret false from rfl] using this
theorem spends_zero {c : Q → Bool} {p : Prog Q R β} {P : β → ℕ → Prop} (h : Law.Calls c p 0) (l : ∀ a, P a 0) :
    Law.Spends c p 0 P := by
  induction p with
  | ret a => exact l a
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => by simpa using ih r (by simpa using h.2 r)⟩
theorem bounds (T : Tools) (k₀ : κ) (o : Q → Bool) (o' : Q' → Bool) (hp : (bare (α := α) lf lh).Profile o o' id)
    (hf : ∀ i, Law.Calls (onBelow o') (lf i) 0) (hm : ∀ x s, ¬ o x → Law.Calls (onBelow o') (lh x s) 0)
    (B : I → Prog Q R α) (v : Gains) (hv : v.Bounds o B) : v.Bounds o' ((bare lf lh).run B) := by
  have mine (p : Prog Q R α) : ∀ s, (bare lf lh).Mine o (onBelow o') p s 0 := by
    induction p with
    | ret a => exact fun _ => trivial
    | draw p f ih => exact fun s b _ => ih b s
    | ask x f ih =>
      intro s; unfold Layer.Mine; split_ifs with e
      · exact fun r => ih r s
      · exact spends_zero (hm x s e) fun r => ih r.1 r.2
  exact (T.passes _ _ _ _ _ _ _ _ (bare lf lh) o o' id hp).1 ⟨k₀⟩ B v 0 (fun i => spends_zero (hf i) fun y => mine _ _) hv
end Rime.Estimates.Rest.Core.Join
