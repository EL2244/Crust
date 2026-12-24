import Pingo.Game.Engine.Defs
import Common.Tools.Same
import Common.Tools.Calls
/-! Couplings along runs, and the closure of `Within`. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem lawWith_serve (g : (y : Q') → τ → PMF (R' y × τ)) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (t : τ) :
    lawWith g (p.serve k s) t = (lawWith (under g k) p (s, t)).map fun r => ((r.1, r.2.1), r.2.2) :=
  ext_mean fun ψ => by rw [mean_lawWith_serve, mean_map]
theorem under_watch {G : Setting} (h : (c : G.Call) → σ → PMF (Call.Ans G c × σ)) : under h watch = watched h := by
  funext c u
  refine ext_mean fun ψ => ?_
  simp only [under, watch, watched, mean_map, mean_lawWith_map, lawWith_call]

section Exact
variable {γ δ : Type} {Rel : α → β → Prop} {Rel₂ : γ → δ → Prop} {p : PMF α} {p' : PMF β}
theorem cbind {f : α → PMF γ} {f' : β → PMF δ} (c : Coupled Rel 1 0 p p') (c₂ : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (f a) (f' b)) :
    Coupled Rel₂ 1 0 (p.bind f) (p'.bind f') := by simpa using c.bind c₂
/-- One draw on both sides. -/
theorem cbind_same (p : PMF α) {f : α → PMF γ} {f' : α → PMF δ} (c : ∀ a ∈ p.support, Coupled Rel₂ 1 0 (f a) (f' a)) :
    Coupled Rel₂ 1 0 (p.bind f) (p.bind f') := fun F F' h1 hF => by
  rw [one_mul, add_zero, mean_bind, mean_bind]
  exact mean_mono _ fun a ha => by simpa using c a ha F F' h1 hF
theorem cmap_same (p : PMF α) {f : α → γ} {f' : α → δ} (c : ∀ a ∈ p.support, Rel₂ (f a) (f' a)) :
    Coupled Rel₂ 1 0 (p.map f) (p.map f') := cbind_same p fun a ha => .pure (c a ha)
theorem cmap {f : α → γ} {f' : β → δ} (c : Coupled Rel 1 0 p p') (k : ∀ a b, Rel a b → Rel₂ (f a) (f' b)) :
    Coupled Rel₂ 1 0 (p.map f) (p'.map f') := cbind c fun a b r => .pure (k a b r)
theorem cmono {Rel' : α → β → Prop} (c : Coupled Rel 1 0 p p') (k : ∀ a b, Rel a b → Rel' a b) : Coupled Rel' 1 0 p p' :=
  c.mono k le_rfl le_rfl
theorem cmean (c : Coupled Rel 1 0 p p') {F : α → ℝ≥0∞} {F' : β → ℝ≥0∞} (h1 : ∀ a, F a ≤ 1) (h : ∀ a b, Rel a b → F a ≤ F' b) :
    mean p F ≤ mean p' F' := by simpa using c F F' h1 h
/-- Two tables of random oracles that agree at the point of a call. -/
theorem ro_coupled {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
    {z : Z} {z' : Z'} (e : V z ≃ V' z') (he : (ν z).map e = ν' z') {T : Tab V} {T' : Tab V'}
    (hT : (T z).map e = T' z') : Coupled (fun r r' => e r.1 = r'.1 ∧ r.2 = update T z (some r.1) ∧ r'.2 = update T' z' (some r'.1))
      1 0 (ro ν z T) (ro ν' z' T') := by
  cases h : T z with
  | some v =>
    rw [h] at hT
    rw [ro_some ν h, ro_some ν' hT.symm]
    exact .pure ⟨rfl, by rw [← h, update_eq_self], by rw [show some (e v) = T' z' from hT, update_eq_self]⟩
  | none =>
    rw [h] at hT
    rw [ro_none ν h, ro_none ν' hT.symm, ← he, PMF.map_comp]
    exact cmap_same _ fun a _ => ⟨rfl, rfl, rfl⟩
theorem ro_points {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
    (z : Z) (z' : Z') (e : V z ≃ V' z') (he : (ν z).map e = ν' z') {T : Tab V} {T' : Tab V'} (hT : (T z).map e = T' z') :
    Coupled (fun r r' => e r.1 = r'.1 ∧ (r.2 z).map e = r'.2 z' ∧ (∀ y, y ≠ z → r.2 y = T y) ∧ ∀ y, y ≠ z' → r'.2 y = T' y)
      1 0 (ro ν z T) (ro ν' z' T') :=
  cmono (ro_coupled e he hT) fun r r' ⟨a, b, c⟩ => ⟨a, by rw [b, c, update_self, update_self, ← a]; rfl,
    fun y h => by rw [b, update_of_ne h], fun y h => by rw [c, update_of_ne h]⟩
end Exact

section Within
variable {P P' : Q → Prop} {Z Z' : α → Prop} {p : Prog Q R α}
theorem Within.mono (h : Within P Z p) (hP : ∀ x, P x → P' x) (hZ : ∀ a, Z a → Z' a) : Within P' Z' p := by
  induction p with
  | ret a => exact hZ a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨hP x h.1, fun r => ih r (h.2 r)⟩
theorem Within.bind {Y : β → Prop} {f : α → Prog Q R β} (h : Within P Z p) (hf : ∀ a, Z a → Within P Y (f a)) :
    Within P Y (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Within.map {Y : β → Prop} {f : α → β} (h : Within P Z p) (hf : ∀ a, Z a → Y (f a)) : Within P Y (f <$> p) := h.bind hf
theorem Within.pure {a : α} (h : Z a) : Within P Z (pure a : Prog Q R α) := h
theorem Within.call {x : Q} (h : P x) : Within P (fun _ => True) (call x : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem Within.sample (p : PMF α) : Within P (fun _ => True) (sample p : Prog Q R _) := fun _ => trivial
theorem Within.via {P' : Q' → Prop} {k : (x : Q) → Prog Q' R' (R x)} (h : Within P Z p)
    (hk : ∀ x, P x → Within P' (fun _ => True) (k x)) : Within P' Z (p.via k) := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x f ih => exact (hk x h.1).bind fun r _ => ih r (h.2 r)
theorem Within.serve {P' : Q' → Prop} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Within P Z p)
    (hk : ∀ x s, P x → Within P' (fun _ => True) (k x s)) (s : σ) : Within P' (fun r => Z r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b) s
  | ask x f ih => exact (hk x s h.1).bind fun r _ => ih r.1 (h.2 r.1) r.2
theorem Within.any (p : Prog Q R α) : Within (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem Within.each {n : ℕ} {f : Fin n → Prog Q R α} {Y : Fin n → α → Prop} (h : ∀ i, Within P (Y i) (f i)) :
    Within P (fun v => ∀ i, Y i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact (h 0).bind fun a ha => (ih fun i => h i.succ).bind fun v hv => Fin.cases ha hv
theorem Within.every {ι : Type} [Fintype ι] {f : ι → Prog Q R α} {Y : ι → α → Prop} (h : ∀ i, Within P (Y i) (f i)) :
    Within P (fun v => ∀ i, Y i (v i)) (every f) :=
  (Within.each (Y := fun n => Y ((Fintype.equivFin ι).symm n)) fun _ => h _).map fun v hv i => by simpa using hv (Fintype.equivFin ι i)
theorem Within.below {n : Serial} {z : α} {f : Serial → Prog Q R α} (h : ∀ k, Within P Z (f k)) (hz : Z z) :
    Within P (fun v => ∀ k, Z (v k)) (below n z f) :=
  (Within.each (Y := fun _ => Z) fun _ => h _).map fun v hv k => by split_ifs; exacts [hv _, hz]
end Within

section Runs
variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop}
/-- Two hosts that are coupled on the calls that a program makes. -/
theorem run_within {P : Q → Prop} {Z : α → Prop} {p : Prog Q R α} (hp : Within P Z p)
    (hh : ∀ x, P x → ∀ s t, Inv s t → Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t)) {s : σ} {t : τ}
    (hs : Inv s t) : Coupled (fun r r' => r.1 = r'.1 ∧ Z r.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure ⟨rfl, hp, hs⟩
  | draw p k ih => exact cbind (Coupled.refl p) fun a b e => e ▸ ih a (hp a) hs
  | ask x k ih =>
    exact cbind (hh x hp.1 s t hs) fun a b e => e.1 ▸ ih a.1 (hp.2 a.1) e.2
/-- Two hosts that are coupled until the second reaches a bad state. -/
theorem run_right {Bad : τ → Prop} (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (hh : ∀ x s t, Inv s t → Coupled (fun r r' => (r.1 = r'.1 ∧ Inv r.2 r'.2) ∨ Bad r'.2) 1 0 (h x s) (h' x t))
    (p : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Inv r.2 r'.2) ∨ Bad r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure (.inl ⟨rfl, hs⟩)
  | draw p k ih => exact cbind (Coupled.refl p) fun a b e => e ▸ ih a hs
  | ask x k ih =>
    exact cbind (hh x s t hs) fun a b e => e.elim (fun e => e.1 ▸ ih a.1 e.2) fun e =>
      Coupled.of_forall _ fun r hr _ => .inr (lawWith_inv stays _ e r hr)
/-- A distribution whose values are related to every value. -/
theorem coupled_left {Rel : α → β → Prop} {p : PMF α} (p' : PMF β) (h : ∀ a ∈ p.support, ∀ b, Rel a b) : Coupled Rel 1 0 p p' :=
  fun F F' _ hF => by
    rw [one_mul, add_zero]
    refine mean_le _ fun a ha => ?_
    rw [← mean_const p' (F a)]
    exact mean_mono _ fun b _ => hF a b (h a ha b)
/-- Two hosts that are coupled until the first reaches a bad state. -/
theorem run_left {Bad : σ → Prop} (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (hh : ∀ x s t, Inv s t → Coupled (fun r r' => (r.1 = r'.1 ∧ Inv r.2 r'.2) ∨ Bad r.2) 1 0 (h x s) (h' x t))
    (p : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Inv r.2 r'.2) ∨ Bad r.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure (.inl ⟨rfl, hs⟩)
  | draw p k ih => exact cbind (Coupled.refl p) fun a b e => e ▸ ih a hs
  | ask x k ih =>
    exact cbind (hh x s t hs) fun a b e => e.elim (fun e => e.1 ▸ ih a.1 e.2) fun e =>
      coupled_left _ fun r hr _ => .inr (lawWith_inv stays _ e r hr)
end Runs

/-- The program with each draw outside its support sent to a value inside. -/
def prune : Prog Q R α → Prog Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => if b ∈ p.support then prune (k b) else prune (k p.support_nonempty.some)
  | .ask x k => .ask x fun r => prune (k r)
theorem prune_calls {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) : (prune p).Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => intro b; dsimp only; split_ifs with e; exacts [ih b (h b e), ih _ (h _ p.support_nonempty.some_mem)]
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem prune_lawWith (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) : lawWith h (prune p) s = lawWith h p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact bind_congr_support _ fun b hb => by simp only [if_pos hb, ih]
  | ask x k ih => simp only [prune, lawWith, ih]
theorem prune_law (E : Env Q R) (p : Prog Q R α) : E.law (prune p) = E.law p := by simp only [Env.law, prune_lawWith]
end Pingo.Game.Engine
