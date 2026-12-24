import Ml87.Glaze.Common.Tools.Coupled
import Ml87.Glaze.Common.Threshold.Proof.AverageFrom
import Ml87.Glaze.Common.KeyOnly.Proof.Fixed
import Ml87.Glaze.Common.Hops.Proof.Eval
-- A copy of `Glaze.Game.Proof.Argument.Argues.Tools` at the constants of ML-DSA-87.
/-! # Rules for paths of programs, and oracles fixed inside their supports -/
noncomputable section
namespace Glaze.Game.Argument.Host
open Common Classical Function Common.Hop
open scoped ENNReal

/-! ## Fixed oracles -/
section Support
variable {Z α β : Type} {V : Z → Type}
/-- A distribution on its own support. -/
def onSupport (p : PMF β) : PMF p.support := p.bindOnSupport fun a h => PMF.pure ⟨a, h⟩
theorem onSupport_bind (p : PMF β) (f : β → PMF α) : (onSupport p).bind (fun b => f b.1) = p.bind f := by
  rw [onSupport, ← PMF.bindOnSupport_eq_bind, PMF.bindOnSupport_bindOnSupport]
  simp only [PMF.bindOnSupport_eq_bind, PMF.pure_bind]
theorem lazy_onSupport (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : (z : Z) → Option (ν z).support) :
    lazy ν p (fun z => (T z).map (·.1)) =
      lazy (V := fun z => (ν z).support) (fun z => onSupport (ν z)) (p.via fun z => (·.1) <$> call z) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw l k ih => simp only [lazy, Prog.via, ih]
  | ask z k ih =>
    show _ = lazy _ (Prog.ask z fun v : (ν z).support => (k v.1).via _) T
    rw [lazy, lazy]
    cases e : T z with
    | some v => simp only [Option.map_some, ih]
    | none =>
      simp only [Option.map_none, ← ih]
      rw [← onSupport_bind]
      congr 1; funext v; congr 1; funext y
      by_cases h : y = z
      · subst h; simp
      · simp [update_of_ne h]
theorem fixed_onSupport (ν : (z : Z) → PMF (V z)) (g : (z : Z) → (ν z).support) (p : Prog Z V α) :
    fixed (V := fun z => (ν z).support) g (p.via fun z => (·.1) <$> call z) = fixed (fun z => (g z).1) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => simp only [fixed, Prog.via, ih]
  | ask z k ih => exact ih _
/-- A bound between two games at each function with values in the supports holds under random oracles. -/
theorem random_le (ν : (z : Z) → PMF (V z)) (p q : Prog Z V Prop) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ g, (∀ z, g z ∈ (ν z).support) → (fixed g p True).toReal ≤ (fixed g q True).toReal + c) :
    (Env.random ν).Pr p ≤ (Env.random ν).Pr q + c := by
  have (z : Z) : Countable (ν z).support := (ν z).support_countable.to_subtype
  simp only [Env.Pr, Env.law_random]
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) hc ?_
  have e (p : Prog Z V Prop) := lazy_onSupport ν p fun _ => none
  simp only [Option.map_none] at e
  rw [e, e]
  simpa using Threshold.Witness.lazy_le_sum (fun z => onSupport (ν z)) ({()} : Finset Unit) _ (fun _ => _) (.ofReal c) (fun _ => none)
    fun g => by
      rw [Finset.sum_singleton, fixed_onSupport, fixed_onSupport, ← ENNReal.ofReal_toReal (PMF.apply_ne_top (fixed _ p) True),
        ← ENNReal.ofReal_toReal (PMF.apply_ne_top (fixed _ q) True), ← ENNReal.ofReal_add ENNReal.toReal_nonneg hc]
      exact ENNReal.ofReal_le_ofReal (h _ fun z => (g z).2)
theorem fixed_serve {Q σ : Type} {R : Q → Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih => rw [Prog.serve, ← bind_eq, KeyOnly.fixed_bind, lawWith]; simp only [ih]
end Support

variable {Q Q' α β γ δ σ τ : Type} {R : Q → Type} {R' : Q' → Type}
/-! ## Couplings with no loss -/
/-- A coupling with no factor and no error. -/
abbrev Tied (Rel : α → β → Prop) (p : PMF α) (q : PMF β) : Prop := Coupled Rel 1 0 p q
namespace Tied
variable {Rel Rel' : α → β → Prop} {p : PMF α} {q : PMF β}
theorem imp (c : Tied Rel p q) (h : ∀ a b, Rel a b → Rel' a b) : Tied Rel' p q := c.mono h le_rfl le_rfl
theorem left (c : Tied Rel p q) : Tied (fun a b => Rel a b ∧ a ∈ p.support) p q := fun F F' h1 h =>
  (mean_congr p (g' := fun a => if a ∈ p.support then F a else 0) fun a ha => (if_pos ha).symm).le.trans
    (c _ F' (fun a => by split; exacts [h1 a, zero_le_one]) fun a b r => by split; exacts [h a b ⟨r, ‹_›⟩, zero_le])
theorem seq {Rel₂ : γ → δ → Prop} {f : α → PMF γ} {f' : β → PMF δ} (c : Tied Rel p q) (c₂ : ∀ a b, Rel a b → Tied Rel₂ (f a) (f' b)) :
    Tied Rel₂ (p.bind f) (q.bind f') := by simpa using c.bind c₂
/-- One draw on both sides. -/
theorem both {Rel₂ : γ → δ → Prop} (p : PMF α) {f : α → PMF γ} {f' : α → PMF δ} (c : ∀ a ∈ p.support, Tied Rel₂ (f a) (f' a)) :
    Tied Rel₂ (p.bind f) (p.bind f') := seq (left (Coupled.refl p)) fun a _ e => e.1 ▸ c a e.2
theorem maps {Rel₂ : γ → δ → Prop} (p : PMF α) {f : α → γ} {f' : α → δ} (c : ∀ a ∈ p.support, Rel₂ (f a) (f' a)) :
    Tied Rel₂ (p.map f) (p.map f') := both p fun a ha => Coupled.pure (c a ha)
theorem comp {Rel₂ : β → γ → Prop} {r : PMF γ} (c : Tied Rel p q) (c₂ : Tied Rel₂ q r) : Tied (fun a z => ∃ b, Rel a b ∧ Rel₂ b z) p r := by
  simpa using c.trans c₂
/-- One program under two hosts. -/
theorem run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop}
    (step : ∀ x s t, Inv s t → Tied (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (h x s) (h' x t)) (p : Prog Q R α) {s : σ} {t : τ}
    (hs : Inv s t) : Tied (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hs⟩
  | draw l k ih => exact both l fun b _ => ih b hs
  | ask x k ih => exact seq (step x s t hs) fun r r' e => by rw [← e.1]; exact ih r.1 e.2
theorem le {p q : PMF Prop} (c : Tied (· → ·) p q) : (p True).toReal ≤ (q True).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simpa [mean_ind_true] using c ind ind ind_le_one fun _ _ => ind_mono
end Tied

/-! ## Programs with no call -/
/-- The program makes no call, and each result meets `P`. -/
def Quiet (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw l k => ∀ b ∈ l.support, Quiet P (k b)
  | .ask .. => False
namespace Quiet
variable {P P' : α → Prop} {E : β → Prop} {p : Prog Q R α}
theorem bind {f : α → Prog Q R β} (h : Quiet P p) (hf : ∀ a, P a → Quiet E (f a)) : Quiet E (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact h
theorem map {f : α → β} (h : Quiet P p) (hf : ∀ a, P a → E (f a)) : Quiet E (f <$> p) := h.bind hf
theorem mono (h : Quiet P p) (i : ∀ a, P a → P' a) : Quiet P' p := by simpa using h.map (f := id) i
theorem pure {a : α} (h : P a) : Quiet P (pure a : Prog Q R α) := h
theorem draw {l : PMF α} {f : α → Prog Q R β} (h : ∀ a ∈ l.support, Quiet E (f a)) : Quiet E (sample l >>= f) := h
theorem serve_each {Q₀ : Type} {R₀ : Q₀ → Type} {h : (x : Q₀) → σ → Prog Q R (R₀ x × σ)} {n : ℕ} {f : Fin n → Prog Q₀ R₀ α}
    {A : Fin n → α → Prop} {I : σ → Prop} (hf : ∀ i s, I s → Quiet (fun r => A i r.1 ∧ I r.2) ((f i).serve h s)) {s : σ} (hs : I s) :
    Quiet (fun r => (∀ i, A i (r.1 i)) ∧ I r.2) ((each n f).serve h s) := by
  induction n generalizing s with
  | zero => exact ⟨fun i => i.elim0, hs⟩
  | succ n ih =>
    simp only [each_succ, serve_seq, serve_pure]
    exact (hf 0 s hs).bind fun r hr => (ih (fun i => hf i.succ) hr.2).bind fun v hv => ⟨Fin.cases hr.1 hv.1, hv.2⟩
theorem law (h : Quiet P p) : ∃ μ : PMF α, (∀ a ∈ μ.support, P a) ∧
    ∀ (σ : Type) (H : (x : Q) → σ → PMF (R x × σ)) (s : σ), lawWith H p s = μ.map (·, s) := by
  induction p with
  | ret a => exact ⟨.pure a, fun b hb => by rwa [(PMF.mem_support_pure_iff ..).1 hb], fun _ _ s => (PMF.pure_map (·, s) a).symm⟩
  | draw l k ih =>
    choose μ hμ e using fun b hb => ih b (h b hb)
    refine ⟨l.bindOnSupport μ, fun a ha => ?_, fun σ H s => ?_⟩
    · obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bindOnSupport_iff ..).1 ha; exact hμ b hb a ha
    · rw [lawWith, PMF.map, ← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind, PMF.bindOnSupport_bindOnSupport]
      congr 1; funext b hb; rw [e b hb, PMF.bindOnSupport_eq_bind]; rfl
  | ask x k ih => exact h.elim
end Quiet

/-! ## Programs with no draw and calls of one kind -/
/-- The program draws nothing, and each call meets `A`. -/
def Only (A : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask x k => A x ∧ ∀ r, Only A (k r)
namespace Only
variable {A : Q → Prop} {B : Q' → Prop} {p : Prog Q R α}
theorem bind {f : α → Prog Q R β} (h : Only A p) (hf : ∀ a, Only A (f a)) : Only A (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact h
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map {f : α → β} (h : Only A p) : Only A (f <$> p) := h.bind fun _ => trivial
theorem call {x : Q} (h : A x) : Only A (call x : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only A (f i)) : Only A (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem via {e : (x : Q) → Prog Q' R' (R x)} (h : Only A p) (he : ∀ x, A x → Only B (e x)) : Only B (p.via e) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact h
  | ask x k ih => exact (he x h.1).bind fun r => ih r (h.2 r)
theorem serve {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {e : (x : Q) → R x} {s : σ} (h : Only A p)
    (he : ∀ x, A x → H x s = pure (e x, s)) : p.serve H s = pure (eval e p, s) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact h.elim
  | ask x k ih => rw [Prog.serve, he x h.1]; exact ih _ (h.2 _)
theorem law {H : (x : Q) → σ → PMF (R x × σ)} {e : (x : Q) → R x} {s : σ} (h : Only A p)
    (he : ∀ x, A x → H x s = .pure (e x, s)) : lawWith H p s = .pure (eval e p, s) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact h.elim
  | ask x k ih => rw [lawWith, he x h.1, PMF.pure_bind]; exact ih _ (h.2 _)
theorem congr {e e' : (x : Q) → R x} (h : Only A p) (he : ∀ x, A x → e x = e' x) : eval e p = eval e' p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact h.elim
  | ask x k ih => rw [eval_ask, eval_ask, ← he x h.1]; exact ih _ (h.2 _)
end Only

/-! ## Paths beside a ghost -/
/-- On each path from the ghost `G`, where calls move the ghost by `Goes`, each call is ready and the end meets the claim. -/
def Wp (Ready : Q → γ → Prop) (Goes : (x : Q) → γ → R x → γ → Prop) : Prog Q R α → γ → (α → γ → Prop) → Prop
  | .ret a, G, P => P a G
  | .draw l k, G, P => ∀ b ∈ l.support, Wp Ready Goes (k b) G P
  | .ask x k, G, P => Ready x G ∧ ∀ r G', Goes x G r G' → Wp Ready Goes (k r) G' P
namespace Wp
variable {Ready : Q → γ → Prop} {Goes : (x : Q) → γ → R x → γ → Prop} {p : Prog Q R α} {G : γ} {P P' : α → γ → Prop} {E : β → γ → Prop}
theorem bind {f : α → Prog Q R β} (h : Wp Ready Goes p G P) (hf : ∀ a G', P a G' → Wp Ready Goes (f a) G' E) :
    Wp Ready Goes (p >>= f) G E := by
  induction p generalizing G with
  | ret a => exact hf a G h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r G' m => ih r (h.2 r G' m)⟩
theorem mono (h : Wp Ready Goes p G P) (i : ∀ a G', P a G' → P' a G') : Wp Ready Goes p G P' := by
  simpa using h.bind (f := pure) (E := P') i
theorem quiet {A : α → Prop} (h : Quiet A p) (i : ∀ a, A a → P a G) : Wp Ready Goes p G P := by
  induction p with
  | ret a => exact i a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact h.elim
theorem each {n : ℕ} {f : Fin n → Prog Q R α} {I : ℕ → γ → Prop} (hf : ∀ (i : Fin n) G, I i G → Wp Ready Goes (f i) G fun _ G' => I (i + 1) G')
    (h : I 0 G) : Wp Ready Goes (each n f) G fun _ G' => I n G' := by
  induction n generalizing G I with
  | zero => exact h
  | succ n ih =>
    exact (hf 0 G h).bind fun a G' m => (ih (I := fun j => I (j + 1)) (fun i => hf i.succ) m).bind fun _ _ m => m
theorem tied {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : γ → σ → τ → Prop}
    (step : ∀ x G s t, Ready x G → Rel G s t → Tied (fun r r' => r.1 = r'.1 ∧ ∃ G', Goes x G r.1 G' ∧ Rel G' r.2 r'.2) (h x s) (h' x t))
    (hp : Wp Ready Goes p G P) {s : σ} {t : τ} (hs : Rel G s t) :
    Tied (fun r r' => r.1 = r'.1 ∧ ∃ G', P r.1 G' ∧ Rel G' r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing G s t with
  | ret a => exact Coupled.pure ⟨rfl, G, hp, hs⟩
  | draw l k ih => exact Tied.both l fun b hb => ih b (hp b hb) hs
  | ask x k ih =>
    exact Tied.seq (step x G s t hp.1 hs) fun r r' ⟨e, G', m, rel⟩ => by rw [← e]; exact ih r.1 (hp.2 _ _ m) rel
end Wp

end Glaze.Game.Argument.Host
