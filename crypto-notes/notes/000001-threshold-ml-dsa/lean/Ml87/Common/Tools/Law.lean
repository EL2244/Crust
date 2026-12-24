import Ml87.Common.Tools.Mean
import Ml87.Common.Tools.Calls
import Ml87.Common.Hardness
-- A copy of `Common.Tools.Law` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The distribution of a run -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool}

theorem avg_eq_mean (p : PMF α) (g : α → ℝ≥0∞) : avg p g = mean p g := rfl

section Run
variable (h : (x : Q) → σ → PMF (R x × σ))
@[simp] theorem lawWith_pure (a : α) (s : σ) : lawWith h (pure a) s = .pure (a, s) := rfl
theorem lawWith_seq (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    lawWith h (p >>= f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := lawWith_bind p f s
theorem lawWith_sample (p : PMF α) (s : σ) : lawWith h (sample p) s = p.map (·, s) := rfl
theorem lawWith_sample_seq (p : PMF α) (f : α → Prog Q R β) (s : σ) :
    lawWith h (sample p >>= f) s = p.bind fun a => lawWith h (f a) s := rfl
theorem lawWith_call (x : Q) (s : σ) : lawWith h (call x) s = h x s := PMF.bind_pure _
theorem lawWith_call_seq (x : Q) (f : R x → Prog Q R β) (s : σ) :
    lawWith h (call x >>= f) s = (h x s).bind fun r => lawWith h (f r.1) r.2 := rfl
/-! ## Means over a run -/
variable (φ : β × σ → ℝ≥0∞)
theorem mean_lawWith_seq (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    mean (lawWith h (p >>= f) s) φ = mean (lawWith h p s) fun r => mean (lawWith h (f r.1) r.2) φ := by
  rw [lawWith_seq, mean_bind]
theorem mean_lawWith_map (f : α → β) (p : Prog Q R α) (s : σ) :
    mean (lawWith h (f <$> p) s) φ = mean (lawWith h p s) fun r => φ (f r.1, r.2) := by rw [lawWith_map, mean_map]
theorem mean_lawWith_sample_seq (p : PMF α) (f : α → Prog Q R β) (s : σ) :
    mean (lawWith h (sample p >>= f) s) φ = mean p fun a => mean (lawWith h (f a) s) φ := mean_bind _ _ _
theorem mean_lawWith_call_seq (x : Q) (f : R x → Prog Q R β) (s : σ) :
    mean (lawWith h (call x >>= f) s) φ = mean (h x s) fun r => mean (lawWith h (f r.1) r.2) φ := mean_bind _ _ _
/-- The host that a program `k` makes when it runs under the host `g`. -/
def under (g : (y : Q') → τ → PMF (R' y × τ)) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (u : σ × τ) :
    PMF (R x × σ × τ) := (lawWith g (k x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
theorem mean_lawWith_serve (g : (y : Q') → τ → PMF (R' y × τ)) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α)
    (s : σ) (t : τ) (ψ : (α × σ) × τ → ℝ≥0∞) :
    mean (lawWith g (p.serve k s) t) ψ = mean (lawWith (under g k) p (s, t)) fun r => ψ ((r.1, r.2.1), r.2.2) := by
  rw [lawWith_serve, mean_map]; rfl

/-! ## Supports and invariants -/
variable {h}
theorem mem_lawWith_pure {a : α} {s : σ} {r : α × σ} : r ∈ (lawWith h (pure a) s).support ↔ r = (a, s) := by simp
theorem mem_lawWith_seq {p : Prog Q R α} {f : α → Prog Q R β} {s : σ} {r : β × σ} :
    r ∈ (lawWith h (p >>= f) s).support ↔ ∃ x ∈ (lawWith h p s).support, r ∈ (lawWith h (f x.1) x.2).support := by
  rw [lawWith_seq, PMF.mem_support_bind_iff]
theorem mem_lawWith_map {p : Prog Q R α} {f : α → β} {s : σ} {r : β × σ} :
    r ∈ (lawWith h (f <$> p) s).support ↔ ∃ x ∈ (lawWith h p s).support, (f x.1, x.2) = r := by
  rw [lawWith_map, PMF.mem_support_map_iff]
/-- A property of states that each answer keeps holds at the end of each run. -/
theorem lawWith_inv {Inv : σ → Prop} (hh : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α) {s : σ}
    (hs : Inv s) : ∀ r ∈ (lawWith h p s).support, Inv r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b hs r hb
  | ask x k ih => intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (hh x s hs y hy) r hb
theorem lawWith_leaves {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (s : σ) : ∀ r ∈ (lawWith h p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) s r hb
  | ask x k ih => intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (hp _) _ r hb
/-- Two hosts that agree on the states of an invariant give one run. -/
theorem lawWith_congr {h' : (x : Q) → σ → PMF (R x × σ)} {Inv : σ → Prop} (e : ∀ x s, Inv s → h x s = h' x s)
    (hh : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    lawWith h p s = lawWith h' p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b hs)
  | ask x k ih =>
    show (h x s).bind _ = (h' x s).bind _
    rw [← e x s hs]; exact bind_congr_support _ fun r hr => ih r.1 (hh x s hs r hr)
/-- A host may be read through a map of states that commutes with its answers. -/
theorem lawWith_abs (abs : σ → τ) {h' : (x : Q) → τ → PMF (R x × τ)}
    (e : ∀ x s, (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (p : Prog Q R α) (s : σ) :
    (lawWith h p s).map (fun r => (r.1, abs r.2)) = lawWith h' p (abs s) := by
  induction p generalizing s with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask x k ih => simp only [lawWith, PMF.map_bind, ih, ← e, PMF.bind_map]; rfl
/-- A potential that rises by at most `δ` in the mean at a marked call, on states of an invariant with a budget. With
`Ψ = ind ∘ Bad` it bounds the probability of a bad event by `m δ`. -/
theorem mean_lawWith_le_calls {Ψ : σ → ℝ≥0∞} {δ : ℝ≥0∞} {Inv : ℕ → σ → Prop} {c : Q → Bool}
    (hi : ∀ x s n, (c x).toNat ≤ n → Inv n s → ∀ r ∈ (h x s).support, Inv (n - (c x).toNat) r.2)
    (hh : ∀ x s n, (c x).toNat ≤ n → Inv n s → mean (h x s) (fun r => Ψ r.2) ≤ Ψ s + (o x).toNat * δ)
    {p : Prog Q R α} {m n : ℕ} (hp : Law.Calls o p m) (hc : Law.Calls c p n) {s : σ} (hs : Inv n s) :
    mean (lawWith h p s) (fun r => Ψ r.2) ≤ Ψ s + m * δ := by
  induction p generalizing s m n with
  | ret a => exact (mean_pure _ _).le.trans le_self_add
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hp b hb) (hc b hb) hs)
  | ask x k ih =>
    calc _ = mean (h x s) fun r => mean (lawWith h (k r.1) r.2) fun r => Ψ r.2 := mean_bind _ _ _
      _ ≤ mean (h x s) fun r => Ψ r.2 + (m - (o x).toNat : ℕ) * δ :=
        mean_mono _ fun r hr => ih r.1 (hp.2 _) (hc.2 _) (hi x s n hc.1 hs r hr)
      _ ≤ Ψ s + (o x).toNat * δ + (m - (o x).toNat : ℕ) * δ := by
        rw [mean_add_const]; gcongr; exact hh x s n hc.1 hs
      _ = Ψ s + m * δ := by rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hp.1]
end Run

/-! ## Environments -/
namespace Env
variable (E : Env Q R)
theorem mean_law (p : Prog Q R α) (φ : α → ℝ≥0∞) :
    mean (E.law p) φ = mean E.start fun s => mean (lawWith E.answer p s) fun r => φ r.1 := by
  simp only [law, mean_bind, mean_map]
theorem law_map (f : α → β) (p : Prog Q R α) : E.law (f <$> p) = (E.law p).map f :=
  ext_mean fun φ => by simp only [mean_law, mean_map, mean_lawWith_map]
end Env

/-! ## The laws on random and on fixed oracles -/
section
variable {Z : Type} {V : Z → Type}
theorem lazy_eq_lawWith (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) :
    lazy ν p T = (lawWith (Env.random ν).answer p T).map Prod.fst := by
  induction p generalizing T with
  | ret a => simp [lawWith, lazy, PMF.pure_map]
  | draw p k ih => simp only [lawWith, lazy, PMF.map_bind, ih]
  | ask x k ih =>
    show _ = PMF.map _ (PMF.bind (match T x with | some v => .pure (v, T) | none => (ν x).map fun v => (v, update T x (some v)))
      fun r => lawWith (Env.random ν).answer (k r.1) r.2)
    rw [lazy, PMF.map_bind]; simp only [ih]
    cases T x <;> simp [PMF.bind_map, Function.comp_def]
theorem Env.law_random (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) : (Env.random ν).law p = lazy ν p fun _ => none := by
  rw [lazy_eq_lawWith]; exact PMF.pure_bind _ _
theorem fixed_eq_lawWith (g : (z : Z) → V z) (p : Prog Z V α) :
    fixed g p = (lawWith (Env.fixed g).answer p ()).map Prod.fst := by
  induction p with
  | ret a => simp [lawWith, fixed, PMF.pure_map]
  | draw p k ih => simp only [lawWith, fixed, PMF.map_bind, ih]
  | ask x k ih => simp only [lawWith, fixed, Env.fixed, PMF.pure_bind] at *; exact ih _
theorem law_eq_lazy (p : P α) (T) : law p T = lazy (fun _ => unif Out) p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw p k ih => simp only [law, lazy, ih]
  | ask x k ih => rw [law, lazy]; cases T x <;> simp only [ih]; congr!
end
end Common
