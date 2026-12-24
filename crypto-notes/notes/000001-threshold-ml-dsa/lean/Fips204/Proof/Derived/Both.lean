import Common.Tools.Coupled
import Common.Tools.Calls
/-! # Couplings that hold both ways -/
noncomputable section
namespace Fips204.Derived
open Common Function Classical
open scoped ENNReal
variable {α β α' β' Q σ τ : Type} {A : Q → Type}

/-- Each distribution is below the other along Rel, up to ε. -/
def Both (Rel : α → β → Prop) (ε : ℝ≥0∞) (p : PMF α) (p' : PMF β) : Prop :=
  Coupled Rel 1 ε p p' ∧ Coupled (fun b a => Rel a b) 1 ε p' p

theorem coupled_supp {Rel : α → β → Prop} {ε : ℝ≥0∞} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 ε p p') :
    Coupled (fun a b => Rel a b ∧ a ∈ p.support ∧ b ∈ p'.support) 1 ε p p' := fun F F' h1 h => by
  have := c (fun a => if a ∈ p.support then F a else 0) (fun b => if b ∈ p'.support then F' b else 1)
    (fun a => by split_ifs; exacts [h1 a, zero_le_one]) fun a b r => by
      split_ifs with x y
      exacts [h a b ⟨r, x, y⟩, h1 a, zero_le, zero_le]
  rwa [mean_congr p fun a ha => if_pos ha, mean_congr p' fun a ha => if_pos ha] at this

namespace Both
variable {Rel Rel' : α → β → Prop} {ε ε' : ℝ≥0∞} {p : PMF α} {p' : PMF β}
theorem mono (c : Both Rel ε p p') (hR : ∀ a b, Rel a b → Rel' a b) (he : ε ≤ ε') : Both Rel' ε' p p' :=
  ⟨c.1.mono hR le_rfl he, c.2.mono (fun b a => hR a b) le_rfl he⟩
theorem pure {a : α} {b : β} (r : Rel a b) : Both Rel 0 (PMF.pure a) (PMF.pure b) := ⟨.pure r, .pure r⟩
theorem refl (p : PMF α) : Both Eq 0 p p := ⟨.refl p, (Coupled.refl p).mono (fun _ _ e => e.symm) le_rfl le_rfl⟩
theorem supp (c : Both Rel ε p p') : Both (fun a b => Rel a b ∧ a ∈ p.support ∧ b ∈ p'.support) ε p p' :=
  ⟨coupled_supp c.1, (coupled_supp c.2).mono (fun _ _ r => ⟨r.1, r.2.2, r.2.1⟩) le_rfl le_rfl⟩
theorem bind {f : α → PMF α'} {f' : β → PMF β'} {Rel₂ : α' → β' → Prop} {ε₂ : ℝ≥0∞} (c : Both Rel ε p p')
    (c₂ : ∀ a b, Rel a b → Both Rel₂ ε₂ (f a) (f' b)) : Both Rel₂ (ε + ε₂) (p.bind f) (p'.bind f') :=
  ⟨by simpa using c.1.bind fun a b r => (c₂ a b r).1, by simpa using c.2.bind fun b a r => (c₂ a b r).2⟩
theorem map {f : α → α'} {g : β → β'} {Rel : α' → β' → Prop} (c : Both (fun a b => Rel (f a) (g b)) ε p p') :
    Both Rel ε (p.map f) (p'.map g) := ⟨c.1.map, c.2.map⟩
theorem trans {γ : Type} {q : PMF γ} {Rel₂ : β → γ → Prop} {ε₂ : ℝ≥0∞} (c : Both Rel ε p p') (c₂ : Both Rel₂ ε₂ p' q) :
    Both (fun a z => ∃ b, Rel a b ∧ Rel₂ b z) (ε + ε₂) p q :=
  ⟨by simpa using c.1.trans c₂.1, by
    simpa [add_comm] using (c₂.2.trans c.2).mono (fun _ _ ⟨b, x, y⟩ => (⟨b, y, x⟩ : ∃ b, Rel _ b ∧ Rel₂ b _)) le_rfl le_rfl⟩
/-- One distribution on both sides, off an event of probability at most ε. -/
theorem off (p : PMF α) {Bad : α → Prop} (h : mean p (fun a => ind (Bad a)) ≤ ε) :
    Both (fun a a' => a = a' ∧ ¬ Bad a) ε p p := by
  refine ⟨fun F F' h1 hF => ?_, fun F F' h1 hF => ?_⟩ <;> rw [one_mul] <;>
    exact (mean_le_add_bad p h1 fun a _ hb => hF a a ⟨rfl, hb⟩).trans (by gcongr)
/-- A draw on the left alone, off an event of probability at most ε. -/
theorem left {f : α → PMF α'} {q : PMF β'} {Rel₂ : α' → β' → Prop} {ε₂ : ℝ≥0∞} (p : PMF α) {Bad : α → Prop}
    (h : mean p (fun a => ind (Bad a)) ≤ ε) (c₂ : ∀ a, ¬ Bad a → Both Rel₂ ε₂ (f a) q) : Both Rel₂ (ε + ε₂) (p.bind f) q := by
  have := (off p h).bind (f := f) (f' := fun _ => q) fun a _ r => c₂ a r.2
  rwa [PMF.bind_const] at this
end Both

/-- Two hosts along a run with two classes of calls, each with its own error. The invariant counts the calls of the second
class that are left. -/
theorem Both.run {h : (x : Q) → σ → PMF (A x × σ)} {h' : (x : Q) → τ → PMF (A x × τ)} {Inv : ℕ → σ → τ → Prop}
    {o o' : Q → Bool} {δ δ' : ℝ≥0∞} (hh : ∀ x s t n, (o' x).toNat ≤ n → Inv n s t →
      Both (fun r r' => r.1 = r'.1 ∧ Inv (n - (o' x).toNat) r.2 r'.2) ((o x).toNat * δ + (o' x).toNat * δ') (h x s) (h' x t))
    {p : Prog Q A α} {m n : ℕ} (hp : p.Calls o m) (hp' : p.Calls o' n) {s : σ} {t : τ} (hs : Inv n s t) :
    Both (fun r r' => r.1 = r'.1 ∧ ∃ k, Inv k r.2 r'.2) (m * δ + n * δ') (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing m n s t with
  | ret a => exact (Both.pure ⟨rfl, n, hs⟩).mono (fun _ _ r => r) zero_le
  | draw l k ih =>
    have := (Both.refl l).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ ∃ m, Inv m r.2 r'.2)
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b (hp b) (hp' b) hs
    simpa [lawWith] using this
  | ask x k ih =>
    have := (hh x s t n hp'.1 hs).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ ∃ m, Inv m r.2 r'.2)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        obtain ⟨e1, e2⟩ := e
        have := ih r.1 (hp.2 r.1) (hp'.2 r.1) e2; rwa [e1] at this ⊢
    refine this.mono (fun _ _ r => r) (le_of_eq ?_)
    rw [add_add_add_comm, ← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, Nat.add_sub_cancel' hp.1, Nat.add_sub_cancel' hp'.1]
end Fips204.Derived
