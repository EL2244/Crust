import Block.Active.Statement.Lower
import Common.Tools.Calls
/-! # An order of moves passes through a layer that keeps the marks -/
noncomputable section
namespace MoulinBlock.Active
open Common Classical
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {κ : Q → Mark} {κ' : Q' → Mark} {D D' : Set ℕ}

/-- The moves whose mark is neither `m` nor `other`. -/
def off (κ : Q → Mark) (m : Mark) (y : Q) : Bool := decide (κ y ≠ m ∧ κ y ≠ .other)
theorem off_same {y : Q} {m} (h : κ y = m) : off κ m y = false := decide_eq_false fun e => e.1 h
theorem off_other {y : Q} {m} (h : κ y = .other) : off κ m y = false := decide_eq_false fun e => e.2 h
theorem only_ask {y : Q} {m} {k : R y → Prog Q R α} (h : κ y = m ∨ κ y = .other) (hk : ∀ r, (k r).Calls (off κ m) 0) :
    (Prog.ask y k).Calls (off κ m) 0 := by
  have e : off κ m y = false := h.elim off_same off_other
  exact ⟨by rw [e]; rfl, fun r => by rw [e]; exact hk r⟩
namespace Orderly
theorem mono {p : Prog Q R α} (h : Orderly κ p D) (e : D' ⊆ D) : Orderly κ p D' := by
  induction p generalizing D D' with
  | ret => trivial
  | draw _ k ih => exact fun b => ih b (h b) e
  | ask x k ih => exact ⟨h.1, fun c hc => h.2.1 c (e hc), fun r => ih r (h.2.2 r) (Set.union_subset_union_left _ e)⟩
theorem map {p : Prog Q R α} {f : α → β} (h : Orderly κ p D) : Orderly κ (f <$> p) D := by
  induction p generalizing D with
  | ret => trivial
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem sample_bind {μ : PMF α} {f : α → Prog Q R β} (h : ∀ a, Orderly κ (f a) D) : Orderly κ (sample μ >>= f) D := h
/-- A part that asks only moves of the mark `m` and other moves. -/
theorem bind {m} {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls (off κ m) 0) (h1 : m ≠ .bad) (h2 : ∀ c ∈ D, m ≠ .join c)
    (hf : ∀ a, Orderly κ (f a) (D ∪ {c | m = .reply c})) : Orderly κ (p.bind f) D := by
  induction p generalizing D with
  | ret a => exact (hf a).mono Set.subset_union_left
  | draw _ k ih => exact fun b => ih b (hp b) h2 hf
  | ask y k ih =>
    have e : off κ m y = false := by have := hp.1; cases h : off κ m y <;> simp_all
    have hy : κ y = m ∨ κ y = .other := by simpa [off, or_iff_not_imp_left] using e
    have hk (r) : (k r).Calls (off κ m) 0 := by have := hp.2 r; rwa [e] at this
    refine ⟨?_, fun c hc => ?_, fun r => ih r (hk r) ?_ fun a => (hf a).mono ?_⟩
    · rcases hy with h | h <;> rw [h]; exacts [h1, nofun]
    · rcases hy with h | h <;> rw [h]; exacts [h2 c hc, nofun]
    · rintro c (hc | hc)
      · exact h2 c hc
      · rcases hy with h | h
        · rw [← h, show κ y = _ from hc]; nofun
        · exact nomatch h.symm.trans hc
    · rintro c ((hc | hc) | hc)
      · exact .inl hc
      · rcases hy with h | h
        · exact .inr (h.symm.trans hc)
        · exact nomatch h.symm.trans hc
      · exact .inr hc
/-- A part with other moves alone. -/
theorem quiet {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls (off κ .other) 0) (hf : ∀ a, Orderly κ (f a) D) :
    Orderly κ (p >>= f) D := bind hp nofun (fun _ _ => nofun) fun a => (hf a).mono fun _ h => h.elim id nofun
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls (off κ' (κ x)) 0) {p : Prog Q R α}
    (hp : Orderly κ p D) (s : σ) : Orderly κ' (p.serve h s) D := by
  induction p generalizing D s with
  | ret => trivial
  | draw _ k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact bind (hh x s) hp.1 hp.2.1 fun r => ih r.1 (hp.2.2 r.1) r.2
theorem via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls (off κ' (κ x)) 0) {p : Prog Q R α}
    (hp : Orderly κ p D) : Orderly κ' (p.via g) D := by
  induction p generalizing D with
  | ret => trivial
  | draw _ k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact bind (hg x) hp.1 hp.2.1 fun r => ih r (hp.2.2 r)
theorem aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α}
    (hp : Orderly (Sum.elim κ fun _ => .other) p D) : Orderly κ (Common.aside ν p) D := by
  refine map (serve (fun y T => ?_) hp _)
  rcases y with y | y
  · exact only_ask (.inl rfl) fun _ => trivial
  · simp only [keeps]; split
    exacts [trivial, fun _ => trivial]
end Orderly
end MoulinBlock.Active
