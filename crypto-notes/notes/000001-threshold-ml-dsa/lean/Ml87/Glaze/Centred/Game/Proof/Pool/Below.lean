import Ml87.Glaze.Centred.Game.Proof.Pool.Flat
-- A copy of `Glaze.Centred.Game.Proof.Pool.Below` at the constants of ML-DSA-87.
/-! # The tosses alone below a run, and rules for paths -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Classical
open scoped ENNReal
variable {Γ : Setting} {α β σ : Type} (C : Finset (Party Γ.ρ))

/-- Keys and secrets, as a layer over the tosses. -/
def others (priv : Bool) : (x : PadOp Γ ⊕ Rest Γ) → KeySt Γ × SecSt Γ →
    Prog (TossOp Γ) TossOp.Ans (Two (fun _ => Coin) Rest.Ans x × KeySt Γ × SecSt Γ)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> sample (padHost C priv x s.1)
  | .inr (.inl x), s => (fun r => (r.1, r.2, s.2)) <$> sample (keyHost C priv x s.1)
  | .inr (.inr (.inl x)), s => (fun r => (r.1, s.1, r.2)) <$> sample (secHost x s.2)
  | .inr (.inr (.inr x)), s => (·, s) <$> call x
theorem mean_base (priv set : Bool) (P : Prog (PadOp Γ ⊕ Rest Γ) (Two (fun _ => Coin) Rest.Ans) α) (s : BaseSt Γ)
    (φ : α × BaseSt Γ → ℝ≥0∞) : mean (lawWith (base C priv set) P s) φ =
      mean (lawWith (tossHost set) (P.serve (others C priv) (s.1, s.2.1)) s.2.2) fun r => φ (r.1.1, r.1.2.1, r.1.2.2, r.2) := by
  have e := lawWith_abs (h := under (tossHost set) (others C priv)) (h' := base C priv set) (fun u => (u.1.1, u.1.2, u.2))
    (fun x u => by
      rcases x with x | x | x | x <;>
        simp only [under, others, base, lawWith_map, lawWith_sample, lawWith_call, PMF.map_comp] <;> rfl) P ((s.1, s.2.1), s.2.2)
  rw [mean_lawWith_serve, ← e, mean_map]
/-- All layers above the tosses, as one program. -/
def above (Qa Qr : ℕ) (priv split : Bool) (D : Prog (Mid Γ) Mid.Ans α) (K : Party Γ.ρ → Party Γ.ρ → B32) :=
  ((D.serve (upper C Qa Qr) {}).serve (coinLayer C split) {}).serve (others C priv) ({ K := K }, {})
theorem mean_above (Qa Qr : ℕ) (priv set split : Bool) (D : Prog (Mid Γ) Mid.Ans α) (φ : α → TossSt Γ → ℝ≥0∞) :
    mean (run C Qa Qr priv set split D) (fun e => φ e.1.1.1 e.2.2.2) = mean (Common.unif _) fun K =>
      mean (lawWith (tossHost set) (above C Qa Qr priv split D K) {}) fun r => φ r.1.1.1.1 r.2 := by
  rw [run, mean_bind]
  exact mean_congr _ fun K _ => mean_base ..

section Paths
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ} {n : ℕ}
theorem Paid.pure (a : α) : Paid c (pure a : Prog Q R α) n := trivial
theorem Paid.call {x : Q} (h : c x ≤ n) : Paid c (call x : Prog Q R _) n := ⟨h, fun _ => trivial⟩
theorem Paid.sample (l : PMF α) : Paid c (sample l : Prog Q R α) n := fun _ _ => trivial
theorem Paid.first {p : Prog Q R α} {f : α → Prog Q R β} (h : Paid c p n) (hf : ∀ a, Paid c (f a) 0) : Paid c (p >>= f) n := h.bind hf
theorem Paid.next {p : Prog Q R α} {f : α → Prog Q R β} (h : Paid c p 0) (hf : ∀ a, Paid c (f a) n) : Paid c (p >>= f) n :=
  (h.bind hf).mono (Nat.zero_add n).le
theorem Paid.map {p : Prog Q R α} (f : α → β) (h : Paid c p n) : Paid c (f <$> p) n := h.first fun _ => trivial
theorem Paid.each {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ i, Paid c (f i) 0) : Paid c (each k f) 0 := by
  induction k with
  | zero => trivial
  | succ k ih => exact (h 0).first fun _ => (ih fun i => h i.succ).first fun _ => trivial
theorem Paid.members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (h : ∀ i, Paid c (f i) 0) :
    Paid c (forMembers S d f) 0 := Paid.each fun i => by split <;> [exact h i; trivial]
theorem Paid.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Paid c' (h x s) (c x)) {p : Prog Q R α} (hp : Paid c p n)
    (s : σ) : Paid c' (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact ((hh x s).bind fun r => ih r.1 (hp.2 _) r.2).mono (by have := hp.1; omega)
/-- Each result on a path inside the supports meets `P`. -/
def Ends (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Ends P (k b)
  | .ask _ k => ∀ r, Ends P (k r)
variable {P : α → Prop} {P' : β → Prop}
theorem Ends.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Ends P p) (hf : ∀ a, P a → Ends P' (f a)) : Ends P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
theorem Ends.all (p : Prog Q R α) (h : ∀ a, P a) : Ends P p := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ih
theorem Ends.skip {p : Prog Q R α} {f : α → Prog Q R β} (hf : ∀ a, Ends P' (f a)) : Ends P' (p >>= f) :=
  (Ends.all (P := fun _ => True) p fun _ => trivial).bind fun a _ => hf a
theorem Ends.map {p : Prog Q R α} {f : α → β} (h : Ends P p) (hf : ∀ a, P a → P' (f a)) : Ends P' (f <$> p) := h.bind hf
theorem Ends.skip_map {p : Prog Q R α} {f : α → β} (hf : ∀ a, P' (f a)) : Ends P' (f <$> p) := Ends.skip hf
theorem Ends.law {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} (hp : Ends P p) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, hl, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b hl) s r hb
  | ask x k ih => intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (hp _) _ r hb
end Paths

end Glaze.Game.Hybrid
