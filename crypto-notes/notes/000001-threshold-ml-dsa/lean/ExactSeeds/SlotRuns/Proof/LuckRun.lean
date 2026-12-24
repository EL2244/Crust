import ExactSeeds.SlotRuns.Proof.MidDefs
/-! Two hosts along a run, up to bad steps that a potential bounds, and programs that call the second of two hosts once at most. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common
open scoped ENNReal
variable {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem run_potential {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {I : σ → τ → Prop}
    {Bad : (x : Q) → σ → R x × σ → Prop} {Φ : σ → ℝ≥0∞} {K : ℕ → ℕ → σ → Prop} {o o' : Q → Bool} {δ δ' : ℝ≥0∞}
    (step : ∀ x s t, I s t → Coupled (fun r r' => Bad x s r ∨ (r.1 = r'.1 ∧ I r.2 r'.2)) 1 0 (h x s) (h' x t))
    (keep : ∀ x s t a b, I s t → (o x).toNat ≤ a → (o' x).toNat ≤ b → K a b s →
      ∀ r ∈ (h x s).support, K (a - (o x).toNat) (b - (o' x).toNat) r.2)
    (pot : ∀ x s t a b, I s t → (o x).toNat ≤ a → (o' x).toNat ≤ b → K a b s →
      mean (h x s) (fun r => if Bad x s r then 1 else Φ r.2) ≤ Φ s + ((o x).toNat * δ + (o' x).toNat * δ'))
    {F : α × σ → ℝ≥0∞} {F' : α × τ → ℝ≥0∞} (one : ∀ r, F r ≤ 1) (last : ∀ a s t, I s t → F (a, s) ≤ F' (a, t))
    {p : Prog Q R α} {a b : ℕ} (ha : p.Calls o a) (hb : p.Calls o' b) {s : σ} {t : τ} (i : I s t) (k : K a b s) :
    mean (lawWith h p s) F ≤ mean (lawWith h' p t) F' + (Φ s + (a * δ + b * δ')) := by
  induction p generalizing a b s t with
  | ret x => simpa only [lawWith, mean_pure] using (last x s t i).trans le_self_add
  | draw l f ih =>
    simp only [lawWith, mean_bind]
    rw [← mean_add_const]
    exact mean_mono l fun x _ => ih x (ha x) (hb x) i k
  | ask x f ih =>
    simp only [lawWith, mean_bind]
    let c : ℝ≥0∞ := (a - (o x).toNat : ℕ) * δ + (b - (o' x).toNat : ℕ) * δ'
    let Ψ : R x × σ → ℝ≥0∞ := fun r => (if Bad x s r then 1 else Φ r.2) + c
    let G : R x × σ → ℝ≥0∞ := fun r => mean (lawWith h (f r.1) r.2) F
    have G1 (r) : G r ≤ 1 := mean_le_one _ one
    have c1 := step x s t i (fun r => if r ∈ (h x s).support then G r - Ψ r else 0) (fun r => mean (lawWith h' (f r.1) r.2) F')
      (fun r => by split_ifs; exacts [tsub_le_self.trans (G1 r), zero_le_one]) fun r r' e => by
        split_ifs with hr
        · rw [tsub_le_iff_right]
          by_cases B : Bad x s r
          · exact (G1 r).trans (le_add_left (by simp only [Ψ, if_pos B]; exact le_self_add))
          · obtain ⟨e1, e2⟩ := e.resolve_left B
            simp only [Ψ, if_neg B, ← e1]
            exact ih r.1 (ha.2 _) (hb.2 _) e2 (keep x s t a b i ha.1 hb.1 k r hr)
        · exact zero_le
    rw [one_mul, add_zero] at c1
    calc mean (h x s) G ≤ mean (h x s) fun r => (if r ∈ (h x s).support then G r - Ψ r else 0) + Ψ r :=
          mean_mono _ fun r hr => by rw [if_pos hr]; exact le_tsub_add
      _ ≤ _ + (Φ s + ((o x).toNat * δ + (o' x).toNat * δ') + c) := by
          rw [mean_add]
          exact add_le_add c1 ((mean_add_const ..).le.trans (add_le_add (pot x s t a b i ha.1 hb.1 k) le_rfl))
      _ = _ := by
          congr 1
          rw [add_assoc, add_add_add_comm, ← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, Nat.add_sub_cancel' ha.1,
            Nat.add_sub_cancel' hb.1]

variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)} {p : Prog (Q ⊕ Q') (Two R R') α}
/-- With no call, the state of the second host stays. -/
theorem second_stays (c : p.Calls Sum.isRight 0) (s : σ) (t : τ) : ∀ r ∈ (lawWith (beside h h') p (s, t)).support, r.2.2 = t := by
  induction p generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (c b) s r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rcases x with x | x
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact ih _ (c.2 _) _ r hb
    · exact absurd c.1 (by simp)
/-- With one call at most, a bound for each call holds for the run. -/
theorem one_call (c : p.Calls Sum.isRight 1) {φ : τ → ℝ≥0∞} {t : τ} {e : ℝ≥0∞} (h₀ : φ t ≤ e)
    (h₁ : ∀ z, mean (h' z t) (fun r => φ r.2) ≤ e) (s : σ) : mean (lawWith (beside h h') p (s, t)) (fun r => φ r.2.2) ≤ e := by
  induction p generalizing s with
  | ret a => exact (mean_pure _ _).le.trans h₀
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (c b) s)
  | ask x k ih =>
    refine (mean_bind _ _ _).le.trans ?_
    rcases x with x | x
    · exact (mean_map _ _ _).le.trans (mean_le _ fun w _ => ih _ (c.2 _) _)
    · refine (mean_map _ _ _).le.trans ((mean_mono _ fun w _ => mean_le _ fun r hr => ?_).trans (h₁ x))
      rw [second_stays (c.2 _) _ _ r hr]
end ExactSeeds.SlotRuns.Proof
