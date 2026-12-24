import Common.Tools.Law
/-! # Two hosts, of which the first holds values that the second never draws -/
noncomputable section
namespace SealedScalar
open Common Classical
open scoped ENNReal
variable {Q α σ τ : Type} {R : Q → Type}

/-- On each path that can occur the calls cost at most `n`, where the call `x` costs `c x`. -/
def Costs (c : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Costs c (k b) n
  | .ask x k, n => c x ≤ n ∧ ∀ r, Costs c (k r) (n - c x)
theorem Costs.mono {c : Q → ℕ} {p : Prog Q R α} {n m : ℕ} (h : Costs c p n) (l : n ≤ m) : Costs c p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem costs_of_calls {o : Q → Bool} {w : ℕ} {p : Prog Q R α} {n m : ℕ} (h : Law.Calls o p n) (h' : Law.Calls (!o ·) p m) :
    Costs (fun x => if o x then 1 else w) p (n + w * m) := by
  induction p generalizing n m with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    obtain ⟨a, b⟩ := h
    obtain ⟨a', b'⟩ := h'
    cases e : o x <;> simp only [e, Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true] at a b a' b'
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      refine ⟨by simp only [e, Bool.false_eq_true, if_false, mul_add]; omega, fun r => (ih r (b r) (b' r)).mono ?_⟩
      simp only [e, Bool.false_eq_true, if_false, Nat.add_sub_cancel, mul_add]; omega
    · exact ⟨by simp only [e, if_true]; omega, fun r => (ih r (b r) (b' r)).mono (by simp only [e, if_true, Nat.sub_zero]; omega)⟩
theorem costs_one {p : Prog Q R α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Costs (fun _ => 1) p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

variable (Φ : τ → PMF σ) (Inv : ℕ → τ → Prop) (Ψ : τ → ℝ≥0∞) (δ : ℝ≥0∞)
/-- One move. From the states that `j` stands for, `a` does no better than `a'` does from `j`, up to the potential and `c δ`. -/
def Moves {β : Type} (c : ℕ) (a : σ → PMF (β × σ)) (a' : τ → PMF (β × τ)) : Prop :=
  ∀ n j, Inv (n + c) j → ∀ (F : β × σ → ℝ≥0∞) (F' : β × τ → ℝ≥0∞), (∀ r, F r ≤ 1) →
    (∀ r j', Inv n j' → mean (Φ j') (fun s => F (r, s)) ≤ F' (r, j') + Ψ j') →
    mean (Φ j) (fun s => mean (a s) F) ≤ mean (a' j) F' + Ψ j + c * δ
variable {Φ Inv Ψ δ}
/-- The premise is needed on the support alone. -/
theorem Moves.on {β : Type} {c : ℕ} {a : σ → PMF (β × σ)} {a' : τ → PMF (β × τ)} (h : Moves Φ Inv Ψ δ c a a') {n j}
    (i : Inv (n + c) j) {F : β × σ → ℝ≥0∞} {F' : β × τ → ℝ≥0∞} (one : ∀ r, F r ≤ 1)
    (H : ∀ r ∈ (a' j).support, Inv n r.2 → mean (Φ r.2) (fun s => F (r.1, s)) ≤ F' r + Ψ r.2) :
    mean (Φ j) (fun s => mean (a s) F) ≤ mean (a' j) F' + Ψ j + c * δ := by
  have := h n j i F (fun r => if r ∈ (a' j).support then F' r else ⊤) one fun r j' i' => by
    split_ifs with m
    · exact H _ m i'
    · simp
  rwa [mean_congr (a' j) (g' := F') fun r hr => if_pos hr] at this
theorem Moves.mono {β : Type} {c c' : ℕ} {a : σ → PMF (β × σ)} {a' : τ → PMF (β × τ)} (h : Moves Φ Inv Ψ δ c a a') (l : c ≤ c')
    (mono : ∀ n m j, n ≤ m → Inv m j → Inv n j) : Moves Φ Inv Ψ δ c' a a' := fun n j i F F' one H =>
  (h n j (mono _ _ _ (by omega) i) F F' one H).trans (by gcongr)
/-- **A whole run** is one move. -/
theorem Moves.run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {c : Q → ℕ}
    (mono : ∀ n m j, n ≤ m → Inv m j → Inv n j) (step : ∀ x, Moves Φ Inv Ψ δ (c x) (h x) (h' x)) {p : Prog Q R α} {k : ℕ}
    (hp : Costs c p k) : Moves Φ Inv Ψ δ k (lawWith h p) (lawWith h' p) := by
  induction p generalizing k with
  | ret a =>
    intro n j i F F' _ H
    simp only [lawWith, mean_pure]
    exact (H a j (mono _ _ _ (by omega) i)).trans le_self_add
  | draw q f ih =>
    intro n j i F F' one H
    simp only [lawWith, mean_bind]
    rw [mean_comm, add_assoc, ← mean_add_const]
    exact mean_mono _ fun b hb => (ih b (hp b hb) n j i F F' one H).trans_eq (add_assoc ..)
  | ask x f ih =>
    intro n j i F F' one H
    obtain ⟨k, rfl⟩ : ∃ m, k = m + c x := ⟨k - c x, by have := hp.1; omega⟩
    simp only [lawWith, mean_bind]
    have := step x (n + k) j (by rwa [add_assoc]) (fun r => mean (lawWith h (f r.1) r.2) F)
      (fun r => mean (lawWith h' (f r.1) r.2) F' + k * δ) (fun r => mean_le_one _ one) fun r j' i' =>
        (ih r (by simpa using hp.2 r) n j' i' F F' one H).trans_eq (add_right_comm ..)
    refine this.trans_eq ?_
    rw [mean_add_const]; push_cast; ring
end SealedScalar
