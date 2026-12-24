import Ml87.Glaze.Centred.Game.Proof.Pool.Flat
-- A copy of `Glaze.Centred.Game.Proof.Pool.PrivateTools` at the constants of ML-DSA-87.
/-! # Tools for hidden keys: hosts that agree until a flag, tables in two parts, and a value drawn again -/
noncomputable section
namespace Glaze.Game.Hybrid.Pads
open Common hiding Vec
open Classical Function
open scoped ENNReal
variable {Q Q' α β σ τ A Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- The host `h` is the host `g` read through `φ`, up to the calls after which `g` is in a bad state. -/
theorem until_bad {h : (x : Q) → σ → PMF (R x × σ)} {g : (x : Q) → τ → PMF (R x × τ)} {φ : τ → σ} {Bad : τ → Prop}
    (stays : ∀ x t, Bad t → ∀ r ∈ (g x t).support, Bad r.2)
    (agree : ∀ x t, (∀ r ∈ (g x t).support, Bad r.2) ∨ (g x t).map (fun r => (r.1, φ r.2)) = h x (φ t))
    (F : α → Prop) (p : Prog Q R α) (t : τ) :
    mean (lawWith h p (φ t)) (fun r => ind (F r.1)) ≤ mean (lawWith g p t) (fun r => ind (F r.1 ∨ Bad r.2)) ∧
    mean (lawWith g p t) (fun r => ind (F r.1 ∧ ¬ Bad r.2)) ≤ mean (lawWith h p (φ t)) fun r => ind (F r.1) := by
  induction p generalizing t with
  | ret a => simp only [lawWith, mean_pure]; exact ⟨ind_mono .inl, ind_mono And.left⟩
  | draw l k ih => simp only [lawWith, mean_bind]; exact ⟨mean_mono _ fun b _ => (ih b t).1, mean_mono _ fun b _ => (ih b t).2⟩
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases agree x t with b | e
    · constructor
      · refine (mean_le_one _ fun r => mean_ind_le_one _ _).trans (le_mean _ fun r hr => le_mean _ fun u hu => ?_)
        exact (ind_pos (.inr (lawWith_inv stays _ (b r hr) u hu))).ge
      · refine (mean_le _ fun r hr => mean_le _ fun u hu => ?_).trans zero_le
        exact (ind_neg fun c => c.2 (lawWith_inv stays _ (b r hr) u hu)).le
    · rw [← e, mean_map]
      exact ⟨mean_mono _ fun r _ => (ih r.1 r.2).1, mean_mono _ fun r _ => (ih r.1 r.2).2⟩

/-- Reads the cell `o`, and fills it from `ν` if it is empty. -/
def rd (o : Option A) (ν : PMF A) (set : A → σ) (s : σ) : PMF (A × σ) := o.elim (ν.map fun v => (v, set v)) fun v => .pure (v, s)
theorem rd_map (o : Option A) (ν : PMF A) (set : A → σ) (s : σ) (f : σ → τ) :
    (rd o ν set s).map (fun r => (r.1, f r.2)) = rd o ν (fun v => f (set v)) (f s) := by
  cases o with
  | none => exact PMF.map_comp ..
  | some v => exact PMF.pure_map ..
theorem ro_rd (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) (f : Tab V → τ) :
    (ro ν z T).map (fun r => (r.1, f r.2)) = rd (T z) (ν z) (fun v => f (update T z (some v))) (f T) := by
  rw [← rd_map]; congr 1
  rcases h : T z with _ | v
  exacts [ro_none ν h, ro_some ν h]
/-- The table that reads `S` on the points of `H` and `T` on the others. -/
def laid (H : Z → Prop) (S T : Tab V) : Tab V := fun z => if H z then S z else T z
theorem laid_update {H : Z → Prop} (S T : Tab V) {z : Z} (h : ¬ H z) (o : Option (V z)) :
    laid H S (update T z o) = update (laid H S T) z o := by
  funext y; by_cases e : y = z
  · subst e; simp [laid, h]
  · simp [laid, update_of_ne e]
theorem laid_set {H : Z → Prop} {S S' : Tab V} (T : Tab V) {z : Z} (h : H z) {o : Option (V z)} (e : S' z = o)
    (e' : ∀ y, H y → y ≠ z → S' y = S y) : laid H S' T = update (laid H S T) z o := by
  funext y; by_cases c : y = z
  · subst c; simp [laid, h, e]
  · rw [update_of_ne c]; unfold laid; split
    exacts [e' y ‹_› c, rfl]

/-- A part of a uniform value may be drawn again. -/
theorem mean_again [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {sw : α × β → α × β} (h : Involutive sw) (g : α → ℝ≥0∞) :
    mean (Common.unif α) g = mean (Common.unif α) fun a => mean (Common.unif β) fun b => g (sw (a, b)).1 := by
  rw [← mean_unif_prod fun x => g (sw x).1]
  refine ((mean_unif_equiv h.toPerm fun x => g x.1).trans ?_).symm
  rw [mean_unif_prod]; simp only [mean_const]

theorem paid_of_calls {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : p.Calls o n) : Paid (fun x => (o x).toNat) p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem paid_serve {c : Q → ℕ} {c' : Q' → ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Paid c' (h x s) (c x))
    {p : Prog Q R α} {n : ℕ} (hp : Paid c p n) (s : σ) : Paid c' (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact (Paid.bind (hh x s) fun r => ih r.1 (hp.2 r.1) r.2).mono (Nat.add_sub_cancel' hp.1).le

end Glaze.Game.Hybrid.Pads
