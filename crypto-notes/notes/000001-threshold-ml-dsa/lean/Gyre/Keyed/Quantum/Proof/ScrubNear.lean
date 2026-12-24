import Gyre.Keyed.Quantum.Proof.RedrawMove
/-! # Programs on drawn tables that no later test tells apart -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted.Scrub
open Common Classical Function
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- The mean of a test of the result. -/
def val (c : Prog Z V α) (φ : α → ℝ≥0∞) (U : Tab V) : ℝ≥0∞ := mean (lawWith (ro ν) c U) fun r => φ r.1
theorem val_seq (c : Prog Z V α) (f : α → Prog Z V β) (φ : β → ℝ≥0∞) (U) :
    val ν (c >>= f) φ U = mean (lawWith (ro ν) c U) fun r => val ν (f r.1) φ r.2 := by unfold val; rw [lawWith_seq, mean_bind]
theorem val_le_one (c : Prog Z V α) {φ : α → ℝ≥0∞} (h : ∀ a, φ a ≤ 1) (U) : val ν c φ U ≤ 1 := mean_le_one _ fun _ => h _
theorem val_early (c : Prog Z V α) (φ : α → ℝ≥0∞) {U : Tab V} {x : Z} (h : U x = none) :
    val ν c φ U = mean (ν x) fun v => val ν c φ (update U x (some v)) := ro_early ν x c U h (φ := fun r => φ r.1) fun _ _ _ => rfl
/-- Whatever follows, the first program wins at most `ε` more often than the second. -/
def Close (ε : ℝ≥0∞) (c c' : Prog Z V α) (U : Tab V) : Prop :=
  ∀ (β : Type) (K : α → Prog Z V β) (φ : β → ℝ≥0∞), (∀ b, φ b ≤ 1) → val ν (c >>= K) φ U ≤ val ν (c' >>= K) φ U + ε
variable {ν} {ε ε' : ℝ≥0∞} {c c' c'' : Prog Z V α} {U : Tab V}
theorem Close.refl (c : Prog Z V α) (ε U) : Close ν ε c c U := fun _ _ _ _ => le_self_add
theorem Close.trans (h : Close ν ε c c' U) (h' : Close ν ε' c' c'' U) : Close ν (ε' + ε) c c'' U := fun β K φ h1 =>
  (h β K φ h1).trans (by rw [← add_assoc]; gcongr; exact h' β K φ h1)
theorem Close.left (h : Close ν ε c c' U) (f : α → Prog Z V β) : Close ν ε (c >>= f) (c' >>= f) U := fun γ K φ h1 => by
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]; exact h γ _ φ h1
theorem Close.right {f f' : α → Prog Z V β} (h : ∀ r ∈ (lawWith (ro ν) c U).support, Close ν ε (f r.1) (f' r.1) r.2) :
    Close ν ε (c >>= f) (c >>= f') U := fun γ K φ h1 => by
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, val_seq, val_seq, ← mean_const (lawWith (ro ν) c U) ε, ← mean_add]
  exact mean_mono _ fun r hr => h r hr γ K φ h1
/-- A read that the second program does not make. -/
theorem close_read (x : Z) {f : V x → Prog Z V α}
    (h : ∀ v U', U' x = some v → (∀ a, a ≠ x → U' a = U a) → (∀ w, U x = some w → v = w) → Close ν ε (f v) c' U') :
    Close ν ε (call x >>= f) c' U := fun β K φ h1 => by
  rw [LawfulMonad.bind_assoc, val_seq, lawWith_call]
  cases e : U x with
  | some v => rw [ro_some _ e, mean_pure]; exact h v U e (fun _ _ => rfl) (fun w e' => Option.some.inj (e.symm.trans e')) β K φ h1
  | none =>
    rw [ro_none _ e, mean_map, val_early ν _ φ e, ← mean_const (ν x) ε, ← mean_add]
    exact mean_mono _ fun v _ => h v _ (update_self ..) (fun a ha => update_of_ne ha ..) (fun w e' => by rw [e] at e'; cases e') β K φ h1
/-- A guess at a value that the table lacks. -/
theorem close_guess (x : Z) (a : V x) (f : Prop → α) (h : U x = none) (hε : ν x a ≤ ε) :
    Close ν ε ((fun b => f (a = b)) <$> call x) (pure (f False)) U := fun β K φ h1 => by
  rw [pure_bind, val_seq, lawWith_map, lawWith_call, ro_none _ h, mean_map, mean_map, val_early ν _ φ h]
  have g : mean (ν x) (fun v => ind (v = a)) ≤ ε := by
    refine le_trans (le_of_eq ?_) hε
    unfold mean; rw [tsum_eq_single a fun v hv => by simp [ind_neg hv]]; simp [ind_pos]
  refine le_trans ?_ (add_le_add le_rfl g)
  refine le_trans (mean_mono _ fun v _ => ?_) (mean_add (ν x) _ _).le
  by_cases hv : a = v
  · exact (val_le_one ν _ h1 _).trans (by rw [ind_pos hv.symm]; exact le_add_self)
  · dsimp only; rw [eq_false hv]; exact le_self_add
theorem close_each {Q σ : Type} {R : Q → Type} (K : (x : Q) → σ → Prog Z V (R x × σ)) {n : ℕ} (f f' : Fin n → Prog Q R α)
    (Pre : Fin n → Tab V → Prop) (hn : ∀ i b U, Pre i U → Close ν ε ((f i).serve K b) ((f' i).serve K b) U)
    (hp : ∀ i j b U, i ≠ j → Pre j U → ∀ r ∈ (lawWith (ro ν) ((f' i).serve K b) U).support, Pre j r.2)
    (b : σ) (U : Tab V) (hU : ∀ i, Pre i U) : Close ν (n * ε) ((each n f).serve K b) ((each n f').serve K b) U := by
  induction n generalizing b U with
  | zero => exact Close.refl _ _ _
  | succ n ih =>
    simp only [each, serve_seq]
    rw [Nat.cast_succ, add_mul, one_mul]
    refine ((hn 0 b U (hU 0)).left _).trans (Close.right fun r hr => Close.left ?_ _)
    exact ih _ _ (fun i => Pre i.succ) (fun i => hn i.succ) (fun i j b U h => hp i.succ j.succ b U fun e => h (Fin.succ_injective _ e)) _ _
      fun i => hp 0 i.succ b U (Fin.succ_ne_zero i).symm (hU _) r hr
/-- A run that calls only points in `P` fills the table only there. -/
theorem fills {P : Z → Prop} {post} (hc : Path P (fun _ _ => True) post c) (hU : ∀ a, U a ≠ none → P a) :
    ∀ r ∈ (lawWith (ro ν) c U).support, ∀ a, r.2 a ≠ none → P a := fun r hr =>
  (Path.holds (Inv := fun U : Tab V => ∀ a, U a ≠ none → P a) (fun x U hx hU r hr => ⟨trivial, fun a h => by
    by_cases e : a = x
    · exact e ▸ hx
    · rw [(mem_ro _ hr).1, update_of_ne e] at h; exact hU a h⟩) hc hU r hr).2
end Gyre.Keyed.Typed.Lifted.Scrub
