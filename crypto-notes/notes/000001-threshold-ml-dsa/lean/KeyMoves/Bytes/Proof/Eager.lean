import KeyMoves.Bytes.Proof.Joint
import Common.Tools.OracleTable

/-! # From each fixed table to a lazy table -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {E E' : ((z : Z) → V z) → Prop} {ε ε' : ℝ≥0∞}

theorem solve_bind (ω : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) : solve ω (p >>= f) = solve ω (f (solve ω p)) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask z k ih => exact ih _
@[simp] theorem solve_pure (ω : (z : Z) → V z) (a : α) : solve ω (pure a : Prog Z V α) = a := rfl
theorem solve_map (ω : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : solve ω (f <$> p) = f (solve ω p) := solve_bind ω p _
@[simp] theorem solve_call (ω : (z : Z) → V z) (z : Z) : solve ω (call z : Prog Z V (V z)) = ω z := rfl
/-- The table `ω` agrees with what was drawn. -/
def Extends (ω : (z : Z) → V z) (S : Common.Tab V) : Prop := ∀ z v, S z = some v → ω z = v
theorem Extends.update {ω : (z : Z) → V z} {S : Common.Tab V} {z v} (e : S z = none) (h : Extends ω (update S z (some v))) : Extends ω S ∧ ω z = v :=
  ⟨fun y w hy => h y w (by rwa [update_of_ne (by rintro rfl; simp [e] at hy)]), h z v (by simp)⟩
theorem lazy_some {z : Z} {S : Common.Tab V} {v} (e : S z = some v) (k : V z → Prog Z V α) : lazy ν (.ask z k) S = lazy ν (k v) S := by rw [lazy, e]
theorem lazy_none {z : Z} {S : Common.Tab V} (e : S z = none) (k : V z → Prog Z V α) :
    lazy ν (.ask z k) S = (ν z).bind fun v => lazy ν (k v) (update S z (some v)) := by rw [lazy, e]
theorem lazy_early (p : Prog Z V α) {z : Z} {S : Common.Tab V} (e : S z = none) (φ : α → ℝ≥0∞) :
    mean (lazy ν p S) φ = mean (ν z) fun v => mean (lazy ν p (update S z (some v))) φ := by
  simp only [lazy_eq_lawWith, mean_map]
  exact ro_early ν z p S e (φ := fun r => φ r.1) fun _ _ _ => rfl
theorem le_lazy {p : Prog Z V α} (hp : NoDraw p) {φ : α → ℝ≥0∞} {c : ℝ≥0∞} {S : Common.Tab V} (h : ∀ ω, Extends ω S → c ≤ φ (solve ω p)) :
    c ≤ mean (lazy ν p S) φ := by
  induction p generalizing S with
  | ret a => exact (h (fun z => (S z).getD (ν z).support_nonempty.choose) fun z v e => by simp [e]).trans (mean_pure a φ).ge
  | draw l k ih => exact hp.elim
  | ask z k ih =>
    rcases e : S z with _ | v
    · rw [lazy_none e, mean_bind]
      exact le_mean _ fun v _ => ih v (hp v) fun ω x => (x.update e).2 ▸ h ω (x.update e).1
    · rw [lazy_some e]; exact ih v (hp v) fun ω x => x z v e ▸ h ω x
theorem lazy_le_from {p : Prog Z V α} {p' : Prog Z V β} (hp : NoDraw p) (hp' : NoDraw p') {φ : α → ℝ≥0∞} {φ' : β → ℝ≥0∞} {S : Common.Tab V}
    (h : ∀ ω, Extends ω S → φ (solve ω p) ≤ φ' (solve ω p')) : mean (lazy ν p S) φ ≤ mean (lazy ν p' S) φ' := by
  induction p generalizing S with
  | ret a => exact (mean_pure a φ).le.trans (le_lazy hp' h)
  | draw l k ih => exact hp.elim
  | ask z k ih =>
    rcases e : S z with _ | v
    · rw [lazy_none e, mean_bind, lazy_early p' e]
      exact mean_mono _ fun v _ => ih v (hp v) fun ω x => (x.update e).2 ▸ h ω (x.update e).1
    · rw [lazy_some e]; exact ih v (hp v) fun ω x => x z v e ▸ h ω x
theorem lazy_le_of_solve {p : Prog Z V α} {p' : Prog Z V β} (hp : NoDraw p) (hp' : NoDraw p') {φ : α → ℝ≥0∞} {φ' : β → ℝ≥0∞}
    (h : ∀ ω, φ (solve ω p) ≤ φ' (solve ω p')) : mean (lazy ν p fun _ => none) φ ≤ mean (lazy ν p' fun _ => none) φ' :=
  lazy_le_from hp hp' fun ω _ => h ω
/-- One program after another. -/
def both (p : Prog Z V α) (q : Prog Z V β) : Prog Z V (α × β) := p >>= fun a => (a, ·) <$> q
theorem both_noDraw {p : Prog Z V α} {q : Prog Z V β} (hp : NoDraw p) (hq : NoDraw q) : NoDraw (both p q) := noDraw_bind hp fun _ => noDraw_map _ hq
theorem solve_both (ω : (z : Z) → V z) (p : Prog Z V α) (q : Prog Z V β) : solve ω (both p q) = (solve ω p, solve ω q) := by
  rw [both, solve_bind, solve_map]
theorem mean_both {p : Prog Z V α} {q : Prog Z V β} (hp : NoDraw p) (hq : NoDraw q) (φ : α → ℝ≥0∞) (ψ : β → ℝ≥0∞) :
    mean (lazy ν (both p q) fun _ => none) (fun r => φ r.1 + ψ r.2) ≤ mean (lazy ν p fun _ => none) φ + mean (lazy ν q fun _ => none) ψ := by
  rw [mean_add]
  exact add_le_add (lazy_le_of_solve (both_noDraw hp hq) hp fun ω => by rw [solve_both]) (lazy_le_of_solve (both_noDraw hp hq) hq fun ω => by rw [solve_both])

theorem Rare.mono (h : Rare ν E ε) (i : ∀ ω, E' ω → E ω) (le : ε ≤ ε') : Rare ν E' ε' :=
  let ⟨β, q, φ, a, b, c⟩ := h; ⟨β, q, φ, a, fun ω e => b ω (i ω e), c.trans le⟩
theorem Rare.or (h : Rare ν E ε) (h' : Rare ν E' ε') : Rare ν (fun ω => E ω ∨ E' ω) (ε + ε') := by
  obtain ⟨β, q, φ, a, b, c⟩ := h
  obtain ⟨β', q', φ', a', b', c'⟩ := h'
  refine ⟨_, both q q', fun r => φ r.1 + φ' r.2, both_noDraw a a', fun ω e => ?_, (mean_both a a' φ φ').trans (add_le_add c c')⟩
  rw [solve_both]
  exact e.elim (fun e => (b ω e).trans le_self_add) fun e => (b' ω e).trans le_add_self
theorem Rare.exists (n : ℕ) {E : ℕ → ((z : Z) → V z) → Prop} (h : ∀ i < n, Rare ν (E i) ε) : Rare ν (fun ω => ∃ i < n, E i ω) (n * ε) := by
  induction n with
  | zero => exact ⟨Unit, .ret (), fun _ => 0, trivial, fun _ ⟨_, h, _⟩ => by omega, by simp⟩
  | succ n ih =>
    refine ((ih fun i hi => h i (by omega)).or (h n (by omega))).mono (fun ω ⟨i, hi, e⟩ => ?_) (by push_cast; rw [add_mul, one_mul])
    exact (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (fun l => .inl ⟨i, l, e⟩) fun l => .inr (l ▸ e)
theorem Rare.use (h : Rare ν E ε) {p : Prog Z V α} {p' : Prog Z V β} (hp : NoDraw p) (hp' : NoDraw p') {φ : α → ℝ≥0∞} {φ' : β → ℝ≥0∞} (h1 : ∀ a, φ a ≤ 1)
    (i : ∀ ω, ¬ E ω → φ (solve ω p) ≤ φ' (solve ω p')) : mean (lazy ν p fun _ => none) φ ≤ mean (lazy ν p' fun _ => none) φ' + ε := by
  obtain ⟨γ, q, ψ, a, b, c⟩ := h
  refine (lazy_le_of_solve hp (both_noDraw hp' a) (φ' := fun r => φ' r.1 + ψ r.2) fun ω => ?_).trans ((mean_both hp' a φ' ψ).trans (add_le_add le_rfl c))
  rw [solve_both]
  by_cases e : E ω
  exacts [((h1 _).trans (b ω e)).trans le_add_self, (i ω e).trans le_self_add]

end KeyMoves.Bytes
