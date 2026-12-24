import SeedEngine.Proof.PadsTable
/-! Fixed answers from a hidden table against a host that draws its answers, up to a foul and up to tests that guess. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Box
open Common Function Classical
open SeedEngine.Proof.Hidden
open scoped ENNReal
variable {Q α W L D Y : Type} {R : Q → Type}

/-- Translations of the table keep the test and move the value freely, as far as the map π reads it. -/
theorem shows_read [Fintype W] [AddGroup W] [Fintype D] [AddGroup D] {K : W → Prop} {φ : W → D} (π : D → Y)
    (h : ∀ δ, ∃ e, (∀ w, K (w + e) ↔ K w) ∧ ∀ w, π (φ (w + e)) = π (φ w + δ)) :
    Shows (unif W) K (fun w => π (φ w)) ((unif D).map π) := fun g => by
  choose d keeps moves using h
  have one (δ : D) : mean (unif W) (fun w => ind (K w) * g (π (φ w))) = mean (unif W) fun w => ind (K w) * g (π (φ w + δ)) := by
    rw [← mean_unif_equiv (Equiv.addRight (d δ))]
    simp only [Equiv.coe_addRight, keeps, moves]
  rw [← mean_const (unif D) (mean (unif W) fun w => ind (K w) * g (π (φ w))), mean_congr (unif D) fun δ _ => one δ, mean_comm,
    ← mean_mul_const, mean_map]
  refine mean_congr _ fun w _ => ?_
  rw [mean_mul]
  exact congrArg _ (mean_unif_equiv (Equiv.addLeft (φ w)) fun δ => g (π δ))

theorem shows_congr {μ : PMF W} {K : W → Prop} {φ φ' : W → Y} {ν : PMF Y} (h : Shows μ K φ ν) (e : ∀ w, K w → φ' w = φ w) :
    Shows μ K φ' ν := fun g => by
  rw [← h g]
  refine mean_congr _ fun w _ => ?_
  by_cases k : K w
  · rw [e w k]
  · simp [ind_neg k]

/-- An event that fixes a value which translations move freely is rare. -/
theorem guess_le [Fintype W] [AddGroup W] [Fintype D] [AddGroup D] {K E : W → Prop} {φ : W → D} (y : D)
    (h : ∀ δ, ∃ e, (∀ w, K (w + e) ↔ K w) ∧ ∀ w, φ (w + e) = φ w + δ) (i : ∀ w, E w → φ w = y) :
    mean (unif W) (fun w => ind (K w ∧ E w)) ≤ mean (unif W) (fun w => ind (K w)) * (Fintype.card D : ℝ≥0∞)⁻¹ := by
  have := shows_read (K := K) (φ := φ) id h fun d => ind (d = y)
  rw [mean_map] at this
  simp only [id, mean_ind_eq, unif_apply] at this
  rw [← this]
  exact mean_mono _ fun w _ => by rw [← ind_and]; exact ind_mono fun a => ⟨a.1, i w a.2⟩

variable (μ : PMF W) (ans : W → (x : Q) → R x) (sim : (x : Q) → L → PMF (R x × L)) (K : L → W → Prop) (bad Good : L → Prop)
/-- What a call does on a good log: it fouls, it shows a value that the log then holds, or it is a test that errs with chance ε. -/
inductive Kind (x : Q) (s : L) (ε : ℝ≥0∞) : Prop
  | fouls : (∀ r ∈ (sim x s).support, bad r.2) → Kind x s ε
  | shows (note : R x → L) : Shows μ (K s) (fun w => (ans w x, note (ans w x))) (sim x s) →
      (∀ r w, K (note r) w ↔ K s w ∧ ans w x = r) → (∀ r, Good (note r)) → Kind x s ε
  | tests (r : R x) (s' : L) : sim x s = .pure (r, s') → (∀ w, K s' w ↔ K s w) → Good s' →
      mean μ (fun w => ind (K s w ∧ ans w x ≠ r)) ≤ mean μ (fun w => ind (K s w)) * ε → Kind x s ε

variable {μ ans sim K bad Good} {o o' : Q → Bool} {ε ε' : ℝ≥0∞}
theorem run (stay : ∀ x s, bad s → ∀ r ∈ (sim x s).support, bad r.2)
    (step : ∀ x s, Good s → Kind μ ans sim K bad Good x s ((o x).toNat * ε + (o' x).toNat * ε'))
    {F : α → ℝ≥0∞} (hF : ∀ a, F a ≤ 1) (p : Prog Q R α) {s : L} {n n' : ℕ} (hs : Good s) (c : p.Calls o n) (c' : p.Calls o' n') :
    mean μ (fun w => ind (K s w) * mean (fixed (ans w) p) F) ≤ mean μ (fun w => ind (K s w)) *
      (mean (lawWith sim p s) (fun r => if bad r.2 then 1 else F r.1) + (n * ε + n' * ε')) := by
  induction p generalizing s n n' with
  | ret a =>
    simp only [fixed, lawWith, mean_pure, mean_mul_const]
    gcongr
    refine le_trans ?_ le_self_add
    split_ifs
    exacts [hF a, le_rfl]
  | draw p k ih =>
    simp only [fixed, lawWith, mean_bind]
    rw [← mean_add_const p, ← mean_mul p]
    refine le_trans (le_of_eq ?_) (mean_mono p fun b _ => ih b hs (c b) (c' b))
    rw [mean_comm]
    simp only [mean_mul]
  | ask x k ih =>
    have left : ((n - (o x).toNat : ℕ) * ε + (n' - (o' x).toNat : ℕ) * ε') + ((o x).toNat * ε + (o' x).toNat * ε') =
        n * ε + n' * ε' := by
      rw [add_add_add_comm, ← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, Nat.sub_add_cancel c.1, Nat.sub_add_cancel c'.1]
    simp only [fixed, lawWith, mean_bind]
    rcases step x s hs with h | ⟨note, h, next, good⟩ | ⟨r, s', e, same, good, rare⟩
    · rw [← mean_mul_const]
      refine mean_mono _ fun w _ => ?_
      gcongr
      refine (mean_le_one _ hF).trans (le_trans (le_mean _ fun r hr => le_mean _ fun y hy => ?_) le_self_add)
      rw [if_pos (lawWith_inv stay _ (h r hr) y hy)]
    · rw [← mean_add_const (sim x s), ← h, mean_fibres μ (ans · x) fun y w => ind (K s w) * mean (fixed (ans w) (k y)) F,
        mean_fibres μ (ans · x) fun y w => ind (K s w) *
          (mean (lawWith sim (k y) (note y)) (fun r => if bad r.2 then 1 else F r.1) + (n * ε + n' * ε'))]
      refine ENNReal.tsum_le_tsum fun y => ?_
      simp only [← mul_assoc, ← ind_and, and_comm (b := K s _), ← next, mean_mul_const]
      refine (ih y (good y) (c.2 y) (c'.2 y)).trans ?_
      gcongr _ * (_ + ?_)
      exact left ▸ le_self_add
    · rw [e, mean_pure, ← left, ← add_assoc, mul_add]
      have := ih r good (c.2 r) (c'.2 r)
      simp only [same] at this
      refine le_trans ?_ (add_le_add this rare)
      rw [← mean_add]
      refine mean_mono _ fun w _ => ?_
      by_cases a : ans w x = r
      · rw [a]; exact le_self_add
      · by_cases b : K s w
        · rw [ind_pos (And.intro b a), ind_pos b, one_mul]
          exact (mean_le_one _ hF).trans le_add_self
        · simp [ind_neg b]
end ExactSeeds.SlotRuns.Proof.Box
