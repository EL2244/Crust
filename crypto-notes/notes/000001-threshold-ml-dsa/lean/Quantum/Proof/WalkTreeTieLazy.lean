import Quantum.Proof.WalkTreeDefs
import Quantum.Proof.BaseMean
import Common.Prog
/-! # The host that draws values as they are read, against one uniform function on the cells -/
noncomputable section
open Classical Finset
namespace Common.Walk.Tie
open Quantum Compressed
open scoped ENNReal
variable {X V A α β : Type} {Y : X → Type} {S : Regs}

/-- The entries after the call c with the answer y. -/
def noted (c : Bit X) (y : Y c.1.point) (D : Set ((x : X) × Y x)) : Set ((x : X) × Y x) :=
  if c.1 matches .look _ then insert ⟨c.1.point, y⟩ D else D
/-- The host on the fixed values g, whose state holds the entries of look. -/
def still (g : (x : X) → Y x) (c : Bit X) (D : Set ((x : X) × Y x)) : PMF (Bit.Reply Y c × Set ((x : X) × Y x)) :=
  PMF.pure (g c.1.point, noted c (g c.1.point) D)
/-- The values that the table T and the function u give. Outside F and T the value is any value of the law. -/
def full (μ : (x : X) → PMF (Y x)) (F : Finset X) (m : (x : X) → V → Y x) (T : (x : X) → Option (Y x)) (u : F → V) (x : X) :
    Y x := (T x).getD (if hx : x ∈ F then m x (u ⟨x, hx⟩) else (μ x).support_nonempty.some)

theorem tsum_map_mul (p : PMF β) (f : β → α) (φ : α → ℝ≥0∞) : ∑' a, p.map f a * φ a = ∑' b, p b * φ (f b) := by
  rw [PMF.map, tsum_bind_mul']
  exact tsum_congr fun b => congrArg _ (tsum_pure_mul' _ φ)
theorem mean_still (g : (x : X) → Y x) (c : Bit X) (k : Bit.Reply Y c → Prog (Bit X) (Bit.Reply Y) α) (D φ) :
    Quantum.mean (still g) (.ask c k) D φ = Quantum.mean (still g) (k (g c.1.point)) (noted c (g c.1.point) D) φ := by
  rw [mean_ask, still]
  exact tsum_pure_mul' _ fun r : Bit.Reply Y c × Set ((x : X) × Y x) => Quantum.mean (still g) (k r.1) r.2 φ
theorem mean_seen (μ : (x : X) → PMF (Y x)) (c : Bit X) (k : Bit.Reply Y c → Prog (Bit X) (Bit.Reply Y) α) (T D φ)
    {p : PMF (Y c.1.point)} (e : (T c.1.point).elim (μ c.1.point) PMF.pure = p) : Quantum.mean (seen μ) (.ask c k) (T, D) φ =
    ∑' y, p y * Quantum.mean (seen μ) (k y) (Function.update T c.1.point (some y), noted c y D) φ := by
  rw [mean_ask, seen, tsum_map_mul, ← e]; rfl
/-- A sum over a value and a function that ignores the cell j. -/
theorem sum_swap_cell {C : Type} [DecidableEq C] [Fintype V] [Fintype (C → V)] (j : C) (N : V → (C → V) → ℝ≥0∞)
    (hN : ∀ v u w, N v (Function.update u j w) = N v u) :
    ∑ v, ∑ u, N v u = Fintype.card V * ∑ u, N (u j) u := by
  have inv : Function.Involutive fun y : V × (C → V) => (y.2 j, Function.update y.2 j y.1) := fun y => by simp
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp inv.toPerm, Fintype.sum_prod_type]
  simp [Function.Involutive.coe_toPerm, hN]

variable [Fintype V] [Nonempty V] {μ : (x : X) → PMF (Y x)} {F : Finset X} {m : (x : X) → V → Y x}
theorem mem_support (hm : ∀ x ∈ F, (unif V).map (m x) = μ x) {x} (hx : x ∈ F) (v : V) : m x v ∈ (μ x).support := by
  rw [← hm x hx, PMF.mem_support_map_iff]
  exact ⟨v, PMF.mem_support_uniformOfFintype v, rfl⟩
theorem lazy_whole [Fintype (F → V)] (hm : ∀ x ∈ F, (unif V).map (m x) = μ x) {G : Finset (Bit X)} (hG : ∀ c ∈ G, c.1.point ∈ F)
    (φ : α × Set ((x : X) × Y x) → ℝ≥0∞) (p : Prog (Bit X) (Bit.Reply Y) α)
    (hp : Quantum.Within (fun c => (μ c.1.point).support) G p) (T : (x : X) → Option (Y x))
    (hT : ∀ x y, T x = some y → y ∈ (μ x).support) (D) :
    Fintype.card (F → V) * Quantum.mean (seen μ) p (T, D) (fun y => φ (y.1, y.2.2)) = ∑ u, Quantum.mean (still (full μ F m T u)) p D φ := by
  induction p generalizing T D with
  | ret a => simp
  | draw p k ih =>
    simp only [mean_draw]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ p.support
    · rw [← mul_sum, ← ih b (hp.2 b hb) T hT D, mul_left_comm]
    · simp [(PMF.apply_eq_zero_iff p b).2 hb]
  | ask c k ih =>
    have hx := hG c hp.1
    simp only [mean_still]
    cases e : T c.1.point with
    | some y =>
      have e' : Function.update T c.1.point (some y) = T := by rw [← e, Function.update_eq_self]
      have f (u : F → V) : full μ F m T u c.1.point = y := by simp [full, e]
      rw [mean_seen μ c k T D _ (p := .pure y) (by rw [e]; rfl), tsum_pure_mul', e']
      simp only [f]
      exact ih y (hp.2 y (hT _ _ e)) T hT _
    | none =>
      have f (u : F → V) : full μ F m T u c.1.point = m _ (u ⟨_, hx⟩) := by simp [full, e, hx]
      have g (u : F → V) : full μ F m T u = full μ F m (Function.update T c.1.point (some (m _ (u ⟨_, hx⟩)))) u := by
        funext x
        by_cases h : x = c.1.point
        · subst h; rw [f]; simp [full]
        · simp [full, Function.update_of_ne h]
      have key := sum_swap_cell (⟨_, hx⟩ : F) (fun v u => Quantum.mean (still (full μ F m (Function.update T c.1.point (some (m _ v))) u))
        (k (m _ v)) (noted c (m _ v) D) φ) fun v u w => by
          congr 2
          funext x
          by_cases h : x = c.1.point
          · subst h; simp [full]
          · have (hx' : x ∈ F) : Function.update u ⟨_, hx⟩ w ⟨x, hx'⟩ = u ⟨x, hx'⟩ :=
              Function.update_of_ne (fun e => h (congrArg Subtype.val e)) _ _
            simp only [full, Function.update_of_ne h]
            congr 1
            split_ifs with hx'
            exacts [by rw [this], rfl]
      have hc : (Fintype.card V : ℝ≥0∞) ≠ 0 := by simp
      rw [mean_seen μ c k T D _ (p := (unif V).map (m _)) (by rw [e, hm _ hx]; rfl), tsum_map_mul, tsum_fintype, mul_sum]
      simp only [PMF.uniformOfFintype_apply]
      calc _ = ∑ v, (Fintype.card V : ℝ≥0∞)⁻¹ * ∑ u, Quantum.mean (still (full μ F m (Function.update T c.1.point (some (m _ v))) u))
            (k (m _ v)) (noted c (m _ v) D) φ := by
            refine sum_congr rfl fun v _ => ?_
            rw [mul_left_comm, ← ih _ (hp.2 _ (mem_support hm hx v)) _ (fun x y h => ?_) _]
            by_cases h' : x = c.1.point
            · subst h'; rw [Function.update_self] at h; cases h; exact mem_support hm hx v
            · rw [Function.update_of_ne h'] at h; exact hT x y h
        _ = _ := by
            rw [← mul_sum, key, ← mul_assoc, ENNReal.inv_mul_cancel hc (by simp), one_mul]
            exact sum_congr rfl fun u _ => by rw [f, ← g]

variable {Q : Type} {R : Q → Type} {L : (x : Q) → Set (R x)} {G : Finset Q}
theorem within_bind {p : Prog Q R β} {f : β → Prog Q R α} (hp : Quantum.Within L G p)
    (hf : ∀ b, Quantum.Within L G (f b)) : Quantum.Within L G (p >>= f) := by
  induction p with
  | ret b => exact hf b
  | draw q k ih => exact ⟨hp.1, fun b hb => ih b (hp.2 b hb)⟩
  | ask x k ih => exact ⟨hp.1, fun r hr => ih r (hp.2 r hr)⟩
theorem within_each : ∀ (n : ℕ) (f : Fin n → Prog Q R β), (∀ i, Quantum.Within L G (f i)) → Quantum.Within L G (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => within_bind (h 0) fun _ => within_bind (within_each n _ fun i => h i.succ) fun _ => trivial
theorem within_shadow {t : Tree S Q R α} (h : t.Within L G) (ψ) : Quantum.Within L G (t.shadow ψ) := by
  induction t generalizing ψ with
  | ret a => trivial
  | draw p k ih => exact ⟨h.1, fun b hb => ih b (h.2 b hb) ψ⟩
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr) ψ⟩
  | act n op k ih => exact ⟨Set.toFinite _, fun o _ => ih o (h o) _⟩
  | layer l f k ih =>
    exact within_bind (within_bind (within_each _ _ fun _ => h.1 _) fun _ => trivial) fun _ => ih h.2 _
end Common.Walk.Tie
