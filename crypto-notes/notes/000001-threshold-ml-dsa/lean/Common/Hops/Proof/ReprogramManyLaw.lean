import Common.OracleGames.Statement.ReprogramMany
import Common.OracleGames.Proof.ReprogramTop
/-! # The game ReprogramMany: the bound for programs that count their calls

A set forgets the values of its drawn points in world true. The two worlds differ only when a drawn point already has a
value, which needs a point that an earlier call named. -/
noncomputable section
namespace Common.ReprogramMany
open Classical Function
open scoped ENNReal
variable {X S Y α : Type} [Fintype Y] [Nonempty Y]

/-- The mean, in world false, of the sum over the calls of set of the largest chance that one point is drawn. -/
def masses : Player X S Y α → (X → Option Y) → ℝ≥0∞
  | .ret _, _ => 0
  | .draw p k, T => ∑' b, p b * masses (k b) T
  | .ask (.ask x) k, T => match T x with
    | some y => masses (k y) T
    | none => ∑' y, unif Y y * masses (k y) (update T x (some y))
  | .ask (.set p) k, T => (⨆ x, (p.map fun z => x ∈ z.1) True) + ∑' z, p z * masses (k z) T
/-- The table after a set in world true. -/
def forget (l : List X) (T : X → Option Y) : X → Option Y := fun x => if x ∈ l then none else T x
theorem law_forget (new : Bool) (p : PMF (List X × S)) (k : List X × S → Player X S Y α) (T : X → Option Y) :
    law new (.ask (.set p) k) T = p.bind fun z => law new (k z) (if new then forget z.1 T else T) := by
  cases new <;> simp [law] <;> rfl

/-- The chance that a drawn list meets s is at most the size of s times the largest mass. -/
theorem hit_le (p : PMF (List X × S)) (s : Finset X) :
    ∑' z, p z * (if ∃ x ∈ z.1, x ∈ s then 1 else 0) ≤ s.card * ⨆ x, (p.map fun z => x ∈ z.1) True := by
  have le (z : List X × S) : p z * (if ∃ x ∈ z.1, x ∈ s then 1 else 0) ≤ ∑ x ∈ s, p z * (if x ∈ z.1 then 1 else 0) := by
    by_cases h : ∃ x ∈ z.1, x ∈ s
    · obtain ⟨x, hx, hs⟩ := h
      rw [if_pos ⟨x, hx, hs⟩, mul_one]
      exact le_trans (by rw [if_pos hx, mul_one]) (Finset.single_le_sum (f := fun x => p z * (if x ∈ z.1 then 1 else 0))
        (fun _ _ => zero_le) hs)
    · rw [if_neg h, mul_zero]; exact zero_le
  refine (ENNReal.tsum_le_tsum le).trans ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => le_trans (le_of_eq ?_) (le_iSup (fun x => (p.map fun z => x ∈ z.1) True) x)
  rw [PMF.map_apply]
  refine tsum_congr fun z => ?_
  by_cases h : x ∈ z.1
  · simp [h]
  · simp [h]

/-- Forgetting moves a chance only if the list meets the points that have values. -/
theorem forget_near (D : Player X S Y α) (a : α) {T : X → Option Y} {s : Finset X} (hT : ∀ x, x ∉ s → T x = none) (l : List X) :
    law true D (forget l T) a ≤ law true D T a + (if ∃ x ∈ l, x ∈ s then 1 else 0) ∧
    law true D T a ≤ law true D (forget l T) a + (if ∃ x ∈ l, x ∈ s then 1 else 0) := by
  by_cases h : ∃ x ∈ l, x ∈ s
  · simp only [h, if_true]
    exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
  · have e : forget l T = T := funext fun x => by
      unfold forget
      split_ifs with hx
      · exact (hT x fun hs => h ⟨x, hx, hs⟩).symm
      · rfl
    simp only [h, if_false, e, add_zero, le_refl, and_self]

theorem near (D : Player X S Y α) (a : α) : ∀ (T : X → Option Y) (s : Finset X) (n N : ℕ),
    (∀ x, x ∉ s → T x = none) → Law.Calls (· matches .ask _) D n → s.card + n ≤ N →
    law false D T a ≤ law true D T a + N * masses D T ∧ law true D T a ≤ law false D T a + N * masses D T := by
  induction D with
  | ret b => intro T s n N _ _ _; exact ⟨le_self_add, le_self_add⟩
  | draw p k ih =>
    intro T s n N hT hc hN
    simp only [law, masses, PMF.bind_apply]
    exact ⟨Reprogram.mean_le p _ fun b hb => (ih b T s n N hT (hc b hb) hN).1,
      Reprogram.mean_le p _ fun b hb => (ih b T s n N hT (hc b hb) hN).2⟩
  | ask x k ih =>
    intro T s n N hT hc hN
    cases x with
    | ask x =>
      obtain ⟨h1, hc⟩ : 1 ≤ n ∧ ∀ r, Law.Calls (· matches .ask _) (k r) (n - 1) := hc
      cases h : T x with
      | some y =>
        simp only [law, masses, h]
        exact ih y T s (n - 1) N hT (hc y) (by omega)
      | none =>
        simp only [law, masses, h, PMF.bind_apply]
        have step (y : Y) := ih y (update T x (some y)) (insert x s) (n - 1) N
          (fun x' hx' => by
            rw [Finset.mem_insert, not_or] at hx'
            rw [update_of_ne hx'.1, hT x' hx'.2]) (hc y)
          (by have := Finset.card_insert_le x s; omega)
        exact ⟨Reprogram.mean_le _ _ fun y _ => (step y).1, Reprogram.mean_le _ _ fun y _ => (step y).2⟩
    | set p =>
      obtain ⟨-, hc⟩ : 0 ≤ n ∧ ∀ r, Law.Calls (· matches .ask _) (k r) (n - 0) := hc
      rw [law_forget, law_forget]
      simp only [masses, PMF.bind_apply, if_true, Bool.false_eq_true, if_false]
      have hs : ∑' z, p z * (if ∃ x ∈ z.1, x ∈ s then 1 else 0) ≤ N * ⨆ x, (p.map fun z => x ∈ z.1) True :=
        (hit_le p s).trans (by gcongr; omega)
      have join {a b m : List X × S → ℝ≥0∞} (h : ∀ z, a z ≤ b z + (if ∃ x ∈ z.1, x ∈ s then 1 else 0) + N * m z) :
          ∑' z, p z * a z ≤ ∑' z, p z * b z + N * ((⨆ x, (p.map fun z => x ∈ z.1) True) + ∑' z, p z * m z) := by
        refine (Reprogram.mean_le p _ fun z _ => h z).trans ?_
        simp only [mul_add, ENNReal.tsum_add, ← add_assoc]
        gcongr
      constructor
      · refine join fun z => (ih z T s n N hT (hc z) hN).1.trans ?_
        gcongr
        exact (forget_near (k z) a hT z.1).2
      · refine join fun z => (forget_near (k z) a hT z.1).1.trans ?_
        rw [add_right_comm]
        gcongr
        exact (ih z T s n N hT (hc z) hN).2

theorem masses_le (D : Player X S Y α) (ε : ℝ≥0∞) : ∀ (m : ℕ) (T : X → Option Y), Sets ε D m → masses D T ≤ m * ε := by
  induction D with
  | ret a => intro m T _; exact zero_le
  | draw p k ih => intro m T h; exact Reprogram.mean_le_const p fun b hb => ih b m T (h b hb)
  | ask x k ih =>
    intro m T h
    cases x with
    | ask x =>
      cases e : T x with
      | some y => simp only [masses, e]; exact ih y m T (h y)
      | none => simp only [masses, e]; exact Reprogram.mean_le_const _ fun y _ => ih y m _ (h y)
    | set p =>
      obtain ⟨h0, h1, h2⟩ := h
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [masses]
      calc _ ≤ ε + m * ε := add_le_add (iSup_le h1) (Reprogram.mean_le_const p fun z hz => ih z m T (h2 z hz))
        _ = _ := by push_cast; ring

/-- The gap for a program with n calls and m sets of mass at most ε. -/
theorem gap_le (D : Player X S Y Bool) (n m : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hc : Law.Calls (· matches .ask _) D n)
    (hs : Sets (.ofReal ε) D m) : |chance false D - chance true D| ≤ n * m * ε := by
  have h := near D true (fun _ => none) ∅ n n (fun _ _ => rfl) hc (by simp)
  have b := (Reprogram.ofReal_abs_le (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) h.1 h.2).trans
    (mul_le_mul' le_rfl (masses_le D _ m _ hs))
  have e : (n : ℝ≥0∞) * (m * .ofReal ε) = .ofReal (n * m * ε) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
    ring
  rw [e] at b
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 b
end Common.ReprogramMany
