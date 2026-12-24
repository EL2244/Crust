import OnLists.DsaEq
namespace MLDSA

scoped notation "q" => (8380417 : Int)

def ValidGamma2 (γ : Int) : Prop := γ = (q - 1) / 88 ∨ γ = (q - 1) / 32

export OnLists (modpm norm power2Round highBits lowBits useHint norm_eq)

theorem ValidGamma2.cases {γ : Int} (h : ValidGamma2 γ) : γ = 95232 ∨ γ = 261888 := by
  unfold ValidGamma2 at h; omega

theorem modpm_q_spec (r : Int) :
    -4190208 ≤ modpm r q ∧ modpm r q ≤ 4190208 ∧ (modpm r q - r) % q = 0 := by
  unfold modpm; split <;> omega

theorem power2Round_spec (r : Int) :
    (power2Round r).1 * 2 ^ 13 + (power2Round r).2 = r % q ∧
    -2 ^ 12 < (power2Round r).2 ∧ (power2Round r).2 ≤ 2 ^ 12 ∧
    0 ≤ (power2Round r).1 ∧ (power2Round r).1 < 2 ^ 10 := by
  simp only [OnLists.power2Round_eq, modpm]; split <;> omega

theorem decompose_cases {γ : Int} (hγ : ValidGamma2 γ) (r : Int) :
    (q - γ ≤ r % q ∧ highBits γ r = 0 ∧ lowBits γ r = r % q - q) ∨
    (r % q < q - γ ∧ highBits γ r * (2 * γ) + lowBits γ r = r % q ∧
      -γ < lowBits γ r ∧ lowBits γ r ≤ γ) := by
  have h0 : 0 ≤ r % q := by omega
  have h1 : r % q < q := by omega
  simp only [OnLists.highBits_eq hγ.cases, OnLists.lowBits_eq hγ.cases, OnLists.decompose, modpm]
  generalize r % q = x at *
  rcases hγ.cases with rfl | rfl <;> split <;> split <;> simp only [true_and] <;> omega

theorem decompose_spec {γ : Int} (hγ : ValidGamma2 γ) (r : Int) :
    (highBits γ r * (2 * γ) + lowBits γ r - r) % q = 0 ∧
    -γ ≤ lowBits γ r ∧ lowBits γ r ≤ γ ∧
    0 ≤ highBits γ r ∧ highBits γ r < (q - 1) / (2 * γ) := by
  have := decompose_cases hγ r
  rcases hγ.cases with rfl | rfl <;> omega

theorem useHint_cases (γ : Int) (h : Bool) (r : Int)
    (hγ : ValidGamma2 γ := by first | assumption | exact .inl (by decide) | exact .inr (by decide)) :
    (h = false ∧ useHint γ h r = highBits γ r) ∨
    (h = true ∧ 0 < lowBits γ r ∧ useHint γ h r = (highBits γ r + 1) % ((q - 1) / (2 * γ))) ∨
    (h = true ∧ lowBits γ r ≤ 0 ∧ useHint γ h r = (highBits γ r - 1) % ((q - 1) / (2 * γ))) := by
  rw [OnLists.useHint_eq hγ.cases]
  cases h
  · simp
  · by_cases c : 0 < lowBits γ r
    · simp [c]
    · have : lowBits γ r ≤ 0 := by omega
      simp [c, this]

local macro "lit_omega" : tactic =>
  `(tactic| ((try simp only [Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceAdd] at *); omega))

theorem useHint_close {γ : Int} (hγ : ValidGamma2 γ) (h : Bool) (r : Int) :
    (norm (r - useHint γ h r * (2 * γ)) : Int) ≤ 2 * γ + 1 := by
  have a := decompose_cases hγ r
  have u := useHint_cases γ h r
  have sp := decompose_spec hγ r
  generalize useHint γ h r = v at *
  generalize highBits γ r = r1 at *
  generalize lowBits γ r = r0 at *
  simp only [norm_eq, modpm]
  have hr1 : 0 ≤ r1 ∧ r1 < (q - 1) / (2 * γ) := ⟨sp.2.2.2.1, sp.2.2.2.2⟩
  have hv : v = r1 ∨ (0 < r0 ∧ v = r1 + 1) ∨ (0 < r0 ∧ r1 = (q - 1) / (2 * γ) - 1 ∧ v = 0) ∨
      (r0 ≤ 0 ∧ v = r1 - 1) ∨ (r0 ≤ 0 ∧ r1 = 0 ∧ v = (q - 1) / (2 * γ) - 1) := by
    clear a sp
    rcases hγ.cases with rfl | rfl <;> clear hγ <;>
      rcases u with ⟨-, u⟩ | ⟨-, u⟩ | ⟨-, u⟩ <;> lit_omega
  clear u sp
  rcases hγ.cases with rfl | rfl <;> clear hγ <;>
    rcases hv with rfl | ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩ <;> split <;> lit_omega

theorem useHint_range {γ : Int} (hγ : ValidGamma2 γ) (h : Bool) (r : Int) :
    0 ≤ useHint γ h r ∧ useHint γ h r < (q - 1) / (2 * γ) := by
  have a := decompose_spec hγ r
  have u := useHint_cases γ h r
  rcases hγ.cases with rfl | rfl <;> clear hγ <;>
    rcases u with ⟨-, u⟩ | ⟨-, u⟩ | ⟨-, u⟩ <;> lit_omega

theorem useHint_inj {γ : Int} (hγ : ValidGamma2 γ) (h h' : Bool) (r : Int)
    (e : useHint γ h r = useHint γ h' r) : h = h' := by
  have a := decompose_spec hγ r
  have u := useHint_cases γ h r
  have u' := useHint_cases γ h' r
  cases h <;> cases h' <;> first
    | rfl
    | (exfalso
       simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, or_false, false_or] at u u'
       rcases hγ.cases with rfl | rfl <;> clear hγ <;> lit_omega)

end MLDSA
