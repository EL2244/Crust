import OnLists.DsaEq
/-! Facts on the rounding functions of FIPS 204. -/
namespace Rounding
export OnLists (modpm norm power2Round decompose highBits lowBits makeHint useHint norm_eq power2Round_eq highBits_eq lowBits_eq makeHint_eq)

scoped notation "q" => (8380417 : Int)

def ValidGamma2 (γ : Int) : Prop := γ = (q - 1) / 88 ∨ γ = (q - 1) / 32

theorem ValidGamma2.cases {γ : Int} (h : ValidGamma2 γ) : γ = 95232 ∨ γ = 261888 := by
  unfold ValidGamma2 at h; omega

theorem modpm_q_spec (r : Int) :
    -4190208 ≤ modpm r q ∧ modpm r q ≤ 4190208 ∧ (modpm r q - r) % q = 0 := by
  unfold modpm; split <;> omega

theorem power2Round_spec (r : Int) :
    (power2Round r).1 * 2 ^ 13 + (power2Round r).2 = r % q ∧
    -2 ^ 12 < (power2Round r).2 ∧ (power2Round r).2 ≤ 2 ^ 12 ∧
    0 ≤ (power2Round r).1 ∧ (power2Round r).1 < 2 ^ 10 := by
  simp only [power2Round_eq, modpm]; split <;> omega

theorem decompose_cases {γ : Int} (hγ : ValidGamma2 γ) (r : Int) :
    (q - γ ≤ r % q ∧ highBits γ r = 0 ∧ lowBits γ r = r % q - q) ∨
    (r % q < q - γ ∧ highBits γ r * (2 * γ) + lowBits γ r = r % q ∧
      -γ < lowBits γ r ∧ lowBits γ r ≤ γ) := by
  have h0 : 0 ≤ r % q := by omega
  have h1 : r % q < q := by omega
  simp only [highBits_eq hγ.cases, lowBits_eq hγ.cases, decompose, modpm]
  generalize r % q = x at *
  rcases hγ.cases with rfl | rfl <;> split <;> split <;> simp only [true_and] <;> omega

theorem decompose_spec {γ : Int} (hγ : ValidGamma2 γ) (r : Int) :
    (highBits γ r * (2 * γ) + lowBits γ r - r) % q = 0 ∧
    -γ ≤ lowBits γ r ∧ lowBits γ r ≤ γ ∧
    0 ≤ highBits γ r ∧ highBits γ r < (q - 1) / (2 * γ) := by
  have := decompose_cases hγ r
  rcases hγ.cases with rfl | rfl <;> omega

theorem high_eq (r : Int) : highBits 261888 r = (decompose 261888 r).1 ∧ highBits 95232 r = (decompose 95232 r).1 :=
  ⟨highBits_eq (.inr rfl) r, highBits_eq (.inl rfl) r⟩
theorem low_eq (r : Int) : lowBits 261888 r = (decompose 261888 r).2 ∧ lowBits 95232 r = (decompose 95232 r).2 :=
  ⟨lowBits_eq (.inr rfl) r, lowBits_eq (.inl rfl) r⟩

theorem highBits_congr (γ : Int) {r s : Int} (h : r % q = s % q) :
    highBits γ r = highBits γ s := by
  have e : Standards.mod r 8380417 = Standards.mod s 8380417 := Fin.ext (congrArg Int.toNat h)
  simp only [highBits, lowBits, e]

theorem lowBits_congr (γ : Int) {r s : Int} (h : r % q = s % q) :
    lowBits γ r = lowBits γ s := by
  have e : Standards.mod r 8380417 = Standards.mod s 8380417 := Fin.ext (congrArg Int.toNat h)
  simp only [highBits, lowBits, e]

theorem useHint_cases {γ : Int} (hγ : ValidGamma2 γ) (h : Bool) (r : Int) :
    (h = false ∧ useHint γ h r = highBits γ r) ∨
    (h = true ∧ 0 < lowBits γ r ∧ useHint γ h r = (highBits γ r + 1) % ((q - 1) / (2 * γ))) ∨
    (h = true ∧ lowBits γ r ≤ 0 ∧ useHint γ h r = (highBits γ r - 1) % ((q - 1) / (2 * γ))) := by
  cases h
  · simp [OnLists.useHint_eq hγ.cases]
  · by_cases c : 0 < lowBits γ r
    · simp [OnLists.useHint_eq hγ.cases, c]
    · have : lowBits γ r ≤ 0 := by omega
      simp [OnLists.useHint_eq hγ.cases, c, this]

local macro "lit_omega" : tactic =>
  `(tactic| ((try simp only [Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceAdd] at *); omega))

theorem useHint_makeHint {γ : Int} (hγ : ValidGamma2 γ) (z r : Int) (hz : (norm z : Int) ≤ γ) :
    useHint γ (makeHint γ z r) r = highBits γ (r + z) := by
  have a := decompose_cases hγ r
  have b := decompose_cases hγ (r + z)
  have hs : (r + z) % q = (r % q + modpm z q) % q := by have := modpm_q_spec z; omega
  have h0 : 0 ≤ r % q := by omega
  have h1 : r % q < q := by omega
  have u := useHint_cases hγ (makeHint γ z r) r
  generalize useHint γ (makeHint γ z r) r = v at *
  simp only [makeHint_eq, norm_eq, bne_iff_ne, ne_eq, bne_eq_false_iff_eq] at u hz
  rw [hs] at b
  generalize highBits γ r = r1 at *
  generalize lowBits γ r = r0 at *
  generalize highBits γ (r + z) = v1 at *
  generalize lowBits γ (r + z) = v0 at *
  generalize r % q = x at *
  generalize modpm z q = w at *
  clear hs
  rcases hγ.cases with rfl | rfl <;> clear hγ <;> lit_omega

theorem useHint_close {γ : Int} (hγ : ValidGamma2 γ) (h : Bool) (r : Int) :
    (norm (r - useHint γ h r * (2 * γ)) : Int) ≤ 2 * γ + 1 := by
  have a := decompose_cases hγ r
  have u := useHint_cases hγ h r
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
  have u := useHint_cases hγ h r
  rcases hγ.cases with rfl | rfl <;> clear hγ <;>
    rcases u with ⟨-, u⟩ | ⟨-, u⟩ | ⟨-, u⟩ <;> lit_omega

theorem highBits_stable {γ : Int} (hγ : ValidGamma2 γ) (β r s : Int)
    (hs : (norm s : Int) ≤ β) (hr : ((lowBits γ r).natAbs : Int) < γ - β) :
    highBits γ r = highBits γ (r + s) := by
  have a := decompose_cases hγ r
  have b := decompose_cases hγ (r + s)
  have e : (r + s) % q = (r % q + modpm s q) % q := by have := modpm_q_spec s; omega
  have h0 : 0 ≤ r % q := by omega
  have h1 : r % q < q := by omega
  simp only [norm_eq] at hs
  rw [e] at b
  generalize highBits γ r = r1 at *
  generalize lowBits γ r = r0 at *
  generalize highBits γ (r + s) = v1 at *
  generalize lowBits γ (r + s) = v0 at *
  generalize r % q = x at *
  generalize modpm s q = w at *
  clear e
  have hγ' := hγ.cases
  have e : (x + w) % q = x + w ∨ (x + w) % q = x + w - q ∨ (x + w) % q = x + w + q := by omega
  have hy : 0 ≤ (x + w) % q ∧ (x + w) % q < q := by omega
  generalize (x + w) % q = y at *
  rcases hγ' with rfl | rfl <;> rcases e with rfl | rfl | rfl <;> omega

end Rounding
