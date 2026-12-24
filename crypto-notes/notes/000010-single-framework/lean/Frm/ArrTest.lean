import Frm.ArrDef
namespace Frm.Arr

/-- **The definition of a valid configuration**, clause by clause. -/
structure Arr.Defined (a : Arr) : Prop where
  numbers : a.f ≤ a.deg ∧ a.deg < a.T ∧ a.T ≤ a.m ∧ a.m ≤ a.N ∧ a.e ≤ a.N
  cases :
    ((a.form = .echo ∨ a.form = .late) ∧
      ((a.eng = .tags ∧ a.deg + a.f + 1 ≤ a.T) ∨ ∃ lam q, a.eng = .macs lam q ∧ 0 < lam ∧ a.cls.vectorSpace = true)) ∨
    (∃ v, a.form = .quorum v ∧ a.eng = .quorumTags ∧ a.deg + a.f + 1 ≤ v ∧ v ≤ a.T) ∨
    (a.form = .sum ∧ a.eng = .pads ∧ a.cls.once = true ∧ a.cls.depthOne = true ∧ a.cls.finiteValues = true) ∨
    (a.form = .gated ∧ a.eng = .covers ∧ a.cls.once = true ∧ a.cls.finiteValues = true ∧ a.cls.masked = true ∧ 2 * a.deg + 1 ≤ a.T)
  late : a.cls.once = true → a.form = .late → a.m + a.f + a.e < 2 * a.T
  quorum : a.cls.once = true → ∀ v, a.form = .quorum v → a.m + a.f + a.e < 2 * v
  resets : a.form = .echo ∨ a.form = .sum ∨ a.form = .gated → a.e = 0
/-- **The test decides the definition.** The flag output adds that the variant has quorums of v with v + f ≤ T. -/
theorem valid_iff (a : Arr) : a.valid = true ↔ a.Defined ∧ (a.output = true → ∃ v, a.form = .quorum v ∧ v + a.f ≤ a.T) := by
  have : a.Defined ↔ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  rw [valid_split, this]
  obtain ⟨⟨o, d1, mk, vs, fv, so⟩, form, eng, N, T, g, f, e, m, out⟩ := a
  cases form <;> cases eng <;> simp [Arr.Secure, Arr.Rest, Arr.Opens, Arr.Count] <;> grind
theorem Arr.defined {a : Arr} (h : a.valid = true) : a.Defined := ((valid_iff a).1 h).1

variable {a : Arr} (hv : a.valid = true)
include hv in
/-- **With all signers but one corrupt, a one-time slot has a fixed set and no party can be reset.** -/
theorem late_forced (ho : a.cls.once = true) (hl : a.form = .late) (hf : a.f + 1 = a.T) : a.m = a.T ∧ a.e = 0 := by
  have := (Arr.defined hv).numbers; have := (Arr.defined hv).late ho hl; omega

variable (c : Cls) {N T f e m lam q : Nat}
/-- **Late signer sets and resets over MAC openings** of degree f. -/
theorem late_macs_valid (hc : c.vectorSpace = true) (hl : 0 < lam) : Arr.valid ⟨c, .late, .macs lam q, N, T, f, f, e, m, false⟩ = true ↔
    f < T ∧ T ≤ m ∧ m ≤ N ∧ e ≤ N ∧ (c.once = true → m + f + e < 2 * T) := by
  simp [valid_split, Arr.Secure, Arr.Rest, Arr.Opens, Arr.Count, hc]; grind
/-- **Late signer sets and resets over Shamir openings** of degree f. -/
theorem late_tags_valid : Arr.valid ⟨c, .late, .tags, N, T, f, f, e, m, false⟩ = true ↔
    2 * f + 1 ≤ T ∧ T ≤ m ∧ m ≤ N ∧ e ≤ N ∧ (c.once = true → m + f + e < 2 * T) := by
  simp [valid_split, Arr.Secure, Arr.Rest, Arr.Opens, Arr.Count]; grind
/-- **One sum with all signers but one corrupt.** -/
theorem sum_valid : Arr.valid ⟨c, .sum, .pads, N, f + 1, f, f, e, m, false⟩ = true ↔
    c.once = true ∧ c.depthOne = true ∧ c.finiteValues = true ∧ e = 0 ∧ f < m ∧ m ≤ N := by
  simp [valid_split, Arr.Secure, Arr.Rest]; grind
/-- **The three examples with five parties and sets of three.** -/
theorem examples_valid :
    (c.once = true → ∀ e, Arr.valid ⟨c, .late, .tags, 5, 3, 1, 1, e, 4, false⟩ = true ↔ e = 0) ∧
    (c.once = true → c.depthOne = true → c.finiteValues = true → Arr.valid ⟨c, .sum, .pads, 5, 3, 2, 2, 0, 3, false⟩ = true) ∧
    (c.once = false → c.vectorSpace = true → 0 < lam → 3 ≤ m → m ≤ 5 →
      Arr.valid ⟨c, .late, .macs lam q, 5, 3, 2, 2, 5, m, false⟩ = true) :=
  ⟨fun o e => by rw [late_tags_valid]; simp only [o]; grind, fun o d v => (sum_valid c).2 ⟨o, d, v, rfl, by decide, by decide⟩,
    fun o v l h h' => (late_macs_valid c v l).2 ⟨by decide, h, h', by decide, by simp [o]⟩⟩

end Frm.Arr
