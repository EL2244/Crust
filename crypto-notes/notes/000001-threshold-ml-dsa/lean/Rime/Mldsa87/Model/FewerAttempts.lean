import Rime.Mldsa87.Model.Rows
/-! # Rime at ML-DSA-87: fewer attempts

Under the option of fewer attempts a group runs K' attempts a session, for any K' with T < K' ≤ K, where K is the
number that its row lists. The claims on forgery in the masked form stand at each such row. -/
namespace Rime.Mldsa87.MaskedForm
variable {ρ ρ₀ : Row} {P : Row → Prop}
/-- The row with each number of attempts from T + 1 to its own K. -/
def Row.fewer (ρ : Row) : List Row := (List.range' (ρ.t + 1) (ρ.K - ρ.t)).map fun K => { ρ with K := K }
/-- The rows at which the claims stand: each listed row, with its own K or with fewer attempts. -/
def allowed : List Row := rows.flatMap Row.fewer
theorem Row.mem_fewer : ρ ∈ ρ₀.fewer ↔ ∃ K, ρ₀.t < K ∧ K ≤ ρ₀.K ∧ ρ = { ρ₀ with K := K } := by
  simp only [Row.fewer, List.mem_map, List.mem_range'_1]
  exact exists_congr fun K => ⟨fun h => ⟨by omega, by omega, h.2.symm⟩, fun h => ⟨by omega, h.2.2.symm⟩⟩
theorem mem_allowed : ρ ∈ allowed ↔ ∃ ρ₀ ∈ rows, ∃ K, ρ₀.t < K ∧ K ≤ ρ₀.K ∧ ρ = { ρ₀ with K := K } := by
  simp only [allowed, List.mem_flatMap, Row.mem_fewer]
theorem Row.self_fewer (h : ρ ∈ rows) : ρ ∈ ρ.fewer :=
  Row.mem_fewer.2 ⟨ρ.K, (by decide : ∀ ρ ∈ rows, ρ.t < ρ.K) ρ h, le_rfl, rfl⟩
theorem allowed_of_listed (h : ρ ∈ rows) : ρ ∈ allowed := List.mem_flatMap.2 ⟨ρ, h, Row.self_fewer h⟩
instance : Coe (ρ ∈ rows) (ρ ∈ allowed) := ⟨allowed_of_listed⟩
theorem lowered (h : ∀ ρ ∈ rows, ∀ K, ρ.t < K → K ≤ ρ.K → P { ρ with K := K }) : ∀ ρ ∈ allowed, P ρ := fun _ m =>
  let ⟨ρ₀, m₀, K, a, b, e⟩ := mem_allowed.1 m; e ▸ h ρ₀ m₀ K a b
theorem anyK (h : ∀ ρ ∈ rows, P ρ) (e : ∀ ρ K, P ρ → P { ρ with K := K }) : ∀ ρ ∈ allowed, P ρ :=
  lowered fun ρ m K _ _ => e ρ K (h ρ m)
theorem allowed_sizes : ∀ ρ ∈ allowed, (2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 8) ∧ ρ.t < ρ.K ∧ ρ.K ≤ 240 := lowered fun ρ m _ a b =>
  have := (by decide : ∀ ρ ∈ rows, (2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 8) ∧ ρ.K ≤ 240) ρ m; ⟨this.1, a, b.trans this.2⟩
end Rime.Mldsa87.MaskedForm
