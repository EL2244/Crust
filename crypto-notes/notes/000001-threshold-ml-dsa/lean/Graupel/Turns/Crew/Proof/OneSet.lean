import Graupel.Turns.Crew.Proof.WrapsPlan
/-! # Graupel by turns: with no collision, views fix the request -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Finset Function Common

theorem code_append {S S' : Finset Party} {μ μ' : Bytes} (h : code S ++ μ = code S' ++ μ') : S = S' ∧ μ = μ' := by
  obtain ⟨a, b⟩ := List.append_inj h (by simp only [code, List.length_ofFn])
  refine ⟨Finset.ext fun j => ?_, b⟩
  have := congrFun (List.ofFn_injective a) j
  by_cases u : j ∈ S <;> by_cases v : j ∈ S' <;> simp_all
theorem pair_cases {a b c : Party} (h : min a b = min c a) (h' : max a b = max c a) : b = c := by
  simp only [Fin.ext_iff, Fin.coe_min, Fin.coe_max] at h h' ⊢; omega
theorem oneSet : OneSet := fun E F Z C handle state u γ z ap e he e' he' => by
  have rid {e e' : Record} (he : e ∈ γ.opened) (he' : e' ∈ γ.opened) (h : e.first = e'.first) : e.rid = e'.rid := by
    obtain ⟨-, -, -, -, -, -, ⟨x, a, b⟩, -⟩ := z.records e he
    obtain ⟨-, -, -, -, -, -, ⟨x', a', b'⟩, -⟩ := z.records e' he'
    exact (HashInput.bodies.inj (ap _ b _ b' (a.symm.trans (h.trans a')))).1
  have high {e e' : Record} (he : e ∈ γ.opened) (he' : e' ∈ γ.opened) (h : F.hash e.high = F.hash e'.high) :
      e.first = e'.first ∧ e.rid = e'.rid ∧ e.attempts = e'.attempts ∧ e.signers = e'.signers ∧ e.μ = e'.μ := by
    obtain ⟨a, b, c⟩ := HashInput.request.inj (ap _ (z.records e he).2.2.2.2.2.1 _ (z.records e' he').2.2.2.2.2.1 h)
    exact ⟨a, rid he he' a, b, code_append c⟩
  refine ⟨high he he', fun h => ?_⟩
  obtain ⟨a, b, c⟩ := HashInput.request.inj (ap _ (z.records e he).2.2.2.2.1 _ (z.records e' he').2.2.2.2.1 h)
  refine ⟨a, rid he he' a, b, c, fun op m => ?_⟩
  have meet {e₁ : Record} (h₁ : e₁ ∈ γ.opened) (p : e₁.party = e'.party) (r : e₁.rid = e'.rid) (i : e₁.attempts = e'.attempts) :
      e₁ = e' := z.once _ h₁ _ he' p r (by rw [i, disjoint_self]; exact (z.records e' he').2.2.2.1.ne_empty)
  by_cases same : e.party = e'.party
  · rw [meet he same (rid he he' a) b]
  · obtain ⟨e₂, h₂, lo, hi, -, v⟩ := z.gates _ _ _ _ (op _ ⟨e'.party, (z.records e' he').1,
      .inl ⟨mem_erase.2 ⟨Ne.symm same, m⟩, rfl⟩⟩)
    obtain ⟨-, r₂, i₂, s₂, -⟩ := high he h₂ v
    rw [s₂, meet h₂ (pair_cases lo hi).symm (r₂.symm.trans (rid he he' a)) (i₂.symm.trans b)]
end Graupel.Turns.Crew
