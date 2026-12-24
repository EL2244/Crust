import Aggregate.Descent.Statement.Tuples
import Aggregate.Descent.Proof.Descent
/-! The relations on tuples meet the laws. -/
namespace Aggregate.Descent.Proof
open Classical Finset Parts
variable {ι κ : Type} {P : ℕ}

theorem mem_both {T : Parts ι} {y : T.Middle × T.Proof × T.Claim} {x π b} (h : Obj.middle x π b ∈ both y) : x = y.1 := by
  simp only [both, List.mem_cons, Obj.middle.injEq, List.not_mem_nil, or_false] at h
  exact h.elim (·.1) (·.1)
theorem both_mem {T : Parts ι} (y : T.Middle × T.Proof × T.Claim) (b : Bool) : Obj.middle y.1 y.2 b ∈ both y := by
  cases b <;> simp [both]

theorem tuples : Tuples ι κ P := fun T tests => by
  refine ⟨?_, ?_, ?_⟩
  · rintro r p _ w ⟨hp, -⟩ ⟨hv, hpub, hset, hcap⟩ hy ⟨x, π, b, rfl, hw⟩
    have key : x.pub = p.head.1 ∧ x.signers ⊆ p.head.2.1 := by
      cases p with
      | wrap x' b' y => exact nomatch List.mem_singleton.1 hy
      | join x' y₁ y₂ c =>
        have s₁ := fun r => congrArg Written.set (hp.2 r).1
        rcases List.mem_append.1 hy with h | h <;> obtain rfl := mem_both h
        · refine ⟨(hp.1 _ (by simp)).2.1, union_subset_union ?_ ?_⟩ <;> rw [s₁] <;> exact subset_union_left
        · refine ⟨(hp.1 _ (by simp)).2.1, ?_⟩
          simp only [Node.head, Middle.signers, s₁]
          cases c <;> intro i hi <;> simp only [mem_union, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] at hi ⊢ <;>
            tauto
      | outer pub set acc ys =>
        obtain ⟨y, hm, h⟩ := List.mem_flatMap.1 hy
        obtain rfl := mem_both h
        exact ⟨(hp y hm).1, (hp y hm).2.1⟩
    rcases hw with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      exact ⟨hv, key.1.trans hpub, (coe_subset.2 key.2).trans hset, hcap⟩
  · rintro w _ ⟨x, π, b, rfl, ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩ h <;> exact h.1
  · rintro r w _ ⟨hw, -⟩ ⟨-, -, -, hS, hI⟩ ⟨x, π, b, rfl, ⟨b', y, rfl⟩ | ⟨y₁, y₂, c, rfl⟩⟩ hb -
    · have hb : r.refutes (x.tuple b) := of_decide_eq_true hb
      cases b
      · exact ⟨.inner b' y, List.mem_singleton_self _, decide_eq_true (hw.2.1 ▸ hb), Nat.one_pos.trans_eq hw.1.symm⟩
      · rw [hw.2.2] at hb
        exact absurd (show Decodable _ ⟨∅, 0, 0, r.phase 0⟩ from r.phase.map_zero ▸ (join ι κ P r.trapdoor).1) hb
    · have hb : r.refutes (x.tuple b) := of_decide_eq_true hb
      obtain ⟨h1, h2, h3, h4⟩ := hw.2 b
      by_cases d₁ : r.refutes (y₁.1.tuple b)
      · exact ⟨_, List.mem_append_left _ (both_mem y₁ b), decide_eq_true d₁, (hw.1 _ (by simp)).1⟩
      · refine ⟨_, List.mem_append_right _ (both_mem y₂ (b ^^ c)), decide_eq_true fun d₂ => hb ?_, (hw.1 _ (by simp)).1⟩
        rw [h1]
        exact (join ι κ P r.trapdoor).2 _ _ _ ⟨h2, rfl, rfl, rfl, map_add ..⟩ (hS ▸ h3) (hI ▸ h4) (not_not.1 d₁) d₂

theorem eq_of_both {T : Parts ι} {y : T.Middle × T.Proof × T.Claim} {z} (h : z ∈ both y) : ∃ b, z = .middle y.1 y.2 b := by
  simp only [both, List.mem_cons, List.not_mem_nil, or_false] at h
  exact h.elim (⟨_, ·⟩) (⟨_, ·⟩)
theorem depthZero : DepthZero ι κ P := by
  rintro T tests ⟨r, w, z⟩ ⟨⟨hw, -⟩, -, -, hz, hl, hb⟩
  cases w with
  | wrap x b y =>
    obtain rfl := List.mem_singleton.1 hz
    exact ⟨x, b, y, rfl, rfl, of_decide_eq_true hb⟩
  | join x y₁ y₂ c =>
    rcases List.mem_append.1 hz with h | h <;> obtain ⟨b, rfl⟩ := eq_of_both h
    · exact absurd ((hw.1 y₁.1 (by simp)).2.2.trans hl) (by decide)
    · exact absurd ((hw.1 y₂.1 (by simp)).2.2.trans hl) (by decide)
  | outer pub set acc ys =>
    obtain ⟨y, hm, h⟩ := List.mem_flatMap.1 hz
    obtain ⟨b, rfl⟩ := eq_of_both h
    exact absurd ((hw y hm).2.2.trans hl) (by decide)
end Aggregate.Descent.Proof
