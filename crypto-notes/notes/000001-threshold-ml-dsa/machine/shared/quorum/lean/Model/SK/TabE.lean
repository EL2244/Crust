import Model.SK.Tab
/-! Tables only grow on the store with early tests. -/
namespace E2E.SK.N.E
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK
variable {K : Kem1} {s₀ : ISt K}
theorem early_all (cd : Codec) {s : ISt K} (h : Aft s₀ s) (q : BQ K) :
    AllS (fun r => Aft s₀ r.2 ∧ ∀ c b, q = .ro (.pub c) → r.1 = .big b → Tab r.2 c b.y) (early (boxI cd true) s q) := by
  unfold early; split
  · split
    · intro x _; dsimp only; split
      · exact AllS.fail _
      · exact ⟨h.same, nofun⟩
    · exact boxI_all cd true h _
  · split
    · next u => exact fun x _ => ⟨h.new u.2.2 rfl rfl rfl (.inl ⟨fun _ _ z => (by have := u.1; rw [z] at this; cases this), rfl⟩), nofun⟩
    · exact boxI_all cd true h _
  · exact boxI_all cd true h _
section
variable {cd : Codec} {nk cm : Nat} {σ : (boxESys K cd nk cm).σ}
local notation "ST" => Sys.step (boxESys K cd nk cm)
theorem box_supp {q : BQ K} {r} {p : BA K × ISt K → Prop} (h : AllS p (early (boxI cd true) σ.1 q)) (hr : (ST σ q).Supp r) : p (r.1, r.2.1) := by
  obtain ⟨z, hz, rfl⟩ := supp_map hr
  exact all_supp h hz
theorem lift {α : Type} {p : α → Prop} {X : BP K α} (a : All p X) (b : Aft s₀ σ.1) : Hr ST (fun x u => p x ∧ Aft s₀ u.1) X σ :=
  Hr.of_all (I := fun u : (boxESys K cd nk cm).σ => Aft s₀ u.1) (fun u q _ x y => (box_supp (σ := u) (early_all cd x q) y).1) a b
end
end E2E.SK.N.E
