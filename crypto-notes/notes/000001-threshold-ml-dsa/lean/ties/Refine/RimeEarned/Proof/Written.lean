import Refine.RimeEarned.Statement.Apart
/-! # The values of a session are formed from H on the named parts -/
namespace Refine.RimeEarned.Apart

theorem hashed {φ : Fns} {tag p n} (h : tag ∈ RimeEarned.labels := by decide +kernel) : Hashed φ (φ.H tag p n) tag p n := ⟨rfl, h⟩
theorem written : Written := fun φ =>
  ⟨fun _ _ => ⟨hashed, hashed⟩, fun g => ⟨fun _ _ => ⟨_, hashed, rfl⟩, fun _ _ => ⟨_, hashed, rfl⟩, fun _ _ _ _ => hashed,
    fun k _ _ _ _ => by simp only [Group.view₂, Group.view₃, if_neg k]; exact ⟨hashed, hashed⟩, fun _ _ _ _ _ => ⟨_, hashed, rfl⟩, fun _ _ _ _ _ _ _ _ _ => ⟨_, hashed, rfl⟩, fun _ _ _ _ => rfl⟩,
    fun _ _ _ _ => ⟨_, hashed, rfl⟩, fun _ => ⟨fun _ _ => rfl, fun _ _ _ _ _ => ⟨_, hashed, rfl⟩⟩, fun _ _ _ _ => ⟨fun _ => rfl, rfl, fun _ _ => rfl⟩⟩
end Refine.RimeEarned.Apart
