import DealtWrap.Proof.Top
import DealtWrap.Proof.LawCount
import DealtWrap.Proof.LawView
/-! # The dealt wrap: the theorems -/
namespace DealtWrap.Main

theorem unforgeable : Unforgeable := unforgeable_of fun _ hL =>
  ⟨oneMass, DealtWrap.uniformView, rare, nu_range, by omega, nu_le_geo hL, fine_nonneg⟩
theorem asks : Asks := asksOnce
theorem sameStored : SameStored := DealtWrap.sameStored
theorem oneLaw : OneLaw := DealtWrap.oneLaw
theorem signs : Signs := DealtWrap.signs
theorem uniformView : UniformView := DealtWrap.uniformView
theorem small : Small := DealtWrap.small
end DealtWrap.Main
