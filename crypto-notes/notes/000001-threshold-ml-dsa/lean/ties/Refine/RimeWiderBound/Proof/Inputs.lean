import Refine.RimeWider.Proof.Apart
import Refine.RimeWiderBound.Statement.Inputs
/-! # The inputs of H in bound sessions -/
namespace Refine.RimeWider.Bound
open Apart

theorem inputs : Inputs := by
  refine fun φ a => ⟨fun nm fresh k n => ⟨⟨List.take_append_drop .., fits ([64, 2, 32, 16], []) (by decide +kernel) (by simp [k, n])⟩, by simp [offer]⟩,
    fun serves o b fresh l m k n h => ?_, fun l b ctx msg r m h => ?_, fun key ssid j l n =>
    ⟨fun k => ⟨rfl, fits ([32, 64, 2], []) (by decide +kernel) (by simp [k, n])⟩, fun _ => ⟨rfl, fits ([64, 2, 2], []) (by decide +kernel) (by simp [n])⟩⟩⟩
  · iterate 3 obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, e, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨z, hz, h⟩ := bind_ok h
    cases h
    obtain ⟨y, hy, hz⟩ := bind_ok hz
    cases hz
    exact ⟨by simp [need_ok e], ⟨rfl, fits ([64, 2, 64, 8], [48]) (by decide +kernel) (by simp [k, n])⟩, drawn (must_ok hy) _⟩
  · obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, n, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨mu, e, h⟩ := bind_ok h
    cases h
    have n := need_ok n
    exact ⟨rfl, rfl, e, by simp [n], by simp [n], ⟨by simp only [ssidOf, Fns.H, Fns.flow, List.flatten_cons, List.append_assoc, List.flatten_nil, List.append_nil], fits ([64, 64, 8], []) (by decide +kernel) (by simp [mu_size e])⟩, rfl⟩
end Refine.RimeWider.Bound
