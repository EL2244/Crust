import NistP.Edge.Sponge.Hashing
import NistP.Edge.Sponge.Squeeze
/-! # The functions of shake256.h in the form that callers take -/
namespace NistP.Edge.Shake
open Sponge Words NistP.Hash

theorem takes_len {msg : Bytes} {c : List Cell} (h : Takes msg c) : c.length = 384 := by
  obtain ⟨J, hJ, rfl⟩ := h
  have := length_absorb msg
  have : msg.length % 136 < 136 := Nat.mod_lt _ (by decide)
  simp only [List.length_append, length_bytes, length_words, List.length_drop, List.length_replicate, length_le, hJ, this]
  omega

theorem gives_len {msg : Bytes} {k : Nat} {c : List Cell} (h : Gives msg k c) : c.length = 384 := by
  obtain ⟨J, hJ, rfl⟩ := gives_eq h
  have := length_W (length_perms (length_absorb (Keccak.pad 136 0x1f msg)) (jj k))
  simp only [List.length_append, length_bytes, length_le, hJ, this]

variable {P : Program} {X : Outside} {ρ : String → String} {γ : Nat → Nat}

theorem hashing {S : Program} (hS : S ∈ readings) (hP : P.Has S ρ γ) : Hashing P X ρ 384 Takes Gives where
  takes_len := takes_len
  gives_len := gives_len
  init hl hs := ⟨_, _, init hS hP hl hs, _, takes_init _ (Mem.length_read ..), rfl, rfl⟩
  absorb hl hs hh hc hv ha hn := let ⟨c', h1, h2⟩ := absorb_buf (has_common hS hP) hl hs hh hc hv ha hn; ⟨_, _, h2, c', h1, rfl, rfl⟩
  finish hl hs hh hc := let ⟨c', h1, h2⟩ := finish (has_common hS hP) hl hs hh hc; ⟨_, _, h2, c', h1, rfl, rfl⟩
  squeeze hl hs hh hc ho ha hn := let ⟨c', h1, h2⟩ := squeeze (has_common hS hP) hl hs hh hc ho ha hn; ⟨_, _, h2, c', h1, rfl, rfl⟩

end NistP.Edge.Shake
