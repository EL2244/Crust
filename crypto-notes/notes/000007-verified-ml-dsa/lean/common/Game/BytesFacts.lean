import Game.Bytes
/-! Facts on IsBytes: numbers, the empty list, and chunks. -/
namespace MlDsa
open Problems (Y bytesOf)
theorem IsBytes.nat (x : Octets) : IsBytes x.nat := fun b hb => by
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb; exact v.isLt
theorem IsBytes.nil : IsBytes [] := fun _ h => nomatch h
theorem IsBytes.chunks (ys : List Y) : IsBytes (ys.flatMap bytesOf) := fun b hb => by
  obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hb
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hy; exact (y v).isLt
end MlDsa
