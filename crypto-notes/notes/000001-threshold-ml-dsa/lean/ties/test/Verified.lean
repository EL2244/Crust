import Replay
import Fips204.Run.Stream
/-! FIPS 204's Verify for ML-DSA-65, on streams that are proved equal to SHAKE256 and SHAKE128. -/
namespace Replay
open Fips204 Fips204.Run
def kept (r : Nat) (inputs : List Bytes) : List (Bytes × Kept) := inputs.map fun M => (M, (Kept.start r 0x1F M).grow 5)
def stream (r : Nat) (table : List (Bytes × Kept)) (M : Bytes) (i : Nat) : Fin 256 :=
  match table.lookup M with | some k => (k.read r i).1 | none => ((Kept.start r 0x1F M).read r i).1
/-- The states of the streams that ExpandA reads are made once. -/
def xof (pk : Bytes) : Xof :=
  ⟨stream 136 (kept 136 [pk]), stream 168 (kept 168 ((List.range 30).map fun i => pk.take 32 ++ [.ofNat 256 (i % 5), .ofNat 256 (i / 5)]))⟩
theorem stream_eq (r inputs) : stream r (kept r inputs) = Keccak.sponge r 0x1F := by
  funext M i
  have h := Kept.start_ok r 0x1F M
  unfold stream
  split
  · next k e =>
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 e
    obtain ⟨M', -, e'⟩ := List.mem_map.1 (show (M, k) ∈ kept r inputs by simp [e])
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    obtain ⟨a, b, -⟩ := Kept.grow_ok 5 _ h.1
    exact (Kept.read_ok r _ _ _ a (b.trans h.2) i).1
  · exact (Kept.read_ok r _ _ _ h.1 h.2 i).1
theorem xof_eq (pk) : xof pk = real := by simp only [xof, stream_eq, real, Keccak.shake256_form, Keccak.shake128_form]
def plain (b : ByteArray) : Bytes := b.toList.map fun x => .ofNat 256 x.toNat
def verified (pk ctx msg sig : ByteArray) : Play Unit := do
  let X := xof (plain pk)
  let verdict (m : ByteArray) := verify ml65 X .least (plain pk) (plain m) (plain sig) (plain ctx)
  unless verdict msg = some (some true) do throw "Verify refuses"
  unless verdict (msg.push 0) = some (some false) do throw "Verify takes another message"
  IO.println s!"Verify accepts the signature on {String.fromUTF8! msg}"

end Replay
