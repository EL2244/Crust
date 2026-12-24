import MoulinHelped.Sealed.OnBytes.Keys.Statement
/-! # The sealed game of helped Moulin on bytes with key generation: witnesses and controls

The premises can be met, with room for a key and for a start at each member, and some bytes start a key generation. A first reply whose list does not hold the hash of the handed
ciphertexts ends the run, and equal keys of two members refuse each start. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold
open MoulinHelped.Sessions (types)
open Shared.Games Moulin.Proof

/-- For a committee of 128 members with threshold 64 and f = 63, with 63 corrupt machines (members, in the proof) and a KEM that never fails and has keys of 1,568 bytes, the premises leave room for 2^23 keys and 2^54 steps. For some seeds the keys differ, and at each table the task of
key generation with the hash of the committee is taken as a start on a fit task, which passes the look-up at an empty machine. No step runs. -/
def Met : Prop := ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem), #(G.members T.home) = 128 ∧ G.threshold T.home = 64 ∧ G.f T.home = 63 ∧ #G.corrupt = 63 ∧
  T.context.length = 96 ∧ G.maxKeys = 2 ^ 23 ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  (∀ x, (K.gen x).1.length = 1568) ∧ Fits G (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 4 * 2 ^ 54) (2 ^ 54 + G.n) ∧
  ∃ x : Party G → Dig, let pk := RealKem.publicKeys K x; (T.setting pk).Apart ∧ ∀ (cx : Dig) (o : (z : OnBytes.Octet G) → OnBytes.Octet.Ans G z),
    let parts := T.making (G := G) (List.ofFn cx)
    fixed o (T.order pk (List.ofFn cx) [] (.open 0 (encode parts) 0 0)) = .pure (.start 0 (.keygen T.home) (2 ^ 64, 0) parts) ∧
    (Task.keygen (G := G) T.home).Ok ∧ ({} : Desk G).holds T.wire (.keygen T.home) parts = some (0, fun _ => none)
/-- At each table, a first reply ends a key generation in silence unless the list holds, at the place of the party, the first 64 bytes of XOF at the label private on the handed bytes. -/
def NeedsHash : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (pk cx) (o : (z : Octet G) → Octet.Ans G z) (a : Seat G) i spare hedge b nonces cts (list : Listing G) (own : Bytes),
  own.length < 2 ^ 64 → list i ≠ (fun k : Fin 64 => (o (.inl (.inr (.inl (xofIn "private" [own])))) : Stream) ⟨k, k.2.trans (by norm_num)⟩) →
  fixed o ((((a.greet i T.wire nonces cts list own).via (Wish.real i spare hedge)).serve (RealKem.Purse.use K i) b).via (T.oracle pk cx)) =
    .pure (some (.nothing, { a with proc.live := false }, none), b)
/-- If two members have one key, each first call is refused. -/
def NeedsKeys : Prop := ∀ (G : Setup) (T : Site) (pk : Party G → Bytes) cx l p task period seed, ¬ (T.setting pk).Apart →
  T.order pk cx l (.open p task period seed) = pure (.copy p p)
end MoulinHelped.Sealed.OnBytes.Keys.Making
