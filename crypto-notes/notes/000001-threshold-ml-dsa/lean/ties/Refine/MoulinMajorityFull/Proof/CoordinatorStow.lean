import Refine.MoulinMajorityFull.Proof.AbsLine
import Refine.MoulinMajorityFull.Proof.StreamKept
/-! # What the coordinator's steps exchange, as values and as bytes on a line

The coordinator's steps run on the same Line as a party's run. A round that they open (Board), what a complete round
brings them (Cargo) and what their tests find (Told) are values of countable types, so each has a code in bytes that
loses nothing. The codes stand in no message of the protocol and serve the proofs alone. -/
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Shared.Games
variable {G : Setup} {α : Type}

/-- An injective code in bytes for the values of a countable type. -/
def stow [Countable α] (a : α) : Bytes := List.replicate ((exists_injective_nat α).choose a) 0
theorem stow_injective [Countable α] : Function.Injective (stow : α → Bytes) := fun a b h =>
  (exists_injective_nat α).choose_spec (by simpa [stow] using congrArg List.length h)
/-- Reads a value back from its code. On bytes that are no code it gives an arbitrary value. -/
def unstow [Countable α] [Nonempty α] (y : Bytes) : α := Function.invFun stow y
@[simp] theorem unstow_stow [Countable α] [Nonempty α] (a : α) : unstow (stow a) = a :=
  Function.leftInverse_invFun stow_injective a

instance : Countable String := Function.Injective.countable (f := fun s : String => s.toList.map Char.toNat) fun a b h =>
  String.toList_injective (List.map_injective_iff.2 (fun x y e => Char.ext (UInt32.toNat_inj.1 e)) h)
instance : Countable (MoulinMajority.Field G) := Function.Injective.countable
  (f := fun f : MoulinMajority.Field G => (match f with
    | .nonces => (0, "", [], [], [], []) | .ciphertexts a b => (1, "", a, b, [], []) | .deal b => (2, "", [], [], [(b, 0)], [])
    | .sum a x => (3, "", a, [], x, []) | .list x => (4, "", [], [], x, []) | .echo w a b x y => (5, w, a, b, x, y)
    | .batched w x => (6, w, [], [], [x], []) | .toCoordinator a x => (7, "", a, [], x, []) | .octets a => (8, "", a, [], [], [])
    | .word n => (9, "", [], [], [(false, n)], []) | .image n => (10, "", [], [], [(false, n)], [])
    | .packed n => (11, "", [], [], [(false, n)], []) | .clear n => (12, "", [], [], [(false, n)], []) :
      ℕ × String × List (Party G) × List (Party G) × Form × Form))
  fun a b h => by cases a <;> cases b <;> simp_all

/-- A round that the coordinator's steps open. It models Outbound of coordinator.rs. -/
structure Board (G : Setup) where
  /-- The fields of the round's messages. -/
  (fields : List (MoulinMajority.Field G))
  /-- The number of rounds before this one in the batch or signing session. -/
  (n : ℕ)
  /-- The coordinator's own entry, which is empty if it adds none. -/
  (word : Bytes)
  /-- last says that the messages of the round get no reply. logged says that a replay reads the round, as it does for
  each round of a batch before the commit echo. -/
  (last logged : Bool)
  /-- In a packed batch, the sums of what the dealers told the coordinator of their covers, slot by slot. -/
  (sums : Bytes := [])
  /-- In a packed batch, the number of the cover of each value that the round opens. -/
  (covers : List ℕ := [])
  /-- Whether a packed batch has passed its commit point, so that the round runs among the signers alone. -/
  (kept : Bool := false)
instance : Countable (Board G) := Function.Injective.countable (f := fun b : Board G => (b.fields, b.n, b.word, b.last, b.logged, b.sums, b.covers, b.kept))
  fun a b h => by cases a; cases b; simp_all
instance : Nonempty (Board G) := ⟨{ fields := [], n := 0, word := [], last := false, logged := false }⟩
/-- What a complete round brings the steps. It models Inbound of coordinator.rs. -/
structure Cargo where
  /-- The common part of the reply. -/
  (common : Bytes := [])
  /-- For each field, what the coordinator alone holds of it. -/
  (held : List (List Bytes) := [])
/-- The cargo as the answer to a trade on the line, with the code of the held parts in the place of a private part. -/
def Cargo.got (c : Cargo) : Got := some (c.common, stow c.held, 0)
/-- A finding of the coordinator, with each party given by its index, which is its evaluation point. It models Finding of
plan.rs. -/
structure Told where
  /-- The blamed parties. -/
  (blamed : List ℕ := [])
  /-- The dispute pairs, which the steps write with the lower index first. -/
  (disputes : List (ℕ × ℕ) := [])
  /-- The parties that gave no answer by the deadline. -/
  (silent : List ℕ := [])
  /-- After a failed test of fit: the parties, the degree, and each column of shares that does not fit, mod q if its mark
  is set and else mod P. -/
  (misfit : Option (List ℕ × ℕ × List (Bool × List ℕ)) := none)
instance : Countable Told := Function.Injective.countable (f := fun b : Told => (b.blamed, b.disputes, b.silent, b.misfit))
  fun a b h => by cases a; cases b; simp_all
instance : Nonempty Told := ⟨{}⟩
end Refine.MoulinMajorityFull.Coordinator
