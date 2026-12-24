import Refine.Flat.Statement.Calls
import Refine.Flat.Proof.Game.Named
/-! # The check below the call that names the list

The claim on verify is proved first for the check whose calls begin with the hash of the keys. -/
noncomputable section
namespace Refine.Flat.Keyed
open Aeneas Aeneas.Std Result Classical Common Finset Aggregate.Iop Aggregate.Reader Refine.Aggregate aggregate_flat_verify
open Aggregate.Flat (Addr)
open Aggregate.Flat.Ring (Stream)
open statement.held (Texts)

abbrev In : Type := Option (Fin 8 → Word) × Compile.Cell Srt
def Under (X : Ext) (G : In → Val) (T : Addr → Stream) : Prop :=
  bytes X.terms.val = Tables.terms ∧ bytes X.constants.val = Tables.constants ∧ rounds.withStreams.Frames X.sha512 (both G T)
def IsHeld (G : In → Val) (T : Addr → Stream) (pks : List Bytes) (held : keys.Held) : Prop :=
  Holdable pks ∧ List.Forall₂ (IsKey T) pks held.keys.val ∧
    fn held.digest = cv (G (none, .keys (cut (pks.flatMap wordsOf))))
def Passed (pks : List Bytes) (text : ℕ → Bytes) (o : Bytes) (G : In → Val) (T : Addr → Stream) (kind : pins.level1.Kind) : Prop :=
  if digested kind then let y := shownOf pks text o (small kind)
    Accepts G ((Aggregate.Flat.digestCore.keyed cv).verify (Aggregate.Streams.matrices Aggregate.Flat.Ring.source T, y.1) y.2)
  else let y := plainOf pks text o (small kind); Accepts G ((Aggregate.Flat.core.keyed cv).verify y.1 y.2)
def Verifies : Prop := ∀ [X : Ext] G T, Under X G T → ∀ pks kept, IsHeld G T pks kept →
  ∀ (M R : Type) (tx : Texts M) (runner : run.Runner R) r m count text kind (object : Slice U8),
  let o := bytes object.val
  Reads tx m (signersOf pks.length o) count text →
  held.level1.verify tx runner kind kept m object r ⦃ out => Says (verdict pks.length o count
    (digested kind → Placed T pks (signersOf pks.length o)) (Passed pks text o G T kind)) (signersOf pks.length o) out ⦄

theorem no_list (k l) : rounds.width (k, .keys l) = 0 := by cases k <;> rfl
theorem under_of {X : Ext} {G T} (h : Refine.Flat.Under X G T) (nm) : Under X (G ∘ under nm) T :=
  ⟨h.1, h.2.1, Framing.frames_under no_list h.2.2 nm⟩
theorem passed_eq (pks text o G T kind) :
    Refine.Flat.Passed pks text o G T kind = Passed pks text o (G ∘ under (nameOf G pks)) T kind := by
  unfold Refine.Flat.Passed Passed
  split
  · exact accepts_named Aggregate.Flat.digestCore (·.2.hashes) cv G _ _
  · exact accepts_named Aggregate.Flat.core Aggregate.Flat.Claim.hashes cv G _ _

theorem verifies_of (h : Verifies) : Refine.Flat.Verifies := fun G T hu pks kept hk M R tx runner r m count text kind object => by
  intro o hr
  rw [passed_eq]
  exact h _ T (under_of hu (nameOf G pks)) pks kept hk M R tx runner r m count text kind object hr

end Refine.Flat.Keyed
