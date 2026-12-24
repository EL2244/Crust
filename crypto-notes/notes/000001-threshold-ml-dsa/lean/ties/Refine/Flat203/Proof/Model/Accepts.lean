import Refine.Flat203.Proof.Model.Check
import Refine.Flat203.Proof.Model.Length
import Refine.Flat.Statement.Object
/-! # The model's verifier accepts exactly if its tests hold and the listing passes -/
noncomputable section
namespace Refine.Flat203
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Flat3 Refine.Flat
open Aggregate.Flat (Table addr Digested)
open Aggregate.Reader (cut)
open Aggregate.Outer (keyCell)

variable (G : Option (Fin 8 → Word) × Cell Srt → Val) (T : Table) (π : List Word) {y : Sys}
/-- The key of all calls after the known words, and the first state. -/
def keyOf (b : Cls) (known : List Word) : Fin 8 → Word := cv (G (none, .round b 0 0 (cut known)))
@[inherit_doc keyOf]
def startOf (b : Cls) (known π : List Word) : St := ⟨⟨b, none, 0, known⟩, 0, π⟩

/-- The data of the whole form. -/
abbrev wholeData (y : Sys) (x : Aggregate.Flat.Shown) : Digested :=
  digestOf y T #x.signers (fun j => x.key (x.index j)) (fun j i => (x.mu (x.index j)).getD i 0) x.ct
theorem accepts_whole (x : Aggregate.Flat.Shown) (hy : systems.lookup (byte x).val = some y) (hm : ((byte x).val, y) ∈ systems)
    (hF : Fits (wholeData T y x) y) : let known := known x (G (none, .keys x.words))
    (Accepts G ((core.keyed cv).verify (T, x) π) ↔ (x.Sized ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧ x.ct.length = y.digestWords) ∧
      (checkWhole (G ∘ keyCell (keyOf G (byte x) known)) y (wholeData T y x)).Passes (startOf (byte x) known π)) ∧
    (Accepts G ((core.keyed cv).verify (T, x) π) → π.length ≤ mostWords y ⟨y.n, 13, y.lo, 0, 1⟩ 0) := by
  intro known
  have e : Accepts G ((core.keyed cv).verify (T, x) π) ↔ (x.Sized ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧
      x.ct.length = y.digestWords) ∧ (on (G ∘ keyCell (keyOf G (byte x) known)) (run y (wholeData T y x))
        ⟨⟨byte x, none, 0, known⟩, π, fun _ _ => none, fun _ => none⟩).isSome := by
    show Leaves id (((Aggregate.Flat3.verify T x π (G (none, .keys x.words))).via fun c => call (keyCell (keyOf G (byte x) known) c)).via
      fun c => (pure (G c) : Aggregate.Closed Val)) ↔ _
    rw [Aggregate.Flat3.verify, hy, Option.elim]
    split
    · rw [leaves_iff _ G (plain_run _ _ _)]; exact (and_iff_right ‹_›).symm
    · exact iff_of_false id fun h => ‹¬ _› h.1
  exact ⟨e.trans (and_congr_right fun _ => (checkWhole_iff _ hm hF rfl ⟨rfl, rfl⟩).symm), fun h => run_length _ hm hF (e.1 h).2⟩

/-- The data of the half form. -/
abbrev halfData (y : Sys) (x : Aggregate.Half.Shown) : Aggregate.Half.Data :=
  Aggregate.Half.dataOf y T #x.signers (fun j => x.key (x.index j)) (fun j => x.tilde (x.index j)) (fun j => x.w₁ (x.index j)) x.ct
theorem accepts_half (x : Aggregate.Half.Shown) (hy : Aggregate.Half.systems.lookup x.byte.val = some y)
    (hm : (x.byte.val, y) ∈ Aggregate.Half.systems) (hF : Fits (halfData T y x).toDigested y) :
    let known := x.known (G (none, .keys x.words))
    (Accepts G ((Aggregate.Half.core.keyed cv).verify (T, x) π) ↔ (x.Sized ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧
      x.ct.length = y.digestWords ∧ ∀ i ∈ x.signers, (x.w₁ i).length = 768 ∧ (Aggregate.Half.challenge (x.tilde i)).isSome) ∧
      (checkHalf (G ∘ keyCell (keyOf G x.byte known)) y (halfData T y x)).Passes (startOf x.byte known π)) ∧
    (Accepts G ((Aggregate.Half.core.keyed cv).verify (T, x) π) → π.length ≤ mostWords y ⟨y.n, 10, y.lo, 3, 7⟩ (y.n + 16)) := by
  intro known
  have e : Accepts G ((Aggregate.Half.core.keyed cv).verify (T, x) π) ↔ (x.Sized ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧
      x.ct.length = y.digestWords ∧ ∀ i ∈ x.signers, (x.w₁ i).length = 768 ∧ (Aggregate.Half.challenge (x.tilde i)).isSome) ∧
      (on (G ∘ keyCell (keyOf G x.byte known)) (Aggregate.Half.run y (halfData T y x))
        ⟨⟨x.byte, none, 0, known⟩, π, fun _ _ => none, fun _ => none⟩).isSome := by
    show Leaves id (((Aggregate.Half.verify T x π (G (none, .keys x.words))).via
      fun c => call (keyCell (keyOf G x.byte known) c)).via fun c => (pure (G c) : Aggregate.Closed Val)) ↔ _
    rw [Aggregate.Half.verify, hy, Option.elim]
    split
    · rw [leaves_iff _ G (plain_half _ _ _)]; exact (and_iff_right ‹_›).symm
    · exact iff_of_false id fun h => ‹¬ _› h.1
  exact ⟨e.trans (and_congr_right fun _ => (checkHalf_iff _ hm hF rfl ⟨rfl, rfl⟩).symm),
    fun h => half_length _ hm hF rfl (e.1 h).2⟩

end Refine.Flat203
