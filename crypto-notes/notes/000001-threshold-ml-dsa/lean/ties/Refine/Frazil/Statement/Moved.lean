import Refine.Frazil.Statement.Draw
import MoulinTables.Statement.KeyValues
import Rust.Frazil.Funs.KeygenMoved
/-! # The move of the key to all rings

Section 3 of specs/frazil.md, a step of key generation. The mask r has 2,816 places, and one wide form in each ring. By section 3
of specs/moulin-on-coverings.md, a share for fixed signers keeps no lane. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.keygen.moved (Masks)
open Common (Bytes)
open Refine.SeedEngine.Large (P RedP)
open _root_.MoulinTables (unwrapped)

/-- The streams of the move in the batch rid. -/
def ofMove (aes : Cipher) (k : seed_engine.keys.Keys) (rid : Bytes) : Source := ⟨aes, k, digest "frazil/move" rid⟩
/-- The lanes of the move. With fixed signers it has none. -/
def movedLanes (p : Profile) : ℕ := if Fixed p then 0 else lanes p
/-- The places that are read at the point -s. The lanes serve s₁ alone. -/
def reach (s : ℕ) : ℕ := if s = 0 then 2816 else 1280

namespace Source
variable (σ : Source) (p : Profile)
/-- The piece of place i is the low 26 bits of string i. -/
def moving (i a : ℕ) : ℕ := σ.four a i % 2 ^ 26
/-- x holds the points of r modulo P. -/
def Covers (x : Masks) : Prop := nats x.large.val = residues 2816 fun i => σ.overM P 0 (σ.moving i)
/-- x holds the values f modulo q at 0 and at each lane, and the points g modulo 2^n in each slot. -/
structure Holding (n : ℕ) (f : ℕ → ℕ → Fq) (g : ℕ → ℕ → GR σ.deg n) (x : Masks) : Prop where
  long : x.long.val.map (nats ·.val) = (List.range (1 + movedLanes p)).map fun s => residues (reach s) (f s)
  ring : x.ring.val.map (nats ·.val) = (List.range p.slots.val).map fun s => planes 2816 (g s)
/-- The points of r in these rings. -/
def Masked : Masks → Prop := σ.Holding p 32 (fun s i => σ.overQ s (σ.moving i)) fun s i => σ.overG 32 s (σ.moving i)
/-- The points of e - r, which are those of the key if e is the sum of key and mask. -/
def Moved (e : ℕ → ℤ) : Masks → Prop :=
  σ.Holding p (heldBits p) (fun s i => e i - σ.overQ s (σ.moving i)) fun s i => e i - σ.overG (heldBits p) s (σ.moving i)
end Source

/-- **The move.** take_from reads each opened residue as the integer from -4 on that the model names. -/
def Moves : Prop := ∀ (X : Ext) aes, Real X aes → ∀ p, Tabled p →
  (∀ k (rid : Array U8 64#usize), Seeded k → Serves k.terms p → let σ := ofMove aes k (bytes rid.val)
    keygen.moved.draw p k rid ⦃ x => σ.Covers x ∧ σ.Masked p x ⦄) ∧
  ∀ (σ : Source) x (opened : Slice U64), Seeded σ.keys → Serves σ.keys.terms p → σ.Masked p x → 2816 ≤ opened.val.length → RedP opened.val →
    Masks.take_from x p opened ⦃ y => y.large = x.large ∧ σ.Moved p (fun i => unwrapped ((nats opened.val)[i]! : ℕ)) y ⦄

end Refine.Frazil
