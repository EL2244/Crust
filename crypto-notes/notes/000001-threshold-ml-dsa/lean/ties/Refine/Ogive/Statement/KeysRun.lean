import Refine.Ogive.Statement.Keygen
/-! # Witness: a run of key generation on the translated calls -/
noncomputable section
namespace Refine.Ogive
open Aeneas Aeneas.Std Result ogive
open Aeneas.Std.alloc.vec (Vec)

/-- The party of a seed sends the messages m on the replies q, and then recovers from the data. -/
def Founds [ogive.Ext] (seed fresh : Array U8 32#usize) (d : Slice U8) (q m : ℕ → Vec U8) (data : Vec U8) : Prop :=
  ∃ u₁ u₂ u₃ u₄ x, keygen.KeyGen.start seed d fresh = ok (.Ok (u₁, m 0)) ∧ u₁.reply (q 0).deref = ok (.Ok (.Round u₂ (m 1))) ∧
    u₂.reply (q 1).deref = ok (.Ok (.Round u₃ (m 2))) ∧ u₃.reply (q 2).deref = ok (.Ok (.Round u₄ (m 3))) ∧
    u₄.reply (q 3).deref = ok (.Ok (.Certified (m 4))) ∧ load.Signer.recover seed d data.deref = ok (.Ok x)
/-- Under some outside calls that meet the laws, n parties and the relay make a key of the form f. -/
def KeysRun (f : Form) (n : ℕ) : Prop := ∃ (_ : ogive.Ext) (φ : Fns), Computes φ ∧
  ∃ (d : Slice U8) (y : ℕ → keygen.Relay) (q m : ℕ → Vec (Vec U8)) (data : Vec U8) (g : group.Group),
    keygen.Relay.new d = ok (.Ok (y 0)) ∧ (∀ k < 4, (y k).round (m k).deref = ok (.Ok (q k), y (k + 1))) ∧
    (y 4).finish (m 4).deref = ok (.Ok data) ∧ (m 0).length = n ∧ record.group d data.deref = ok (.Ok g) ∧ form g.terms.form = f ∧
    ∀ l < n, ∃ seed fresh, Founds seed fresh d (fun k => (q k).val[l]!) (fun k => (m k).val[l]!) data
end Refine.Ogive
