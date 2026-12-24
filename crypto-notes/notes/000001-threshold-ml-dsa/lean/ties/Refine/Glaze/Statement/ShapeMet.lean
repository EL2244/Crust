import Refine.Glaze.Statement.GameShape
import Refine.Glaze.Statement.Listed
/-! # Witnesses for keys that passed the check -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical

/-- Witness: at each numbered row and level, load gives, under a list that List::new makes, a key whose kappa is that of
a pass. The key fits a group that is made on the row, with a file just if the row is centred, passes the test of scale and pair
keys, and meets the premises of session there. -/
def LoadedMet : Prop := Words64 → ∀ r, IsListed r → ∀ L ∈ Argument.levels, ∃ (_ : glaze.Ext)
  (G : session.Group) (A : MatrixOf G) (file : Option (Slice U8)) (l : list.List) (e : list.Entry) (K : session.Key) (Z : Prover),
    G.row = r ∧ MadeListed G A L file ∧ (file = none ↔ r.dev0.val = 0) ∧
    (∃ c, Listed.CheckList c (nats l.rows.val) (nats l.sets.val)) ∧ list.load K.group l e = .ok (.Ok K) ∧ (∃ y, Listed.verdict G.derived K.tested.rest = .ok ((keyOf K).kappa, y)) ∧
    let O := ownWith G A L K Z (file.map fun b => Centred.decode (bytes b.val))
    (keyOf K).Fits O (setting G) ∧ (keyOf K).Sound (setting G) ∧ Premises G K O ranges
/-- Witness: at each of the 31 rows the premises of Tests hold together, those of its clause on from_dealer among them. -/
def TestsMet : Prop := ∀ row, IsRow row → ∃ d rest, ∃ κ : Ints, ∃ g, Derives row d ∧ Listed.designed row d rest = .ok (ip κ, g) ∧
  (∃ a ∈ rest.x.val, ip a ≠ 0) ∧ ∃ h : Std.Array I64 128#usize, KeyCheck.selfAdjoint (ints h.val) = ip κ

end Refine.Glaze.Play
