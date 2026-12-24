import Refine.Glaze.Statement.GameShape
/-! # from_dealer and passes (section 5 of the specification) -/
noncomputable section
namespace Refine.Glaze.Taken
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Listed (rowOf verdict designed)

def Filled (rest : key.Rest) : Prop := ∃ a ∈ rest.x.val.map ip, a ≠ 0
/-- **from_dealer** tests the version and Named, refuses the zero rest, runs the check, and takes no half but that of the kappa which the check gives. -/
def FromDealer : Prop := ∀ [Ext] row d rest (h : Std.Array I64 128#usize) v b (n : U8), (rowOf d).In →
  let x := key.from_dealer row d rest h v b n
  if n.val = 1 ∧ KeyCheck.Named row d rest v b then
    if Filled rest then match verdict d rest with
      | .ok y => if y.1.toList.take 128 = ints h.val then ∃ κ, ip κ = y.1 ∧ x = do let t ← key.shape row d rest κ; pure (.Ok t)
        else x = .ok (.Err .Cover)
      | .error e => x = .ok (.Err e)
    else x = .ok (.Err .Range)
  else x = .ok (.Err .Length)
/-- **passes** gives the verdict of design and no value. -/
def Passes : Prop := ∀ [Ext] row d rest, (rowOf d).In →
  key.passes row d rest = .ok (match designed row d rest with | .ok _ => .Ok () | .error e => .Err e)
/-- **At the 31 rows with no number from_dealer never panics**, on any rest, half, numbers and version, and what it gives is what test gives. -/
def Total : Prop := ∀ [Ext] row d rest h v b n, Words64 → IsRow row → Derives row d →
  key.from_dealer row d rest h v b n ⦃ r => ∀ T, r = .Ok T → key.test row d rest = .ok (.Ok T) ∧ (ip T.kappa).toList.take 128 = ints h.val ⦄

def Claim : Prop := FromDealer ∧ Passes ∧ Total

end Refine.Glaze.Taken
