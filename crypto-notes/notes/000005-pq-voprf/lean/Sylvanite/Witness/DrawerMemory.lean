import Sylvanite.Proof.Leak.PasswordsPorter
/-! The contract of the cell with the decoy secret (the row `porter_local`) can be met, and it hides the content. -/
open Aeneas Aeneas.Std Result
namespace Sylvanite.Leak.Pw
open sylvanite_pw

/-- A cell in memory meets the contract. -/
def Drawer.memory : Drawer where
  Rest := Unit
  inst := ⟨fun s => .ok (.Ok s.2, s), fun _ x => .ok (.Ok (), (), x)⟩
  d := (fun _ => [], fun _ _ => [], ())
  sd := (fun s => .prim (.ok (.Ok s.2, s)) [], fun _ x => .prim (.ok (.Ok (), (), x)) [], ())
  holds _ _ _ e := by cases Result.ok_injective e; rfl
  read _ _ h := F.prim (J.ok rfl ⟨h.2, h⟩) rfl (Ok.ofTotal _ (Total.ok _))
  write _ _ _ _ _ h := F.prim (J.ok rfl ⟨rfl, rfl, h⟩) rfl (Ok.ofTotal _ (Total.ok _))
  quiet _ _ := ⟨rfl, rfl⟩

/-- Under the contract, a read that succeeds returns the content, and contents of one length give one trace. -/
theorem Drawer.hides (k : Drawer) (r : k.Rest) {x y : Bytes} (l : lenV x = lenV y) {a b s t}
    (hx : k.inst.read (r, some x) = .ok (.Ok a, s)) (hy : k.inst.read (r, some y) = .ok (.Ok b, t)) :
    a = some x ∧ b = some y ∧ k.d.1 (r, some x) = k.d.1 (r, some y) := by
  have v {z : Bytes} (l : lenV z = lenV y) : RVec Top z y := List.forall₂_of_length_eq_of_get l fun _ _ _ => trivial
  obtain ⟨_, e, -⟩ := k.read (r, some x) (r, some y) ⟨rfl, v l⟩ _ [] hx
  obtain ⟨_, e', -⟩ := k.read (r, some y) (r, some y) ⟨rfl, v rfl⟩ _ [] hy
  rw [(k.quiet _ none).1] at e e'
  exact ⟨k.holds _ _ _ hx, k.holds _ _ _ hy, congrArg (·.2.1) (Result.ok_injective (e.symm.trans e'))⟩

end Sylvanite.Leak.Pw
