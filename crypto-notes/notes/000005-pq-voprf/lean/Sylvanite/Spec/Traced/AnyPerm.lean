import Sylvanite.TCB.Traces.AnyPerm
/-!
The code with sponge.rs over any permutation. One simulator, which does not know the
permutation, serves the code's Keccak-f (`Perms.keccak`) and every other function (`Perms.any`).
-/
open sylvanite_core Aeneas.Std
namespace Sylvanite.Leak
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false

structure Perms where
  (left right : Perm)
  (d d' : (Array U64 25#usize → Trace) × (Array (Array U64 4#usize) 25#usize → Trace) × Unit)
  sd : (Array U64 25#usize → Sim (Array U64 25#usize)) × (Array (Array U64 4#usize) 25#usize → Sim (Array (Array U64 4#usize) 25#usize)) × Unit
  f1600 : ∀ a a', F Top (left.f1600 a) (d.1 a) (sd.1 a')
  f1600x4 : ∀ a a', F Top (left.f1600x4 a) (d.2.1 a) (sd.2.1 a')

noncomputable def Perms.traces (p : Perms) := @Of.sylvanite_core.Hasher.sponge_rs.tr p.left p.d
def zero₁ : Array U64 25#usize := .repeat _ 0#u64
def zero₄ : Array (Array U64 4#usize) 25#usize := .repeat _ (.repeat _ 0#u64)
/-- The traces of Keccak-f on zero states. -/
noncomputable def zeroTr : (Array U64 25#usize → Trace) × (Array (Array U64 4#usize) 25#usize → Trace) × Unit :=
  (fun _ => Of.sylvanite_core.Perm.keccak_rs.tr.1 zero₁, fun _ => Of.sylvanite_core.Perm.keccak_rs.tr.2.1 zero₄, ())
/-- Keccak-f on zero states in place of each call. -/
noncomputable def zeroSim : (Array U64 25#usize → Sim (Array U64 25#usize)) × (Array (Array U64 4#usize) 25#usize → Sim (Array (Array U64 4#usize) 25#usize)) × Unit :=
  (fun _ => Of.sylvanite_core.Perm.keccak_rs.sim.1 zero₁, fun _ => Of.sylvanite_core.Perm.keccak_rs.sim.2.1 zero₄, ())

noncomputable def Perms.keccak : Perms where
  left := Perm.keccak_rs
  right := Perm.keccak_rs
  d := Of.sylvanite_core.Perm.keccak_rs.tr
  d' := zeroTr
  sd := zeroSim
  f1600 a _ := (AnyPerm.f1600 a zero₁).call
  f1600x4 a _ := (AnyPerm.f1600x4 a zero₄).call

/-- Any functions, each call of which takes the steps of Keccak-f. -/
noncomputable def Perms.any (f : Perm) : Perms :=
  have h₁ : ∃ r, keccak.f1600 zero₁ = .ok r := (WP.spec_imp_exists (Impl.Keccak.f1600_spec zero₁)).imp fun _ => And.left
  have h₄ : ∃ r, keccak.f1600x4 zero₄ = .ok r := (WP.spec_imp_exists (Impl.Keccak.f1600x4_spec zero₄)).imp fun _ => And.left
  { Perms.keccak with
    left := f
    d := zeroTr
    f1600 := fun _ _ _ p _ => (Perms.keccak.f1600 zero₁ zero₁ _ p h₁.choose_spec).imp fun _ h => ⟨h.1, trivial⟩
    f1600x4 := fun _ _ _ p _ => (Perms.keccak.f1600x4 zero₄ zero₄ _ p h₄.choose_spec).imp fun _ h => ⟨h.1, trivial⟩ }

end Sylvanite.Leak
