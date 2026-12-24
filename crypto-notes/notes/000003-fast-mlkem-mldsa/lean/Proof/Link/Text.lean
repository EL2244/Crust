import Gen.Text.Units
import Proof.Link.Carry
import Proof.Top.Command
import Proof.Port.Wrap
import Proof.Port.Hand.Text
import TCB.Portable
/-! # The linked program, evaluated -/
namespace PQ.Port
open NistP.Edge Lean Elab Command Dsa.Portable

run_cmd liftCoreM do addProgram `PQ.Port.image (← programOf ``library) [``Text.portable]
run_cmd liftTermElabM <| Top.deep <| Top.byKernel `PQ.Port.library_eq (mkConst ``library) (mkConst ``image)
c_ready image

theorem keccak_in : holds image (wrapped keccakText) (linkName "keccak" keccakText) Text.portable.data.length = true := by decide +kernel
/-- The library, with and without the two Keccak functions. -/
def forms : List Program := [image, withoutKeccak image]

theorem kem_in : forms.all (holds · (wrapped kemText) (linkName "kem" kemText) (Text.portable.data ++ keccakText.data).length) = true := by
  decide +kernel
theorem dsa_in :
    forms.all (holds · (wrapped dsaText) (linkName "dsa" dsaText) (Text.portable.data ++ keccakText.data ++ kemText.data).length) = true := by
  decide +kernel
theorem own_in : forms.all (holds · Hand.own (linkName "sample" sampleText) 0) = true := by decide +kernel

theorem lookup_without {P : Program} {f} : (withoutKeccak P).funcs.lookup f = if f ∈ keccak then none else P.funcs.lookup f := by
  unfold withoutKeccak
  induction P.funcs with
  | nil => simp
  | cons e r ih =>
    obtain ⟨g, G⟩ := e
    by_cases b : f = g
    · subst b; by_cases a : f ∈ keccak <;> simp only [List.filter_cons, a, not_true, not_false_iff, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        List.lookup_cons_self, ih]
    · by_cases a : g ∈ keccak <;> simp only [List.filter_cons, a, not_true, not_false_iff, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        List.lookup_cons, beq_false_of_ne b, ih]

theorem lookup_form {P f} (h : P ∈ forms) (k : f ∉ keccak) : P.funcs.lookup f = image.funcs.lookup f := by
  rcases List.mem_pair.1 h with rfl | rfl
  · rfl
  · rw [lookup_without, if_neg k]

theorem data_form {P} (h : P ∈ forms) : P.data = image.data := by rcases List.mem_pair.1 h with rfl | rfl <;> rfl

end PQ.Port
