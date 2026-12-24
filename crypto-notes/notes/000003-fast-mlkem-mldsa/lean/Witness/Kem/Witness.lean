import Proof.Kem.Run.Lists
/-! # The preconditions on inputs are satisfiable -/
namespace PQ.Kem
open Spec.Kem

def Job.open (T : Target) (J : Job) : Bool := J.ins.all fun
  | .form s => (T.form s).lo ≤ 0 && 0 ≤ (T.form s).hi
  | _ => true

theorem zero_holds (F : Form) (h : F.lo ≤ 0 ∧ 0 ≤ F.hi) : F.Holds [] (List.replicate 256 0) := by
  have z : ∀ l, sum (List.replicate 256 0) l = 0 := fun l => by
    induction l with
    | nil => rfl
    | cons t r ih =>
      have : (List.replicate 256 (0 : Zq))[t.2]! = 0 := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
      rw [sum, ih, this]; simp
  refine ⟨List.length_replicate, fun j _ => ?_⟩
  have : signed F.width [] j = 0 := by simp [signed, Spec.Keccak.little]
  rw [this, z]; exact ⟨h.1, h.2, Int.dvd_zero _⟩

theorem Job.given {T : Target} {J : Job} (h : J.open T = true) : ∃ g i, T.Given J.ins g i :=
  ⟨fun _ => List.replicate 256 0, [], fun j s e => zero_holds _ (by
    simpa using List.all_eq_true.1 h _ (List.mem_of_getElem? e))⟩

theorem all_open : (avx2Jobs.all (·.2.1.all (·.open avx2)) && avx512yJobs.all (·.2.1.all (·.open avx512y)) &&
    avx512Jobs.all (·.2.1.all (·.open avx512)) && neonJobs.all (·.2.1.all (·.open neon))) = true := by decide +kernel

end PQ.Kem
