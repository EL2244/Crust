import NistP.Small.Check.InitC
/-! # fastp_init_with as clang lowers it: the caller (part of the statements) -/
namespace NistP.Small.Methods
open NistP.Edge NistP.Small.Llvm NistP.Small.Init

/-- As the programs of Init, but that the driver's call goes to fastp_init_with, with this method. -/
def making (method : Nat) (lowered field : String) (heads : List (String × String)) (D : Dump) (cpu skew n : Nat) (free : List Nat) : Program :=
  let P := program lowered field heads fun o => caller D cpu skew n o ++ Prep.shim (both D) s!"fastp_run_{field}" 0 free (Prep.paceOf cpu)
  { P with funcs := P.funcs.map fun f => if f.1 == "fastp_to_init" then (f.1, ⟨6, 6, .ret (flat "@fastp_init_with" [.get 2, k 0, .get 3, k 0, .get 4, .get 5, k method])⟩) else f }

end NistP.Small.Methods
