import RowVerifier.SafeLines
/-! The key proof's format meets the hypotheses of `row_safe`, by evaluation in the kernel. -/
open Classical
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SlotPrograms TowerProofs.SqueezeOracle LedgerRules.ChainCircuits
attribute [local irreducible] TowerProofs.SqueezeOracle.fK fD instFintypeQ
set_option maxRecDepth 100000 in
/-- The word program passes the check that it computes the two tagged hashes. -/
theorem program_ok : pin.P.checkB 332 (tagCv 1 chid 201) (tagCv 1 chid 202) = true := by decide +kernel
/-- Each challenge errs with density at most 2^-132, and an accepted run decodes to an opening of u. -/
theorem format_safe (g x u) :
    IOP.Safe (1 / 2 ^ 132) (fun T z => Opens 1 chid 332 x (pin.wit x T z)) (eQ.row pin g x).V [u] :=
  row_safe pin_ok pin_lay.1 program_ok g x u
/-- The sumcheck rounds are sound for fixed arrays: if the words read from the rows f do not open u,
the final linear claim about f is false outside bad sets of density 2^-132. -/
theorem format_arrays (g x) (f : ℕ → ℕ → Q) (n : ¬ Opens 1 chid 332 x ((eQ.row pin g x).F.wit f)) :
    let F := (eQ.row pin g x).F
    IP.Safe (1 / 2 ^ 132) (fun a => a.2.2 ≠ ∑ c ∈ Finset.range (F.H + F.m), a.2.1 c * ∑ i : Fin (F.w + 2), a.1 i * f i c) F.front :=
  Fr.hW (eQ.row_ok card_Q pin_ok pin_lay.1 g x).F f fun H =>
    n (rel (d := dg x 4) program_ok (fun i l => by interval_cases i <;> rfl) H)
#print axioms format_safe
#print axioms format_arrays
end CompiledCircuits.BlakeRowVerifier
