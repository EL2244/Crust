import NistP.Models.Link.Sound
import NistP.Models.Link.Interp
/-! # The reserved statements have their meaning on a curve of prime order -/
namespace NistP.Link

variable {C : Curve}

theorem laws (ext : List (Entry C)) {c : Cfg} (hm : c.m = C.p) (hn : c.n = C.n)
    (hf : c.fin.all (fun r => (find (E.eq C :: E.nz C :: E.pnz C :: ext) r).fin) = true) :
    Laws c (interp ext) where
  hm := hm
  eq _ _ _ _ := Iff.rfl
  nz _ _ _ := Iff.rfl
  pnz _ _ := Iff.rfl
  fin r hr := (find _ r).hfin (List.all_eq_true.1 hf r hr)
  ord k Q h := by
    by_cases h0 : Q = 0
    · exact .inr h0
    · exact .inl (hn ▸ Int.emod_eq_zero_of_dvd ((C.zsmul_eq_zero_iff h0 k).1 h))

end NistP.Link
