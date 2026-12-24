import LedgerRules.SpanMaskedSealSpread
import LedgerRules.SpreadQuorumEnd
import LedgerRules.SealStandardRow
/-! The test of span_mixS on the standard rows: a tower from height 0 and a seal from a later height. It comes down to the tests of the two sets of files. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
variable {σ τ ρ : Type}
theorem mix_std (x y : Ln3 σ τ ρ) (ct : Crt) (h0 : x.1 = 0) (h1 : 0 < y.1) (cx : x.2.1.c = stdFourW) (cy : y.2.1.c = stdSeal)
    (kx : 1024 ≤ x.2.1.cap) (ky : 1024 ≤ y.2.1.cap) (p : x.2.1.pin ≠ y.2.1.pin)
    (tx : let r := x.2.1; stdFourW.relSpread r.m r.d r.μ r.g x.2.2.1 x.2.2.2 r.aL r.row r.pin = true)
    (ty : let r := y.2.1; stdSeal.relY r.adC r.m y.2.2.2 ct r.aL r.pin = true) :
    mixOkS x [y] (fun d => if d = y.2.1.pin then some ct else none) = true := by
  have a : stdFourW.P.cells stdFourW.maxN = 1024 ∧ stdSeal.P.cells stdSeal.maxN = 1024 := by decide
  have b : (stdFourW.next stdFourW && stdFourW.sc ∈ [2, 3] && start stdFourW.P stdFourW.Hs) = true ∧ (stdFourW.next stdSeal && stdSeal.sc ∈ [2, 3] && start stdSeal.P stdSeal.Hs) = true := by decide +kernel
  have f : follows (0, stdFourW) (y.1, stdSeal) = true := by
    have : follows (0, stdFourW) (1, stdSeal) = true := by decide +kernel
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at this ⊢; simp only [h1]; simpa using this
  have t : tabOk x [y] = true := by
    simp only [tabOk, List.map, List.all_cons, List.all_nil, cx, cy, h0, b.1, b.2, a.1, a.2, kx, ky, f, List.pairwise_cons, List.nodup_cons]
    simp [f, p]; exact Nat.le_refl _
  have u : okKS x none = true := by simp only [okKS, cx]; exact tx
  have v : okKS y (some ct) = true := by simp only [okKS, cy]; exact ty
  simp only [mixOkS, t, List.map, List.all_cons, List.all_nil, Task.spawn, if_neg p, if_true, u, v, Bool.and_self]
#print axioms mix_std
end CompiledCircuits.Cfg
