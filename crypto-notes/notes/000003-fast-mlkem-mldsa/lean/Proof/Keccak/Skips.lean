import Proof.Keccak.Wanted
namespace PQ.Keccak

theorem Skips.of {p name q stack n flags skipped}
    (h : ∀ count ∈ [1, 2, 3, 4, 5], ∀ step ∈ [136, 168], Routine p name (skipSig q stack n flags count step) (fun _ => True)
      fun x y => y = (skipWant q n skipped count step).map (Out.eval (x.getD · 0))) : Skips p name q stack n flags skipped :=
  fun c hc s hs => restate_skip (h c hc s hs)

end PQ.Keccak
