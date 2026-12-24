import TCB.Claim
import Proof.Top.Serves
namespace PQ
open Isa Isa.Core Isa.X86

theorem Means.acts {p name μ} (h : Means p name μ) : Acts p name μ := by
  obtain ⟨e, f, h1, h3, h4⟩ := h
  refine ⟨e, h1, fun env hl => ?_⟩
  obtain ⟨T, hT⟩ := meets_iff.2 (h4 env hl)
  refine ⟨fun β l _ => T β l.tail, fun β x s u L _ pre px => ?_⟩
  obtain ⟨s', a, b, c⟩ := hT β x s u L pre px
  exact ⟨s', f x, a, b, h3 x px, c⟩

end PQ
