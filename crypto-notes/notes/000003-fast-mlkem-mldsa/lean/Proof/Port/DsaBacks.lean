import Proof.Port.DsaBuild
import Proof.Port.GatherDsa
import Proof.Port.Hand.Dsa
import Proof.Port.Hand.Eta
import Proof.Port.Hand.Ball
import TCB.Portable
/-! # The routines that the top level of ML-DSA calls -/
namespace PQ.Dsa.Portable
open PQ.Top NistP.Edge Port

theorem Does.made {f μ} (h : Does f μ) (e : isExported f = true := by decide +kernel) : Made f μ := .of dsa_in e (.of (h _ _))
theorem Follows.made {f μ} (h : Follows f μ) (e : isExported f = true := by decide +kernel) : Made f μ := .of dsa_in e (h _ _)
theorem Does.transform {μ} (h : Does "verify_c" μ) : Made "dsa.verify_c" μ :=
  (by decide +kernel : linkName "dsa" dsaText "verify_c" = "dsa.verify_c") ▸ Made.named dsa_in (.of (h nowhere silent))

theorem proved (h : Done) (k : Hashing) (top : All) : Proved Port.library fun _ : Perm => api (keys build.T) "portable" :=
  Port.proved k (fun _ _ c _ _ a => by obtain ⟨i, hi, rfl, rfl⟩ := offered_all (B := build) a; exact (top i hi h).steady k c)
    (blind (B := build) fun i hi => (top i hi h).hides)

end PQ.Dsa.Portable
