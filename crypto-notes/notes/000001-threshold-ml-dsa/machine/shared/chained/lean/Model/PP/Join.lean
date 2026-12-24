import Model.PP.Defs
import Model.PE.FactsLazy
import Model.PP.Law
import Model.PE.Join
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 512
namespace E2E.PP
open Lean.Grind MM Fields Skel Classical
open E2E.PE

theorem hopEP_of (s : ∀ R : Par, R.Ok → R.pk → StSound R) (r : ∀ R : Par, R.Ok → R.pk → StReplay R)
    (c : ∀ R : Par, R.Ok → R.pk → StCore R) (v : ∀ R : Par, R.Ok → R.pk → StVal R) (m : ∀ R : Par, R.Ok → R.pk → StMove R) :
    StmtEP := fun R h k => by
  have law := law_nwB (lawB R.K R.f h.f_pos h.f_le) k.1
  have h1 := (mach R).guard_close (bad R) (Nat.two_pow_pos 249) (s R h k)
  have h2 := SysClose.trans' (SysClose.trans' (SysClose.trans' h1 (SysDom.close (PMach.dom_ignore _ (ΦB R.K R.f × (Ix → FP)))))
    (SysDom.close (r R h k _ (nwB R) (m R h k (c R h k) (v R h k))))) (SysDom.close (lazy_ideal R _ (nwB R) law))
  intro α T
  refine (h2 α T).mono (le_of_eq' ?_)
  simp only [Rat.add_zero]; rw [Rat.natCast_pow]; rfl

end E2E.PP
