import Model.AX.Set
/-! The parties read no corrupt set, but in task and hear. -/
namespace E2E.RO
open MM Fields Classical Skel E2E
variable {K : Kem1} {U : Setup} {c g}
theorem bl_first (cap E np nm s n a b d) : rstep (K := K) (U.recor c g) cap E np nm s (.first n a b d) = rstep U cap E np nm s (.first n a b d) := rfl
theorem bl_reply (cap E np nm s n x sm rc) : rstep (K := K) (U.recor c g) cap E np nm s (.reply n x sm rc) = rstep U cap E np nm s (.reply n x sm rc) := rfl
theorem bl_phase (cap E np nm s n t x sm lk) : rstep (K := K) (U.recor c g) cap E np nm s (.phase n t x sm lk) = rstep U cap E np nm s (.phase n t x sm lk) := rfl
theorem rstep_recor (cap E np nm s) (q : RCmd K) (h1 : ∀ p hd n a b, q ≠ .task p hd n a b) (h2 : ∀ p n x, q ≠ .hear p n x) :
    rstep (U.recor c g) cap E np nm s q = rstep U cap E np nm s q := by
  cases q with
  | task p hd n a b => exact absurd rfl (h1 p hd n a b)
  | hear p n x => exact absurd rfl (h2 p n x)
  | first => exact bl_first ..
  | reply => exact bl_reply ..
  | phase => exact bl_phase ..
  | _ => rfl
theorem rctrl_recor (cap E np nm s) (q : RCmd K) (h1 : ∀ p hd n a b, q ≠ .task p hd n a b) (h2 : ∀ p n x, q ≠ .hear p n x) :
    rctrl (U.recor c g) cap E np nm s q = rctrl U cap E np nm s q := rstep_recor cap E np nm _ q h1 h2
end E2E.RO
