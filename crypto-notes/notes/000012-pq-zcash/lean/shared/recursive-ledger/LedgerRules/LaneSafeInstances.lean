import LedgerRules.LaneAccountExample
import LedgerRules.SafeNonVacuity
/-! The account story on the built lane, in the kernel, at small sizes: pool and lane both use the toy hash mix. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List Fam
set_option maxRecDepth 100000
abbrev FMix := Fam.const (quorum 2 2) (NS kit4) kit4.ok
def tMix : BT W4 × BT W4 := eval% tabK kit4.o.H kit4.o FMix
theorem allK_mix : AllK kit4.o.H kit4.o FMix := resK' (t := tMix.1) (u := tMix.2) (by decide +kernel) (by decide +kernel)
/-- LaneSafe holds on a chain of seven blocks with a deposit from a two-key policy, a mint and a withdrawal, and the pool's counter ends at 131 -/
theorem laneSafe_mix : ∃ B Sh ls ch st, LaneSafe kit4.o P0 (cf kit4.o.H) ((cf kit4.o.H).lim B) Sh ls ch st ∧ ch.length = 7 ∧ counter ch = 131 ∧ Sh.length = 2 ∧
    ∃ y ∈ lblks kit4.o P0 ls ch, ∃ x ∈ (TransparentLane.reads ((cf kit4.o.H).lim B)).secs y, (eP kit4.o.H).id ∈ (TransparentLane.reads ((cf kit4.o.H).lim B)).ids x.1 :=
  let ⟨s, e, p, st, r⟩ := allK_mix
  ⟨_, _, _, _, _, r.lane, by
    have : (accK kit4.o.H kit4.o FMix).all (·.ch.length == 7) = true := by decide +kernel
    rw [e] at this; exact beq_iff_eq.1 this, p.2.2.2.2.2.1, rfl, p.2.1.1⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.allK_mix
#print axioms LedgerRules.Safe.Demo.laneSafe_mix
