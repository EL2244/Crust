import AccountVoids.ByteMachine
import AccountVoids.WalletStrangers
/-! Prog of PlaysOnBytes, for targets with a left inverse. -/
namespace LedgerRules.VoidMachine.TermBytes
def Prog (D : Design) : Prop := ∀ S : Src, ∃ _ : CM (D Term S.o) fun t => D t.W t.o, Laws (D Term S.o)
open ChainCircuits in
theorem progs {Z : Par} (hv : Z.vt = .empty) (two Kc) : Prog (design Z two Kc) ∧ Prog (designS Z two Kc) ∧ (∀ em, Prog (designV Z two Kc em)) ∧
    ∀ em cap, Prog (node Z (hGap Z two Kc) em cap) :=
  have : Emp Z := ⟨hv⟩; ⟨fun _ => ⟨_, lawsK⟩, fun _ => ⟨_, lawsS⟩, fun _ _ => ⟨_, lawsV⟩, fun _ _ _ => ⟨_, lawsN⟩⟩
end LedgerRules.VoidMachine.TermBytes
