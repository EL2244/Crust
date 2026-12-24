import AuthorizationDebts.ForgeryAndSupply
/-! A 2-of-3 account of the prototype, with seats of kinds W, W and H. A test in its `device.rs` compares the first six definitions with what its devices make. -/
namespace LedgerRules.RecursiveRows.WideDebts.Prototype
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.PrunedWindows LedgerRules.Safe List
def chid : W4 := ⟨8907948279173692782, 12611823981365463931, 17578339714442516188, 4438065298588769690⟩
def hv : W4 := ⟨14122126003301844633, 6153380961247839104, 10862075184885035471, 6523407303403359014⟩
def word : W4 := ⟨10940912857162259865, 4577857264411421155, 9867546004927889266, 12170956022964691398⟩
def seat0 : Mem W4 := (⟨5133659928933231462, 7725938829928231700, 10931535087573983141, 13671741716124006555⟩, some ⟨13866678314844609091, 16253886428408544899, 12411202066526374318, 11243293181734672309⟩, ⟨12299193759816686327, 14593274957552309931, 8128056425405963807, 5758897853452261801⟩)
def seat1 : Mem W4 := (⟨5892709135114754198, 15775305193082897463, 3960093839450482680, 8087188087583670740⟩, some ⟨1394352383466962806, 3984202142461812570, 16191941933003241135, 16605161962159849038⟩, ⟨17778132543428562909, 14335044307763739071, 428768386695515289, 9948313212999157164⟩)
def seat2 : Mem W4 := (⟨8848596655943707210, 2430837944900672887, 5134541188704455344, 15945973960024975609⟩, none, ⟨7032883631770828671, 13869738059304177565, 6596500745409650028, 16551545864801555893⟩)
/-- the hash of the theorems for a chain, on the test network -/
def o : Ops W4 := opsQuad 1 chid .z
/-- no seat is bad -/
def pol : Pol W4 := ⟨2, [seat0, seat1, seat2], hv, fun _ => true⟩
/-- With BLAKE3, the model's word for the account is the prototype's. -/
theorem same_word : (pol.quo o).au o 4 1 = word := by decide +kernel
/-- Its enrollment calls are clean. -/
theorem clean : NC o.H (zero o) (pol.calls o 4 1) := ⟨by decide +kernel, by decide +kernel⟩
/-- So the conclusion of Ev.sound asks for an approval by seat 0 or seat 2, whatever the holder of seat 1 signs. -/
theorem second_seat {X D Q g} (c : pol.calls o 4 1 ⊆ D) (h : Auth o 4 1 X D Q (word, g)) : Appr o X D Q g seat0 ∨ Appr o X D Q g seat2 := by
  obtain ⟨s, nd, -, l, k⟩ := h pol c same_word
  refine Classical.byContradiction fun n => ?_
  have one : ∀ i ∈ s, i = 1 := fun i m => by
    obtain ⟨x, e, q⟩ := k i m
    match i, e with
    | 0, e => cases e; exact (n (.inl (q rfl))).elim
    | 1, _ => rfl
    | 2, e => cases e; exact (n (.inr (q rfl))).elim
    | _ + 3, e => cases e
  match s, nd, l, one with
  | [], _, l, _ | [_], _, l, _ => exact absurd l (by simp [pol])
  | x :: y :: _, nd, _, one => cases one x (.head _); cases one y (.tail _ (.head _)); simp at nd
end LedgerRules.RecursiveRows.WideDebts.Prototype
#print axioms LedgerRules.RecursiveRows.WideDebts.Prototype.clean
#print axioms LedgerRules.RecursiveRows.WideDebts.Prototype.second_seat
