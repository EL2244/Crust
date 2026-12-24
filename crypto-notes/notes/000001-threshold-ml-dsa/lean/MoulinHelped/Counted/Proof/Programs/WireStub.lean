import MoulinHelped.Counted.Proof.Programs.PlanMore
import MoulinHelped.Counted.Proof.Programs.WireTop
open Cost
noncomputable section
namespace MoulinHelped.Counted.Programs
open Shared.Games MoulinHelped Cost.Val
variable {G : Setup}
abbrev wirePrice : Price := ⟨265 * 2 ^ 40 + 2 ^ 18, 115200, 1, 1, 513, 2566⟩
abbrev refusedPrice : Price := ⟨16 * 2 ^ 34 + 2 ^ 14, 322, 0, 0, 156, 0⟩
theorem wire_open (k : Kit G) : Each k false (2 ^ 26) fun M E β π δ φ N u => ∀ (α : Type) (r : _root_.Cost.Rep α),
    CertTo' E δ M ByteMove.isOra N (wire k α) (realPort β ⟨max (wirePrice.at π φ) (refusedPrice.at π φ), 0, 0, 0⟩) (atop E (vaultPort β φ))
      (fun j _ => Wire.wires k β j)
      hostKeys r hostKeys r ((2 ^ 21 + π) * (G.n + 1)) (fun _ => u + 16) fun _ => u := by
  simpa only [Price.at, Nat.zero_mul, Nat.add_zero, Nat.one_mul] using Wire.certified k
theorem wire_cert (k : Kit G) : WireTwo k (2 ^ 26) 0 (2 ^ 21) wirePrice refusedPrice :=
  let ⟨M, h, H⟩ := wire_open k
  ⟨M, h, fun E β π _ δ g φ N u e α r => ⟨_, by simpa using H E β π δ g φ N u e α r⟩⟩
theorem Wire.wires.recs {k : Kit G} {β j : ℕ} {s : Wires G} {t : Val} (h : Wire.wires k β j s t) :
    many (_root_.Cost.both seat (_root_.Cost.both Wire.dig Wire.stored)) j s.stored (place 11 t) := many.le h.1.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2
end MoulinHelped.Counted.Programs
