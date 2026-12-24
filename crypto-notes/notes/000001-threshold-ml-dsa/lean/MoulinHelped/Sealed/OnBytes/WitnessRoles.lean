import MoulinHelped.Sealed.OnBytes.Statement
/-! # Controls on roles and pads in the sealed game of helped Moulin on bytes

They read single steps of the process, for any formats. No run shows them, and none shows a loss where a guard is missing. A six-round phase that ends with no fault has no control. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sessions
open Moulin.Engine (nth)

/-- A helper with a live and ready batch passes a request for six rounds, with no approval, to the step that opens the phase, which may still refuse. It refuses a request for four. A signer refuses both kinds on a request that it has not approved. -/
def Roles : Prop := ∀ (G : Setup) (V : Type) (a : Proc G) i (D : Form G V) l armed k r,
  (i ∉ a.t.signers → (a.live → ready a.memory → a.take i D l [] (.sign k r) = a.sign i D l k r) ∧ a.take i D l armed (.fast k r) = pure none) ∧
  (i ∈ a.t.signers → r ∉ armed → a.take i D l armed (.sign k r) = pure none ∧ a.take i D l armed (.fast k r) = pure none)
/-- The deposit asks for its pad over the holders alone. At each table, over one set, on one context and with one key for each pair, the pads that the parties get add up to 0. -/
def Cancel : Prop := ∀ (G : Setup) (V : Type), (∀ (a : Proc G) i (D : Form G V),
    Law.Calls (fun | Want.deposit _ _ s => decide (s ≠ a.t.holders) | _ => false) (a.deposit i D) 0) ∧
  ∀ (g : (z : Oracle G) → Oracle.Ans G z) (K : Party G × Party G → Dig) (hedge : Party G → Dig) rid v s, ∃ y : Party G → Vals,
    (∀ i, fixed g (Want.real i (fun j => K (pairOf i j)) (hedge i) (.deposit rid v s)) = .pure (y i)) ∧ ∑ i ∈ s, y i = 0 ∧
    ∀ i j, others s i = [j] → i < j → y i = nth (g (.inr (.keyed (K (i, j)) (.pad v (i, j)))) : Lane)
end MoulinHelped.Sealed.OnBytes
