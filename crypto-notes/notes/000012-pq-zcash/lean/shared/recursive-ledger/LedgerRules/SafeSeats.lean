import LedgerRules.SafeEndStatement
/-! The clause of Hon.Safe on seats, with the message named. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {a : Nat} {F : Fam o P Hs}
/-- Under a shown nullifier of a named note, max(1, t) seats have a signature on one message m of the txid. At each seat, either a run listed under
    the seat's key signed m itself, agrees with the body and lists the note, or no run listed under that key signed m. -/
theorem Hon.Safe.seats {h : Hon W} {Ver J ch} (ok : h.Ok a F) (s : h.Safe o P Hs a Ver J ch) :
    ∀ x ∈ h.notes, x.1.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true → ∃ lo hi,
    let m := msgOf (val o) P (b.m o P) lo hi; let signed := fun k (r : (Nat × W) × W × SReq W) => r.1.2 = k ∧ r.2.2.tau = none ∧ r.2.2.msg o P = m
    Met x.2 fun k => Ver (k, m) ∧
    ((∃ r ∈ h.runs, signed k r ∧ r.2.1 = x.1.1.au ∧ Agree o P b r.2.2 ∧ x.1.2 ∈ r.2.2.acts true) ∨ ∀ r ∈ h.runs, ¬ signed k r) := fun x m l b mb g mg e =>
  let ⟨lo, hi, v, u⟩ := s.1.theft _ (mem_map_of_mem m) l b mb g mg e
  ⟨lo, hi, (v x m (ok.1 x m).2).imp fun _ v => ⟨v, Classical.or_iff_not_imp_left.2 fun n r mr q => n ⟨r, mr, q, u _ (mem_map_of_mem mr) q.2.1 q.2.2⟩⟩⟩
#print axioms Hon.Safe.seats
end LedgerRules.Safe
