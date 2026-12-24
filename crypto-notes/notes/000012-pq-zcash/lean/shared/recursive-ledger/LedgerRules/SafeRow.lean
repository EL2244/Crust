import LedgerRules.SafeEndStatement
/-! The authority fact of a row signer, for any end on words (a premise of dev_rows; wide: a run may sign any cell of its range). -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (d : Nat)
/-- max(1, t) distinct places of p have Q on their leaf (key, tk); tk = the token key of the either-order option -/
def MetL (p : Quo W) (Q : W × W → Prop) : Prop := ∃ s : List Nat, s.Nodup ∧ s ≠ [] ∧ p.t.toNat ≤ s.length ∧ ∀ i ∈ s, ∃ k, p.ks[i]? = some k ∧ Q k
/-- the cells that a run may sign -/
def May (wide : Bool) (q : SReq W) (j : Nat) : Prop := if wide then q.lo ≤ j ∧ j < q.hi else j = q.lo
/-- under avk z.1 each of max(1, t) places has a row under its tk on a cell, and every run that may sign this cell has the message z.2 -/
def SgR (wide : Bool) (Row : SPub W U → W → Prop) (D : List (Call W)) (z : W × W) : Prop := ∀ p : Quo W, polQ o d 1 p ⊆ D → p.au o d = z.1 →
  MetL p fun k => ∃ x, Row x k.2 ∧ ∀ q j, (∃ au ks, Dev o P D au q ks) ∧ q.cells ≠ [] → May wide q j → q.hd.spub o P j = x → z.2 = q.msg o P
variable {o P d}
omit [DecidableEq W] in
theorem MetL.imp {p : Quo W} {Q Q'} (h : MetL p Q) (g : ∀ k, Q k → Q' k) : MetL p Q' := let ⟨s, a, b, c, e⟩ := h; ⟨s, a, b, c, fun i m => (e i m).imp fun _ x => ⟨x.1, g _ x.2⟩⟩
theorem WitClean.weak {Hs} {F : Fam o P Hs} {Sg Sg' ch D D2} (g : ∀ x, Sg x → Sg' x) : WitClean F Sg ch D D2 → WitClean F Sg' ch D D2 :=
  fun ⟨n, c, Z, e, k, l⟩ => ⟨n, c, Z, e, { k with body := fun z m => (k.body z m).imp_left (·.weak g) }, l⟩
end LedgerRules.Safe
