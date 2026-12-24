import HelpedWhiteout.Statement.Book
/-! # What holds in each state that the machine reaches with all rules -/
noncomputable section
namespace HelpedWhiteout.Book
open Classical Finset Function
variable {n : ℕ} {D ι X Y : Type} (B : Board n) (s : State n D ι X Y)

/-- The first ledger is no smaller than the second. -/
def Ledger.Above (a b : Ledger n D ι) : Prop := (∀ j, b.U j ≤ a.U j) ∧ b.O ⊆ a.O
/-- Party `i` has dealt the batch. -/
def State.Did (i : Fin n) (b : Batch n D ι) : Prop := ∃ sv o, .dealt i b sv o ∈ s.log
structure Inv : Prop where
  honest : ∀ p a, s.procs p = some a → a.i ∉ B.C
  nonce : ∀ p a x, s.procs p = some a → a.nonce = some x → .hello a.i x ∈ s.log ∧ (∀ b, s.Did a.i b → b.nonce a.i ≠ x) ∧
    ∀ p' a', s.procs p' = some a' → a'.i = a.i → a'.nonce = some x → p' = p
  dealt : ∀ i b sv o, .dealt i b sv o ∈ s.log → i ∉ B.C ∧ i ∈ b.M ∧ B.Shape b.toOrder ∧ B.Room b.toOrder ∧
    .hello i (b.nonce i) ∈ s.log ∧ sv.head? = some ⟨b.led.U, insert b.triple b.led.O⟩ ∧ b.led.Above (sv.tail.headD .empty)
  apart : ∀ i b j b', s.Did i b → s.Did j b' → b'.rid = b.rid → b' = b
  once : ∀ i b sv o sv' o', .dealt i b sv o ∈ s.log → .dealt i b sv' o' ∈ s.log → sv = sv' ∧ o = o'
  held : ∀ p a rid h, s.procs p = some a → a.held rid = some h → h.b.rid = rid ∧ s.Did a.i h.b ∧
    (∀ p' a', s.procs p' = some a' → a'.i = a.i → a'.held rid ≠ none → p' = p) ∧
    (h.ready → ∀ j ∈ (h.b.M \ h.b.S) \ B.C, s.Did j h.b) ∧ (∀ rep, .closed a.i rid rep ∉ s.log) ∧
    ∀ k t, h.token k = some t → a.i ∈ h.b.S ∧ k < h.b.K ∧
      (t.bound = none → ∀ b msg rq, .bound a.i b msg rq ∈ s.log → rq.rid = rid → rq.k ≠ k) ∧
      ∀ rq, t.bound = some rq → rq.rid = rid ∧ rq.k = k ∧ t.cm = rq.L a.i ∧ ∃ msg, .bound a.i h.b msg rq ∈ s.log
  bound : ∀ i b msg rq, .bound i b msg rq ∈ s.log → s.Did i b ∧ i ∈ b.S ∧ rq.rid = b.rid ∧ rq.k < b.K ∧
    (∀ j ∈ (b.M \ b.S) \ B.C, s.Did j b) ∧ ∀ b' msg' rq', .bound i b' msg' rq' ∈ s.log → rq'.rid = rq.rid → rq'.k = rq.k → rq' = rq
  sure : ∀ i b, .sure i b ∈ s.log → Dealt B s.log b
/-- Modules BookInv. -/
def Facts : Prop := ∀ (n : ℕ) (D ι X Y : Type) (B : Board n) (s : State n D ι X Y), Reach B all s → Inv B s
end HelpedWhiteout.Book
