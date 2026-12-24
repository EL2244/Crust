import LedgerRules.NoExpirySender
/-! The sender with no expiry, from an empty chain: a run that pays, and the retry that the rule refuses. -/
namespace LedgerRules.ChainCircuits.PaymentProtocol
open List
variable {g fin : Nat}

def start : Sx := ⟨[], 0, [], [], []⟩

def first : Pl := ⟨1, 10, 1, [100]⟩
def retry : Pl := ⟨2, 10, 1, [100, 101]⟩
def second : Pl := ⟨3, 11, 2, [102]⟩

/-- The moves allow a payment, a retry that shares its input, and a second payment; the retry and the second are mined. -/
theorem pays : ∃ t, Rx 2 100 start t ∧ t.c = [[retry, second]] ∧ first ∈ t.all :=
  ⟨_, .snoc (.snoc (.snoc (.snoc .nil
      (.draw (p := first) (by decide) (by decide) (by decide) (by decide)))
      (.draw (p := retry) (by decide) (by decide) (by decide) (by decide)))
      (.draw (p := second) (by decide) (by decide) (by decide) (by decide)))
      (.ext (k := []) (old := []) (new := [[retry, second]]) rfl (by decide) (by decide) (by decide) (by decide)),
    rfl, by decide⟩

/-- A retry on other inputs is not a move, whether it keeps the act or the number. -/
theorem refuses (p : Pl) (i : p.ins = [200]) (h : p.act = first.act ∨ p.num = first.num) :
    ¬ Mx g fin { start with all := [first], bk := [first] } { start with all := [p, first], bk := [p, first] } := by
  intro m
  generalize e : ({ start with all := [p, first], bk := [p, first] } : Sx) = u at m
  cases m with
  | draw _ n _ a =>
    obtain ⟨-, -, e, -⟩ := Sx.mk.inj e
    obtain rfl := (cons.inj e).1
    rcases h with h | h
    · simpa [Pl.meets, first, i] using a first (by simp) h.symm
    · rcases n with n | n
      · simp [h, first] at n
      · simpa [Sx.busy, Pl.meets, first, i, h] using n.2.2
  | settle => simp [start] at e
  | kill => simp [start] at e
  | ext => simp [start] at e

/-- The network alone would mine such a retry beside the first payment, so the theorem needs the sender's rule. -/
theorem careless : Mx g fin { start with all := [⟨2, 10, 1, [200]⟩, first] } { start with all := [⟨2, 10, 1, [200]⟩, first], c := [[⟨2, 10, 1, [200]⟩, first]] } :=
  .ext (k := []) (old := []) (new := [[⟨2, 10, 1, [200]⟩, first]]) rfl (Nat.zero_le _) (Nat.zero_le _) (by decide) (by decide)
end LedgerRules.ChainCircuits.PaymentProtocol
