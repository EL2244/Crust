import LowerBounds.Signer.Statement.Deadline
/-! # Deadlines for members who stay

The claim of `Statement/Deadline` asks that each member leaves for good. A finite pool of validators that fills the
committees of all epochs does not meet this, since some validator serves again and again. The claim below is for such
pools, in the same model. It asks nothing of who leaves or stops. It asks that a signature needs an item that is sent and
read within one term, as when shares are erased or old items are dropped at the end of a term. The network then delivers
every item, each after the terms of the committees named at its sending. If items still count after the term, members who
stay can sign in the end, and a control among the witnesses shows it. -/
noncomputable section
namespace LowerBounds.Signer.Deadline

variable {P : Type} (T : Terms P) (D : Design P) (S : Schedule P) (init : P → D.State)

/-- At tick `t` party `q` runs and reads an item of another party that is not prompt. It was sent after some committee
was named, and the term of this committee has not ended. -/
def ReadsInTerm (q : P) (t : ℕ) : Prop :=
  Runs D S init q t ∧ ∃ s p d m e, Arrived D S init t s p d m ∧ (d = some q ∨ d = none) ∧ p ≠ q ∧ D.prompt m = false ∧
    T.named e ≤ heightAt D S init s ∧ heightAt D S init t < T.stop e

/-- A signature needs such an item: in each fair run, some party reads one before a signature appears. -/
def NeedsInTerm (f : ℕ) : Prop :=
  ∀ S, Fair D S init f → ∀ t, Signed D S init t → ∃ q, ∃ u < t, ReadsInTerm T D S init q u

/-- The network holds each item that is not prompt until the terms of all committees named at its sending have ended. -/
def late : Schedule P := fun s _ _ => (sInf {t | ∀ e, T.named e ≤ T.height s → T.stop e ≤ T.height t} : ℕ)

/-- In a finite pool with a member in each committee, some member never leaves. For any pool, let votes and proposals
wait for nothing else. Then under `late` the premises on delivery are kept, every message and record arrives, prompt
items arrive at the next tick, and no party reads another item within a term. So no signature that needs one appears. -/
def Stay : Prop :=
  ∀ (P : Type) (T : Terms P),
    (Finite P → (∀ e, (T.committee e).Nonempty ∧ T.named e ≤ T.stop e) → ¬ T.AllLeave) ∧
    ∀ (D : Design P) (init : P → D.State) (f : ℕ), Unhindered T D init →
      let S := late T
      Fair D S init f ∧ (∀ s p d m, Sends D S init s p d m → ∃ t, Arrived D S init t s p d m) ∧
      (∀ s p d m, Sends D S init s p d m → D.prompt m → Arrived D S init (s + 1) s p d m) ∧
      (∀ q t, ¬ ReadsInTerm T D S init q t) ∧ (NeedsInTerm T D init f → ∀ t, ¬ Signed D S init t)

end LowerBounds.Signer.Deadline
