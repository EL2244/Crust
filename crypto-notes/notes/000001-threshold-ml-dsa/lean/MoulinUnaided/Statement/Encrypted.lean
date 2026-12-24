import MoulinUnaided.Statement.EchoTags
/-! # Dealt points under Encrypt

An input names the session, the dealer and the receiver, which are both honest and share a random function. The dealer
adds the stream to its point. The coordinator returns the sum of what was sent to a receiver, or any other value, and the
receiver takes off the streams. In the ideal form a ciphertext is a uniform string that is drawn without the point, and the
receiver gets the sum of the points with an error that the ciphertexts and the coordinator's value fix. -/
noncomputable section
namespace MoulinUnaided.EngineWire.Seals
open Common Classical Function
variable {X M : Type} [AddCommGroup M] [Fintype M]

inductive Call (X M : Type) | encrypt (x : X) (m : M) | receive (l : List X) (sum : M)
/-- Takes `f` of the entries at the inputs of the list off `sum`. New entries are drawn from `μ`. -/
def less {Y : Type} (μ : PMF Y) (f : Y → M) : List X → M → (X → Option Y) → PMF (M × (X → Option Y))
  | [], sum, T => .pure (sum, T)
  | x :: l, sum, T => (value μ T x).bind fun r => less μ f l (sum - f r.1) r.2
/-- The table holds the streams. -/
def real : Call X M → (X → Option M) → PMF (M × (X → Option M))
  | .encrypt x m, T => (value (unif M) T x).map fun r => (m + r.1, r.2)
  | .receive l sum, T => less (unif M) id l sum T
/-- The table holds each ciphertext with its point. A second use of an input shows the difference of the points, as it
does in the real form. -/
def ideal : Call X M → (X → Option (M × M)) → PMF (M × (X → Option (M × M)))
  | .encrypt x m, T => (value ((unif M).map (·, m)) T x).map fun r => (r.1.1 + (m - r.1.2), r.2)
  | .receive l sum, T => less ((unif M).map (·, 0)) (fun y => y.1 - y.2) l sum T
/-- **Encrypt.** No program tells the two apart. -/
def Claim : Prop := ∀ (X M α : Type) [AddCommGroup M] [Fintype M] (A : Prog (Call X M) (fun _ => M) α),
  (lawWith real A fun _ => none).map Prod.fst = (lawWith ideal A fun _ => none).map Prod.fst
end MoulinUnaided.EngineWire.Seals
