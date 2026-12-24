import Graupel.Turns.Whole.Statement.Costs
/-! # Graupel with tokens and by turns: a PRF that reads all sizes from one stream

A PRF such as KMAC can read a token and a pad on z from a stream whose input holds neither the size T of the crew nor the
guard g. The first claim leads from pairPrf to the problem of such a PRF, for classical adversaries. It costs one more
term on collisions and a term in δ, the distance of one answer from the uniform law. The bounds on forgery leave these
terms out. They enter once with no approvers and twice with approvers.

A stream here is one value, such as a string of bytes of a fixed length. No claim applies the first claim to KMACXOF256 and a reader in code. The reduction
asks for whole strings, and no claim counts the work of reading them or takes the step from many keys to one. The quantum
bounds have no row for streams in Lifted. -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Common Common.Threshold

/-- The input of the stream: T and g are dropped, and Graupel's own pad on z has the input of the new one. -/
def plain : PrfInput ⊕ Keyed → PrfInput ⊕ Keyed
  | .inr (.token i string _ c) => .inr (.token i string 0 c)
  | .inr (.pad i j _ c) | .inl (.pad i j .response c) => .inr (.pad i j 0 c)
  | x => x
def strip (c : PairCall) : PairCall := (c.1, plain c.2)
/-- The streams G under independent uniform keys, one for each pair, or independent streams of the laws ν. The problem is
meant for callers that ask stripped inputs alone. Two inputs that differ in T alone win it at streams G that do not read T. -/
def streamPrf {V : PairCall → Type} (ν : (z : PairCall) → PMF (V z)) (G : Key → (z : PairCall) → V z) : Bool → Game Unit V Bool
  | true => .on (Z := Empty) (V := Nothing) (fun e => e.elim) (((), ·) <$> sample (unif (Party × Party → Key)))
      (fun z K => pure (G (K z.1) z, K)) fun b _ => pure b
  | false => .on (V := V) ν (pure ((), ())) (fun z u => (·, u) <$> call z) fun b _ => pure b
/-- No test tells p from p' by more than δ. -/
def Close {α : Type} (p p' : PMF α) (δ : ℝ) : Prop :=
  ∀ f : α → PMF Bool, |((p.bind f) true).toReal - ((p'.bind f) true).toReal| ≤ δ
/-- Let the PRF read each answer from the stream G on the stripped input, and let each answer that is read from an ideal
stream lie within δ of the uniform law. Then the same reduction plays against the streams, with at most 2 ^ 13 M calls, all on
stripped inputs. -/
def OnStreams : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (α : Type) (win : Goal (scheme F Z) α)
  (A : Adversary F Z α) (qH M : ℕ) (V : PairCall → Type) (ν : (z : PairCall) → PMF (V z)) (G : Key → (z : PairCall) → V z)
  (read : (c : PairCall) → V (strip c) → c.Ans) (δ : ℝ), Bounded F Z A qH M → (∀ c k, F.prf k c.2 = read c (G k (strip c))) →
  (∀ c, Close ((ν (strip c)).map (read c)) (PairCall.dist c) δ) →
  let B := ((toPairPrf F Z C win).run A ()).via fun c => read c <$> call (strip c)
  advPairPrf F Z C win A ≤ advantage (streamPrf ν G) B + advCollision F Z C A + 2 ^ 14 * M * δ ∧ Asks B (2 ^ 13 * M) ∧
    Law.Calls (fun z => strip z ≠ z) B 0
/-- Such streams exist, with δ = 0. In the example the tokens for crews of two and of three begin with the same value. The claim
does not speak of the pads on z. -/
def StreamsMet : Prop := ∃ (V : PairCall → Type) (ν : (z : PairCall) → PMF (V z)) (read : (c : PairCall) → V (strip c) → c.Ans),
  (∀ c, (ν (strip c)).map (read c) = PairCall.dist c) ∧ ∀ k i s x (v : V (k, .inr (.token i s 0 x))),
    read (k, .inr (.token i s 2 x)) v ⟨0, by decide⟩ = read (k, .inr (.token i s 3 x)) v ⟨0, by decide⟩
/-- Uniform strings of bytes serve as streams, with δ = 2 ^ (-400). The claim bounds no length and gives no PRF. -/
def BytesMet : Prop := ∃ (L : PairCall → ℕ) (read : (c : PairCall) → (Fin (L (strip c)) → Fin 256) → c.Ans),
  ∀ c, Close ((unif (Fin (L (strip c)) → Fin 256)).map (read c)) (PairCall.dist c) (1 / 2 ^ 400)
end Graupel.Turns.Whole
