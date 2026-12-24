import LowerBounds.Rounds.Statement.Balance
/-! # The balance of SampleInBall at the three parameter sets

`Levels` takes balanced challenges as a premise at ML-DSA-44, -65 and -87. This file states `Statement/Balance` for each
set `p`, on hash values of $\lambda/4$ bytes. The share of hash values whose stream runs out must be small beside $1/B$, since
all of them go to one challenge. At ML-DSA-87 the least bound of Appendix C, 221 bytes, leaves a share near $0.48/B$, and
the balance fails. It holds from 230 bytes on. -/
noncomputable section
namespace LowerBounds.Rounds.Sets
open Common Fips204 LowerBounds.Oracle
attribute [local irreducible] challenges

/-- The hash values $\tilde{c}$ of the set `p`. -/
abbrev Hash (p : Params) := Str (p.lambda / 4)
/-- The challenges of the set `p`. -/
abbrev Chal (p : Params) := {c : Fin 256 → ℤ // c ∈ challenges p.tau}

/-- The hash functions `X`, except that each input of the length of a hash value is answered by its row of the table `G`. -/
def withStream (p : Params) {n : ℕ} (X : Xof) (G : Hash p → Fin n → Fin 256) : Xof where
  H x i := if h : x.length = p.lambda / 4 then stream (G ⟨x, h⟩) i else X.H x i
  G := X.G

/-- The challenge of a hash value, or `c₀` if SampleInBall runs out of its stream. -/
def chalOf (p : Params) (X : Xof) (b : Bound) (c₀ : Chal p) (y : Hash p) : Chal p :=
  match sampleInBall p X b y.1 with
  | some c => @dite _ (c.get ∈ challenges p.tau) (Classical.propDecidable _) (fun h => ⟨c.get, h⟩) fun _ => c₀
  | none => c₀

/-- The verifier of the set `p` under the key `pk` as a `Format` with no failed challenge. -/
def ballFmt (p : Params) (X : Xof) (b : Bound) (c₀ : Chal p) (pk : Bytes) :
    Format (Str (w1Len p)) (Hash p) (Chal p) Bytes where
  chal := chalOf p X b c₀
  commit c rest := ((stock p X b pk).commit (some (Vector.ofFn c.1)) rest).bind fun w =>
    if h : w.length = w1Len p then some ⟨w, h⟩ else none

/-- The least bound on the stream in these claims: 230 bytes at ML-DSA-87, and the 221 of Appendix C at the other sets. -/
def cap (p : Params) : ℕ := if p.tau = 60 then 230 else 221

/-- **Balance.** At each set, with `cap p` $\le$ `b.ball` $\le n$, all tables but a share $2^{-1000}$ give the balance that
`Level` asks for. -/
def Balance : Prop :=
  ∀ p, Stock p → ∀ (X : Xof) (b : Bound) (n : ℕ) (c₀ : Chal p) (pk : Bytes), cap p ≤ b.ball → b.ball ≤ n →
    1 - 1 / 2 ^ 1000 ≤ pr fun G : Hash p → Fin n → Fin 256 =>
      (ballFmt p (withStream p X G) b c₀ pk).Balanced (0.999 / ballSize p.tau) (1.001 / ballSize p.tau)

/-- **A stream runs out rarely,** with chance at most $2^{-18}/B$ for each hash value, and $2^{-73}/B$ from 256 bytes on. -/
def RunsOut : Prop :=
  ∀ p, Stock p → ∀ (X : Xof) (b : Bound) (n : ℕ) (y : Hash p), cap p ≤ b.ball → b.ball ≤ n →
    let r := pr fun G : Hash p → Fin n → Fin 256 => sampleInBall p (withStream p X G) b y.1 = none
    r * ballSize p.tau ≤ 1 / 2 ^ 18 ∧ (256 ≤ b.ball → r * ballSize p.tau ≤ 1 / 2 ^ 73)

/-- **The formats agree where the stream suffices.** If Algorithm 8 accepts a signature on `μ`, it is valid in `ballFmt` on
the row `H μ`. If it is valid there, and SampleInBall does not run out of the stream of its hash value, Algorithm 8
accepts it. -/
def Ties : Prop :=
  ∀ p, Stock p → ∀ (X : Xof) (b : Bound) (c₀ : Chal p) (pk rest : Bytes) (H : Str 64 → Str (w1Len p) → Hash p)
    (mu : Str 64) (ct : Hash p),
    (verifyMu p (patch p X H) b pk mu.1 (ct.1 ++ rest) = some true → (ballFmt p X b c₀ pk).Valid (H mu) (some (ct, rest))) ∧
    ((ballFmt p X b c₀ pk).Valid (H mu) (some (ct, rest)) → sampleInBall p X b ct.1 ≠ none →
      verifyMu p (patch p X H) b pk mu.1 (ct.1 ++ rest) = some true)

/-- The same for an output that lands at a point, between `stockFin` and `ballFmt`. -/
def Lands : Prop :=
  ∀ p, Stock p → ∀ (X : Xof) (b : Bound) (c₀ : Chal p) (pk : Bytes) (R : Str (w1Len p) → Hash p)
    (o : Option (Hash p × Bytes)) (w : Str (w1Len p)),
    ((stockFin p X b pk).Lands R o w → (ballFmt p X b c₀ pk).Lands R o w) ∧
    ((ballFmt p X b c₀ pk).Lands R o w → sampleInBall p X b (R w).1 ≠ none → (stockFin p X b pk).Lands R o w)

end LowerBounds.Rounds.Sets
