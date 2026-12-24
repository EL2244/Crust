import ExactSeeds.Statement.Online
/-! # Two further claims on the online game: honest runs that carry kept parts, and the reduction's calls of the hash -/
noncomputable section
namespace ExactSeeds.Online
open Classical Common
open LowerBounds.Exact (law fixedHash)

/-- An honest run of at most `n` attempts on one message, which gives the first release. An attempt that ends at the marks of
its low part hands its kept part to the next attempt, if the setting carries. -/
def signing {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes)
    (named : Vec 6 ℤ) : ℕ → Option (Vec 3 ℤ) → Prog Q R (Option Sig)
  | 0, _ => pure none
  | n + 1, old => do
    let k ← old.elim (sample (nonce 3)) pure
    let y := join k (← sample (nonce 2))
    let m ← sample (unif Gate)
    let w := A.app (modq y)
    let (_, c) ← challengeOf hash mu (tops w)
    (← honest hash S.σ S.B A s mu y fun i => (m i).val + named i).elim
      (signing hash S A s mu named n (if S.carry ∧ ¬ S.σ.low.Clear (leakW w (scale c s.2)) then some k else none))
      fun σ => pure (some σ)
/-- **The distribution, with carried parts.** With no lie, the result of a run of `n` attempts lies within
`(0.195356 δ + ε_w + 2 ε_k)/p` of the result of the stock signer with `n` passes, where `p` is the chance that a stock pass
signs. The bound does not grow with `n`, and `ε_k` drops if nothing is carried. The run is on one message and starts on a new
nonce. `Further.Joint` treats kept parts that pass to other messages, and many releases together. A lower bound on `p` is a
premise on the key and the hash (`Further.Close`). `Further.Tie` shows that the game releases what `signing` gives. -/
def Carried : Prop := ∀ (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes) (named : Vec 6 ℤ) (n : ℕ),
  size s.1 ≤ 4 → size s.2 ≤ 4 → (∀ k, 0 ≤ named k ∧ named k ≤ S.f * 1023) →
  let stock := Stock.attempt (fixedHash H) 55 A s mu
  ((law stock).toOuterMeasure {x | x ≠ none}).toReal *
      statDist (law (signing (fixedHash H) S A s mu named n none)) (law (firstSome stock n)) ≤
    0.195356 * S.σ.delta + wide S.B A + if S.carry then 2 * kept A else 0
/-- Where one hash value costs one call, the reduction makes at most `600 L + 1442` oracle calls for each attempt, beside
the forger's own. This is the worst case, 489,242 calls at 814 passes. The security claims are stated for fixed functions,
where the hash costs no call and this count is empty. The count has content in a world with oracles, for which this folder
claims no security. It reads the same program in both. -/
def Hashes : Prop := ∀ (W : World) (S : Setting) (L N n : ℕ) (B : Forger W), (∀ x, (W.hash x).Calls (fun _ => true) 1) →
  Starts W B N → (∀ pk, (B pk).Calls Sum.isLeft n) → ∀ pk, (toStock W S L B pk).Calls Sum.isLeft ((600 * L + 1442) * N + n)
end ExactSeeds.Online
