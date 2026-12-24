import Graupel.Keygen.Links.Statement.Keys
/-! # The keys of coins come from the secret hk and one fresh string

In Keys the three keys of a party's coins in a session are uniform. Here each is the PRF under hk on the fresh string of the run, the
name of the session and the name of the key, as section 3 of specs/moulin-unaided.md says. The program Y reads coins alone.

*Left out:* the nonce of a run, which the specification also takes from hk and the string, and the draws of rounds 0 to 22 and the seeds
of the KEM, which it takes from the same three keys. That one more input of the PRF does no harm is a guess. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Function Common Common.Channels
variable {Λ : Tools} {O : Type} {RO : O → Type}

/-- The PRF under hk, for the keys of runs and for coin keys. On the inputs of Tools it is that of Tools. -/
structure Rooted (Λ : Tools) where
  (F : Digest → Digest × Digest × Fin 3 ⊕ CoinInput → Coins) (agrees : ∀ k x, F k (.inr x) = Λ.own k x)
abbrev Drawer (Λ : Tools) (RO : O → Type) := Prog (O ⊕ Λ.Drawn Λ.Hist) (Two RO fun _ => Coins) Prop
variable (Φ : Rooted Λ) (Y : Drawer Λ RO)
/-- The game with the streams under hk left open. It draws one string for each run. This is the solver for the keys hk. -/
def rooted : Prog (O ⊕ Party × (Digest × Digest × Fin 3 ⊕ CoinInput)) (Two RO fun _ => Coins) Prop :=
  let key (s : Λ.Name) (i : Party) (a : Fin 3) (f : Digest → Coins) := Prog.ask (.inr (s, i)) fun st =>
    .ask (.inl (.inr (i, .inl (st, Λ.sid s, a)))) fun y => .ret (f y.2.2.1)
  aside (fun _ : Λ.Name × Party => unif Digest) <| Y.via fun
    | .inl z => .ask (.inl (.inl z)) .ret
    | .inr (.masks s i) => key s i 0 (Λ.own · .masks)
    | .inr (.errors s i h) => key s i 1 fun k => Λ.own (Λ.own k (.errorKey (Λ.digest h))).2.2.1 .errors
    | .inr (.opening s i h x) => key s i 2 (Λ.own · (.opening (Λ.digest h) x))
    | .inr (.coinKey i h x) => .ask (.inl (.inr (i, .inr (.coinKey (Λ.digest h) x)))) .ret
/-- **The game under the keys hk.** -/
def derived : Prog O RO Prop := Prod.fst <$> (rooted Y).serve (underKeys Φ.F) fun _ => none
/-- The solver for the keys of runs. It draws the coin keys itself. -/
def toRuns : Prog (O ⊕ Owned Λ × CoinInput) (Two RO fun _ => Coins) Prop :=
  aside (fun _ : Λ.Drawn Digest => unif Coins) <| Y.via fun
    | .inl z => .ask (.inl (.inl z)) .ret
    | .inr (.coinKey i h x) => .ask (.inr (.coinKey i (Λ.digest h) x)) .ret
    | .inr y => (drawing y.hashed).via fun z => .ask (.inl z) .ret
/-- The same program, as Keys reads it. -/
def Drawer.reader : Reader Λ Λ.Name Λ.Hist RO Prop := Y.via fun | .inl z => .ask (.inl z) .ret | .inr y => .ask (.inr (.inr y)) .ret
/-- Three advantages against the PRF, a collision of the hash, and two equal strings among n draws. -/
def rootTerms (E : Env O RO) (n : ℕ) : ℝ := prfMany E Φ.F (rooted Y) + prfMany E Λ.own (toRuns Y) + prfMany E Λ.own (toErrors Y.reader) +
  Common.collision E (fun y => pure (Λ.hash y)) (toHash Y.reader) + n ^ 2 / 2 ^ 512
/-- **Under the keys hk the coins are a random function of their inputs before the hash**, and each solver calls its challenge n times
and the oracles k times at most. -/
def Derives : Prop := ∀ (Λ : Tools) (O : Type) (RO : O → Type) (Φ : Rooted Λ) (Y : Drawer Λ RO) (E : Env O RO) n, Law.Calls Sum.isRight Y n →
  E.Pr (derived Φ Y) ≤ E.Pr (aside (fun _ => unif Coins) Y) + rootTerms Φ Y E n ∧ ∀ k, Law.Calls Sum.isLeft Y k →
  (Law.Calls Sum.isLeft (rooted Y) k ∧ Law.Calls Sum.isRight (rooted Y) n) ∧
  (Law.Calls Sum.isLeft (toRuns Y) k ∧ Law.Calls Sum.isRight (toRuns Y) n) ∧
  (Law.Calls Sum.isLeft (toErrors Y.reader) k ∧ Law.Calls Sum.isRight (toErrors Y.reader) n) ∧ Law.Calls (fun _ => true) (toHash Y.reader) k
end Graupel.Keygen.Links
