import Graupel.Keygen.Links.Statement.Tools
/-! # The secret streams under keys

A program X calls oracles O and reads secret streams on their inputs before the hash. In the real game each input is hashed, and
the stream is the PRF under a uniform key: one for each name of an honest pair's key, three for the coins of each party in each
session (early, dither and check), and the secret hk of each party. The key of the errors is a value under the dither key.
Three solvers tell the PRF from a random function under many keys, and one finds a collision of the hash. Each runs X once. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Function Common Common.Channels
variable (Λ : Tools) {O Q α : Type} {RO : O → Type} {R : Q → Type}

abbrev Reader (S D : Type) (RO : O → Type) := Prog (O ⊕ Λ.Secret S D) (Two RO (Tools.Secret.Ans Λ))
/-- The keys of coins: three for a party in a session, and hk. -/
abbrev Owned := Λ.Name × Party × Fin 3 ⊕ Party
variable {Λ}
def Tools.Drawn.hashed : Λ.Drawn Λ.Hist → Λ.Drawn Digest
  | .masks s i => .masks s i | .errors s i h => .errors s i (Λ.digest h) | .opening s i h x => .opening s i (Λ.digest h) x
  | .coinKey i h x => .coinKey i (Λ.digest h) x
/-- The program on hashed inputs. -/
def hashing (X : Reader Λ Λ.Name Λ.Hist RO α) : Reader Λ Digest Digest RO α := X.via fun
  | .inl y => .ask (.inl y) .ret
  | .inr (.inl y) => .ask (.inr (.inl (y.1, Λ.hashed y.2))) .ret
  | .inr (.inr y) => .ask (.inr (.inr y.hashed)) .ret
/-- A draw of coins, with the streams under the keys of coins left open. -/
def drawing : Λ.Drawn Digest → Prog (Q ⊕ Owned Λ × CoinInput) (Two R fun _ => Coins) Coins
  | .masks s i => .ask (.inr (.inl (s, i, 0), .masks)) .ret
  | .errors s i dg => .ask (.inr (.inl (s, i, 1), .errorKey dg)) fun y => .ret (Λ.own y.2.2.1 .errors)
  | .opening s i dg x => .ask (.inr (.inl (s, i, 2), .opening dg x)) .ret
  | .coinKey i handle x => .ask (.inr (.inr i, .coinKey handle x)) .ret
variable (X : Reader Λ Λ.Name Λ.Hist RO Prop)
/-- Coins come from keys, and the streams of pairs are left open. This is the solver for the keys of pairs. -/
def toPair : Prog (O ⊕ Λ.Paired Digest Digest) (Two RO fun _ => Lines) Prop := Prod.fst <$> ((hashing X).via fun
  | .inl y => .ask (.inl (.inl y)) .ret
  | .inr (.inl y) => .ask (.inl (.inr y)) .ret
  | .inr (.inr y) => drawing y).serve (underKeys Λ.own) fun _ => none
/-- The solver for the keys of coins. It draws the streams of pairs itself. -/
def toOwn : Prog (O ⊕ Owned Λ × CoinInput) (Two RO fun _ => Coins) Prop :=
  aside (fun _ : Λ.Paired Digest Digest => unif Lines) <| (hashing X).via fun
    | .inl y => .ask (.inl (.inl y)) .ret
    | .inr (.inl y) => .ask (.inr y) .ret
    | .inr (.inr y) => (drawing y).via fun z => .ask (.inl z) .ret
/-- The solver for the keys of errors, one for each session, party and digest. It draws all other streams itself. -/
def toErrors : Prog (O ⊕ (Λ.Name × Party × Digest) × CoinInput) (Two RO fun _ => Coins) Prop :=
  aside (Tools.Secret.dist Λ) <| (hashing X).via fun
    | .inl y => .ask (.inl (.inl y)) .ret
    | .inr (.inl y) => .ask (.inr (.inl y)) .ret
    | .inr (.inr y) => match y with
      | .errors s i dg => .ask (.inl (.inr ((s, i, dg), .errors))) .ret
      | y => .ask (.inr (.inr y)) .ret
/-- The histories whose digests the input reads. The name of a session is the digest of its empty history. -/
def Reads (h : Λ.Hist) : Λ.Secret Λ.Name Λ.Hist → Prop
  | .inl (_, _, _, .pad _ h') | .inl (_, _, _, .tag _ h') | .inr (.errors _ _ h') | .inr (.opening _ _ h' _) | .inr (.coinKey _ h' _) => h = h'
  | .inl (_, _, _, .point s h') | .inl (_, _, _, .encrypt s h') => h = h' ∨ h = (s, [])
  | .inl (_, _, _, .stored s) => h = (s, [])
  | .inr (.masks ..) => False
/-- The solver against the hash. It answers by a random function, takes two histories that it met with one digest, and walks both
chains back to the last inputs at which they differ. -/
def toHash : Prog O RO ((Λ.Name ⊕ Digest × (Λ.Past ⊕ Part)) × (Λ.Name ⊕ Digest × (Λ.Past ⊕ Part))) := do
  let (_, t) ← X.serve (keeps (Tools.Secret.dist Λ)) fun _ => none
  let Met (h : Λ.Hist) := ∃ x, t x ≠ none ∧ Reads h x
  pure (if e : ∃ p : _ × _, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ Λ.digest p.1 = Λ.digest p.2 then
    parting Λ.hash e.choose.1.1 e.choose.2.1 e.choose.1.2 e.choose.2.2 else (.inl default, .inl default))
variable (E : Env O RO)
/-- **The chance that X wins under keys.** -/
def keyed : ℝ := E.Pr (Prod.fst <$> (toPair X).serve (underKeys Λ.pair) fun _ => none)
/-- What the coins and the digests cost. -/
def coinTerms : ℝ := prfMany E Λ.own (toOwn X) + prfMany E Λ.own (toErrors X) + Common.collision E (fun y => pure (Λ.hash y)) (toHash X)
/-- **Under keys the secret streams are a random function of their inputs before the hash.** By definition keyed X E is the left side
plus the advantage of toPair X. -/
def Keys : Prop := ∀ (Λ : Tools) (O : Type) (RO : O → Type) (X : Reader Λ Λ.Name Λ.Hist RO Prop) (E : Env O RO),
  E.Pr (aside (fun _ => unif Lines) (toPair X)) ≤ E.Pr (aside (Tools.Secret.dist Λ) X) + coinTerms X E
end Graupel.Keygen.Links
