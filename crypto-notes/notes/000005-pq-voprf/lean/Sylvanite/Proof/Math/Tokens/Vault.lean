import Meta.Num
import Sylvanite.Spec.Math.Tokens.Vault
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Tokens.Machine
/-!
The reductions of unlinkability built on the vault: the adversary against request privacy, the laws the vault needs of
the scheme, and the statement of its bound. The vault and the clients as one party, and the statements of the hops
between the games.
-/
open ENNReal
namespace Sylvanite.Tok.Vault
open Final Final.Model Final.Scheme Client

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- The left side of each call, with the outputs in view. -/
def left : Cli Sides → Cli (List Bytes)
  | .load l => .load l
  | .start k t x => .start k t x.1
  | .finish j r => .finish j r

/-- The adversary against request privacy: real inputs on the left, zeros on the right. -/
noncomputable def toPriv (lim : ℕ∞) (b : Bool) (A : VAdv M Leak Bool) : M.Adv (Cli Sides) (Cli.Ans Leak) Bool :=
  Prod.fst <$> wrap (vault S true lim b) A ({}, ())

/-- What the vault needs of the scheme under `H`. -/
structure Laws (H : ∀ q, R q) : Prop where
  fn : ∀ pk r t x, ∃ o, Gives H (S.fn pk r t x) o
  validate : ∀ pk r l ck, May H (S.validate pk (some r)) (l, some ck) → S.cref ck = r
  stored : ∀ sh r l ck, May H (S.stored sh r) (l, some ck) → S.cref ck = r
  finalize : ∀ st resp l ys st', May H (S.finalize st resp) ((l, some ys), st') → ∀ y ∈ ys, y.length = num(digestBytes)

/-- The statement for the vault. -/
def VaultBound (M : Model Q R) : Prop := ∀ (lim : ℕ∞) (A : VAdv M Leak Bool),
  adv (S.withClients lim (toVerif S false A)) (S.withClients lim (toVerif S true A)) ≤
    S.privAdv (toPriv S lim false A) + S.privAdv (toPriv S lim true A) +
      S.verifAdv lim (toVerif S false A) + S.verifAdv lim (toVerif S true A)

/-! ### The vault and the clients as one party -/

noncomputable def leftBe (lim : ℕ∞) : ∀ q : Cli Sides, S.Clients → Comp Q R (q.Ans Leak × S.Clients)
  | .load l => S.clients lim (.load l)
  | .start k t x => S.clients lim (.start k t x.1)
  | .finish j r => S.clients lim (.finish j r)

noncomputable def lrBe (c : Bool) : ∀ q : Cli Sides, Refs × S.Clients → Comp Q R (q.Ans Leak × Refs × S.Clients)
  | .load l, s => (fun o => (o.1, s.1 ++ [o.1.2], o.2)) <$> S.clients ⊤ (.load l) s.2
  | .start k₀ t (x₀, k₁, x₁), s => if ¬ Fair s.1 k₀ k₁ x₀ x₁ then pure (([], none), s) else
      (fun o => (o.1, s.1, o.2)) <$> S.clients ⊤ (.start (if c then k₁ else k₀) t (if c then x₁ else x₀)) s.2
  | .finish j r, s => (fun o => ((o.1.1, o.1.2.map fun _ => []), s.1, o.2)) <$> S.clients ⊤ (.finish j r) s.2

noncomputable def realParty (lim : ℕ∞) (b : Bool) := eager S (leftBe S lim) id false ⊤ b
noncomputable def fnParty (c : Bool) (lim : ℕ∞) (b : Bool) := eager S (lrBe S c) id true lim b

/-- Hop 0: the wrapped games are these parties. -/
def Flat (M : Model Q R) : Prop := ∀ (lim : ℕ∞) (b : Bool) (A : VAdv M Leak Bool),
  serve (S.clients lim) (toVerif S b A) {} =
      (fun o => (o.1, o.2.2)) <$> serve (realParty S lim b) A ({}, {}) ∧
    ∀ c, S.withClients ⊤ (Prod.fst <$> wrap (leftRight c) (toPriv S lim b A) []) =
      M.run (Prod.fst <$> serve (fnParty S c lim b) A ({}, [], {}))

/-- Hop 1: outputs are replaced by the key's function. -/
def HopFn (M : Model Q R) : Prop := ∀ (lim : ℕ∞) (b : Bool) (A : VAdv M Leak Bool),
  Close (M.run (do
      let o ← serve (realParty S lim b) A ({}, {})
      hon (every (o.2.2.accepted.map (S.agrees o.2.2.valid)))) false)
    (M.run (Prod.fst <$> serve (realParty S lim b) A ({}, {})))
    (M.run (Prod.fst <$> serve (fnParty S false lim b) A ({}, [], {})))

/-- Hop 3: with the inputs gone from the requests, the bit does not matter. -/
def HopSym (M : Model Q R) : Prop := ∀ (lim : ℕ∞) (A : VAdv M Leak Bool),
  M.run (Prod.fst <$> serve (fnParty S true lim false) A ({}, [], {})) =
    M.run (Prod.fst <$> serve (fnParty S true lim true) A ({}, [], {}))

end Sylvanite.Tok.Vault
