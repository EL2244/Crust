import RangeKeys.Statement.FullRoot
import RangeKeys.Statement.Tight
/-! # Lists chosen during the game, under a root key

The game of `RangeKeys.Statement.Lists` is a scheme of short-lived keys in the sense of `NilasRoot.Statement`. Oracles and coins
are those of `RangeKeys.Statement.FullRoot`. An approver is shown a list with its terms, a key for each place and a card. It tests
all `D` vouches, and approves the string of the vouch under the context of certificates. A verifier under the root reads list,
terms and key from that string and tests stock signatures alone. It is misled if it takes more signatures than requests were
held, at a met test of echoes, in sessions on this list and these terms.

The approvers' policy must admit only sound lists that name the honest parties' own keys, which no test shows. Without that
premise nothing is claimed: a policy that admits a list with no honest place lets the adversary certify a key of its own
(`RangeKeys.Witness.RootStatement`).
The certificate string holds the list itself, where the specification has its digest. At the specification's string
(prefix, digest, key, terms) `Pool.Fit` fails, so both bounds say nothing there; `RangeKeys.Statement.HashedRoot` joins the game
with digests under a root instead, and its root also certifies lists of other sizes. Here the root certifies lists of this
game's size and shape alone, so the step in `RangeKeys.Statement.Lists` that adds bounds over sizes does not carry over.

The other limits of `RangeKeys.Statement.Lists` stay: static corruption, ideal channels, the matrix drawn for the run, lists and
names of sessions read as values, one size and shape. No clock is modelled, and the terms of a key and their dates are not
tested. `Lists.OneMessage` (a held request was approved by `N - 2f` honest parties, up to a collision) is not composed here. The
claims hold for any sampler `X`, policy `holds` and vouch string `str`, and the reductions decide `holds`, parse `str` and draw
back through `X` at no counted cost, so they bound something of use only for cheap ones, such as `Sampler.dealing`, a test of
`Card.Own` on a list of keys and a length-prefixed code. The claims for quantum adversaries go by the rules on oracles, and no
claim shows the reductions under a root to be quantum programs for this game. -/
noncomputable section
namespace RangeKeys.ListsRoot
open Common NilasRoot RangeKeys.Lists RangeKeys.FullRoot Classical Finset Function
variable {G : Setting} (Y : Pool G) (X : Full.Dealing G)

/-! ## Cards and fields -/
/-- What an approver is shown: a list with its terms, a key for each place, and a card. -/
structure Card where
  (L : Listing Y) (keys : Keys G) (rho : Rho) (t1 : Vec 6 (Fin 1024)) (who : Fin G.D ↪ Party G) (vouches : Fin G.D → G.Γ.Sig)
/-- What the root certifies. -/
structure Fields where (L : Listing Y) (rho : Rho) (t1 : Vec 6 (Fin 1024))
variable {Y X}
def Card.fields (c : Card Y) : Fields Y := ⟨c.L, c.rho, c.t1⟩
/-- The certificate string is the string of the vouch. -/
def Fields.bytes (f : Fields Y) : Bytes := Y.str f.L ⟨f.rho, 0, f.t1⟩
/-- The fields without the list, as the verifier of signatures reads them. -/
def Fields.plain (f : Fields Y) : Root.Fields := ⟨f.rho, f.t1, []⟩
/-- The approver's test of the `D` vouches. -/
def testCard (c : Card Y) : P (Option (Fields Y)) := do
  let v ← each G.D fun i => G.Γ.verify (c.keys (c.who i)) c.fields.bytes (c.vouches i)
  pure (if ∀ i, v i then some c.fields else none)
/-- The output of the game with lists: list and key from the fields, the card, and what is signed. -/
def output (a : Rho × Mat) (c : Card Y) (f : Fields Y) (s : Root.Signed) : Lists.Forgery Y :=
  ⟨f.L, f.plain.key a s, c.who, c.vouches, s.msg, s.sigs⟩
/-- The list is sound, and each of its honest places shows the key of its identity. -/
def Card.Own (c : Card Y) (pub : Fin Y.n → G.Γ.PK) : Prop := c.L.Sound ∧ ∀ i j, c.L.1 i = some j → c.keys i = pub j

/-! ## The game as a leaf -/
variable (Y X)
/-- The seed and matrix, the identity keys, the state of the game and the coins. -/
abbrev Held := ((Rho × Mat) × (Fin Y.n → G.Γ.PK × G.Γ.SK)) × Lists.State Y × Drawn G X
variable {Y X} in
/-- Fewer requests are held than there are signatures. -/
def Faulty (c : Card Y) (f : Fields Y) (s : Root.Signed) (g : Held Y X) : Prop :=
  #(g.2.1.held g.1.1 (output g.1.1 c f s)) < s.sigs.length
abbrev leaf : Leaf (Open G X) where
  I := (Rho × Mat) × (Fin Y.n → G.Γ.PK)
  Q := {x : Lists.Move Y X // ¬ x.isHash}
  σ := Held Y X
  R x := x.1.Reply
  first := do
    let a ← sample (unif (Rho × Mat)); let k ← FullRoot.onH (each Y.n fun _ => G.Γ.keygen)
    pure ((a, fun i => (k i).1), (a, k), .empty, fun _ => none)
  host x g := (fun r => (r.1.1, g.1, r.1.2, r.2)) <$>
    kept ((Lists.host g.1.1 x.1 g.2.1).via (Lists.below fun j => (g.1.2 j).2)) g.2.2
  Cert := Card Y
  Fields := Fields Y
  Signed := Root.Signed
  check c := FullRoot.onH (testCard c)
  passes f s g := FullRoot.onH (Root.testSigned g.1.1 f.plain s)
  unapproved c f s g := c.Own (fun j => (g.1.2 j).1) ∧ Faulty c f s g
variable {Y X}
/-- The same adversary, in the vocabulary of the game with lists. -/
def asLists (B : (leaf Y X).Adversary (Card Y × Root.Signed)) : Lists.Adversary Y X := fun i =>
  (fun (c, s) => output i.1 c c.fields s) <$> (B i).via fun
    | .inl (.inl x) => call (R := Lists.Move.Reply) (.hash x)
    | .inl (.inr (.inl z)) => call (R := Lists.Move.Reply) (.commit z.1 z.2)
    | .inl (.inr (.inr z)) => call (R := Lists.Move.Reply) (.draw z.1 z.2)
    | .inr x => call (R := Lists.Move.Reply) x.1
variable (Y X)
/-- The game with lists under any root that shares `H` with it. -/
abbrev under (Z₀ : Oracles) (root : Root (sharedH.sum Z₀)) (holds : root.I × (leaf Y X).I → root.Q → Card Y → Prop) : Join :=
  .plain sharedH Z₀ (owned G X) root (leaf Y X) holds Root.rangeContext Fields.bytes
variable {Y X} in
/-- The approvers' policy admits only sound lists with the honest parties' own keys. -/
def OwnLists {I Q : Type} (holds : I × (leaf Y X).I → Q → Card Y → Prop) : Prop := ∀ i x c, holds i x c → c.Own i.2.2
variable {Y X} in
/-- The chance that a verifier accepts a certificate string without enough passes, or more signatures than held requests
under a passed card. -/
def misled {Z₀ root holds} (A : (under Y X Z₀ root holds).game.Adversary (Output (under Y X Z₀ root holds) × Card Y)) : ℝ :=
  (under Y X Z₀ root holds).game.adv (fun o => accepted (fun o' s => ¬ Certified o' s ∨
    ∃ u ∈ s.1.passes, u.cert = o.2 ∧ u.For o' ∧ Faulty o.2 u.fields o'.signed s.2.2) o.1) A
/-- The string of a vouch reads the key through its encoding alone. -/
def Encoded : Prop := ∀ L pk pk', pk.encode = pk'.encode → Y.str L pk = Y.str L pk'
/-- A bound on the calls of the oracles in one step of the game with lists. -/
def stepCalls (w : ℕ) : ℕ := 8 * G.N * G.Λ + (Y.n + 1) * w + 8

/-! ## The claims -/
/-- A forgery against the leaf is a win in the game with lists, whose steps make a bounded number of calls. A test of a card
gives the card's own list and key. -/
def ListsLeaf : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G),
  (Encoded Y → ∀ B, (leaf Y X).forge B ≤ Lists.chance (asLists B)) ∧
  (∀ E w, Y.Fit E w → (leaf Y X).Works true (fun _ => true) (stepCalls Y w)) ∧
  ∀ c : Card Y, Leaves (fun o => ∀ f ∈ o, f = c.fields) (testCard c)
/-- **The game with lists under a root.** Let identity signatures verify with no coins. If the approvers admit sound lists alone, the
chance that a verifier is misled is at most `broken`, which is at most the root's advantage plus the chance in the game with
lists. The second reduction meets the premises of that game's claims, with the root's honest calls of `H` and the approvers' tests
as further calls, so both of its bounds apply under the rules on oracles. -/
def UnderRoot : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w Z₀ root holds, Y.Fit E w → X.Fit → Encoded Y →
  (∀ pk m s, NoDraw (G.Γ.verify pk m s)) → let J := under Y X Z₀ root holds
  J.Ok ∧ (∀ all own w₀, root.toChallenger.Works all (own || ·.isLeft) w₀ → J.Costs all w₀ (stepCalls Y w) (G.D * w) own) ∧
  ∀ A : J.game.Adversary (Output J × Card Y), let B := asLists ((toLeaf J Prod.fst fun o _ => o.2).run A)
    (OwnLists holds → misled A ≤ J.broken A) ∧ J.broken A ≤ J.rootTerm A + Lists.chance B ∧
    ∀ n m w₀, root.toChallenger.Works true Sum.isLeft w₀ →
      (∀ i, (A i).Calls Sum.isRight n ∧ Leaves (·.1.signed.sigs.length ≤ m) (A i)) → Lists.Asks B n m ∧
      (∀ k, (∀ i, (A i).Calls Sum.isLeft k) → ∀ i, Law.Calls Lists.Move.isHash (B i) (k + (w₀ + G.D * w) * (n + 1))) ∧
      ∀ v : Rules, v.Bounds Sum.isLeft A → let v' := v.under (max · 1) ((w₀ + G.D * w) * (n + 2))
        v'.Bounds Lists.Move.isHash B ∧ ∀ W eS μ, G.signer.Fit W eS μ →
          J.broken A ≤ J.rootTerm A + Lists.bound E B W eS μ w n m v' ∧
          ∀ σ0, ShortLived.Many.Splits G.signer W σ0 → J.broken A ≤ J.rootTerm A + Tight.bound E B W σ0 eS μ w n m v'
/-- **With numbers**, for classical adversaries with `k` calls of oracles and `n` moves, on ideal channels, up to `2^40` opened
sessions. The count `c` holds the adversary's calls twice, with those of the root, the approvers and the parties. The first
bound ends in ML-DSA-65's own problems for each session, and the second in one SelfTargetMSIS target and MLWE-G. -/
def AtRows : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w Z₀ root holds, Y.Fit E w → X.Fit → Encoded Y →
  (∀ pk m s, NoDraw (G.Γ.verify pk m s)) → OwnLists holds → ∀ row, G.OnRow row → Y.most ≤ 2 ^ 40 →
  let J := under Y X Z₀ root holds
  ∀ (A : J.game.Adversary (Output J × Card Y)) (k n m w₀ : ℕ), root.toChallenger.Works true Sum.isLeft w₀ →
    (∀ i, (A i).Calls Sum.isLeft k ∧ (A i).Calls Sum.isRight n ∧ Leaves (·.1.signed.sigs.length ≤ m) (A i)) →
    let B := asLists ((toLeaf J Prod.fst fun o _ => o.2).run A); let c := Y.calls w (k + (w₀ + G.D * w) * (n + 1)) n m
    let outer := J.rootTerm A + forged B + if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E B))
    c ≤ 2 ^ 130 → (misled A ≤ outer + 1.004 * stockFew (G := bare G) E (toFirst E B) Y.most row.widths + 1 / 2 ^ 249 ∧
      misled A ≤ outer + (1 + 1 / 2 ^ 23) * Tight.oneTarget (G := bare G) E (toFirst E B) Y.most row.widths + 1 / 2 ^ 149)
/-- A vouch of the form prefix, key, code of list and terms reads the key through its encoding. -/
def StockMeets : Prop := ∀ (G : Setting) (Y : Pool G) (pre : Bytes) (code : Listing Y → Bytes),
  (Y.str = fun L pk => pre ++ pk.encode ++ code L) → Encoded Y
end RangeKeys.ListsRoot
