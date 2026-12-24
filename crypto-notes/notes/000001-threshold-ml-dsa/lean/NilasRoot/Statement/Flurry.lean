import NilasRoot.Statement.Nilas
import Flurry.Statement.Setup
/-! # Flurry under a root key

Flurry's full game, with pair keys from a KEM and vouches by signatures, is a scheme of short-lived keys in the sense of
`NilasRoot.Statement`. The hash `H` is shared with the root, and the labelled hash is Flurry's own. The approver tests
vouches from at least `T` distinct makers, and the root signs the list's name, the key and the terms. Corruption is static,
and the claims need fewer than `T` corrupt parties, as Flurry's game does.

**One list.** Flurry's game has one list, which the adversary fixes after the public keys are drawn, and its name stands
for the list's hash. The claims count the certificates whose name is the name that the game's list takes, and the
count reads the last state, so a pass made before the list is fixed counts once the list takes that name. A certificate
under a name that the game's list never takes is not counted. Honest identity keys may vouch under other names, as they do
for the other lists in which they take part, and no claim here covers such a list or sums over lists. So the claims speak
of a deployment whose approvers hold this one list and refuse any other name; no policy on public inputs can say so, since
the adversary fixes the list during the game. A second list under one name, a collision of the hash, and a KEM key that
serves a second list are left out, as in Flurry's game. A forgery counts if the certificate's keys agree with the list's at the makers that vouch; keys at other
places are not read.

**Kinds of keys.** Flurry's certificates use a context of their own, `nilas-root/flurry`, apart from Nilas's, so a
root may certify keys of both kinds: in each join the other kind's certificates are free strings, and a verifier reads the
kind from the context. The X.509 form of Flurry's certificates is not modelled here.

Terms are bytes that the game does not read, and a verifier's test of dates only refuses more. No honest run of this join
is shown in Lean; a control in the witnesses shows that the leaf can be won. -/
noncomputable section
namespace NilasRoot.FlurryLeaf
open Classical Function Finset Common Flurry Flurry.Setup Flurry.Strong
variable (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (w : ℕ) {α : Type}

abbrev labels : Oracles := ⟨GIn G, GIn.Ans, GIn.law⟩
abbrev Both := (sharedH.sum (labels G)).Code
variable {G}
def hashH (y : Bytes) : Both G Out := call (Sum.inl y)
def onH (p : P α) : Both G α := p.via hashH
variable (G)
/-- What an approver is shown: the list's name and keys, the vouched string, the makers that vouch and their vouches. -/
structure Vouched where
  (h : Bytes) (vk : Party G → I.PK) (r : Vouch G) (V : Finset (Party G)) (vouches : Party G → I.Sig)
/-- What the root certifies. -/
structure Fields where (h pk terms : Bytes) (fit : h.length = 64 ∧ pk.length = 1952)
def Fields.bytes (f : Fields) : Bytes := f.h ++ f.pk ++ f.terms
/-- A key with its matrix, a formatted message and at most `w` signatures. -/
structure Signed where (pk : PK) (msg : Bytes) (m : ℕ) (few : m ≤ w) (sig : Fin m → Sig)
/-- The seed and matrix, the lasting keys of all parties, and the keys that parties hold for themselves. -/
structure Lasting where
  (a : Rho × Mat) (id : Party G → I.PK × I.SK) (kem : Party G → K.EK × K.DK) (own : Party G → PairKey)
variable {G I K w} (S : Strings G K)
/-- The approver's test: `T` makers or more, each with a vouch that passes. -/
def testVouches (c : Vouched G I) : Both G (Option Fields) :=
  if h : (c.h.length = 64 ∧ c.r.pk.length = 1952) ∧ c.V ⊆ c.r.D ∧ G.T ≤ #c.V then do
    let ok ← each G.N fun j => if j ∈ c.V then onH (I.verify (c.vk j) (S.vouch c.h c.r) (c.vouches j)) else pure True
    pure (if ∀ j, ok j then some ⟨c.h, c.r.pk, c.r.terms, h.1⟩ else none)
  else pure none
/-- The verifier's test of distinct signatures under the certified key, with no limit on hints, as in Flurry's game. Under
another seed than Flurry's the adversary names the matrix. -/
def testSigned (a : Rho × Mat) (f : Fields) (s : Signed w) : Both G Prop := do
  let ok ← each s.m fun i => verify hashH s.pk s.msg (s.sig i)
  pure ((∀ i, ok i) ∧ Injective s.sig ∧ f.pk = s.pk.encode ∧ (s.pk.rho = a.1 → s.pk.A = a.2))
/-- The parties' steps, and the steps with lasting keys. -/
def parties (k : Lasting G I K) :
    (x : Call G ⊕ Ext G K) → Mem G × Secrets G → Both G (Setup.Below G I K x × Mem G × Secrets G)
  | .inl x, s => (step (real k.a.2) k.a.1 k.a.2 x).run s
  | .inr x, s => (·, s) <$> (onH (keyed (fun i => (k.id i).2) (fun i => (k.kem i).2) x) >>=
      x.hashed fun s h i j => call (Sum.inr (keyAt s h i j)))
variable (I K) in
def lasting : Both G (Lasting G I K) := do
  let id ← onH (each G.N fun _ => I.keygen); let kem ← onH (each G.N fun _ => K.keygen); let own ← sample (unif _)
  let a ← sample (unif (Rho × Mat)); pure ⟨a, id, kem, own⟩
variable (I w) in
abbrev leaf : Leaf (sharedH.sum (labels G)) where
  I := (Rho × Mat) × (Party G → I.PK) × (Party G → K.EK)
  Q := {x : Setup.Move G I K // ¬ x.isHash}
  σ := Lasting G I K × Setup.Desk G I K × Mem G × Secrets G
  R x := x.1.Reply
  first := (fun k => ((k.a, fun i => (k.id i).1, fun i => (k.kem i).1), k,
    ⟨none, fun i => (k.id i).1, fun _ _ => none, ∅, [], []⟩, .empty, ⟨Mem.named, 0, 0, 0⟩)) <$> lasting I K
  host x s := (fun r => (r.1.1, s.1, r.1.2, r.2)) <$>
    ((host S False (fun i => (s.1.kem i).1) s.1.own x.1).run s.2.1).serve (parties s.1) s.2.2
  Cert := Vouched G I
  Fields := Fields
  Signed := Signed w
  check := testVouches S
  passes f s g := testSigned g.1.a f s
  unapproved c _ s g := g.2.1.h = some c.h ∧ (∀ j ∈ c.V, g.2.1.vk j = c.vk j) ∧ (complete g.2.2.1 c.r s.msg).encard < s.m
/-- The same adversary, in the vocabulary of Flurry's game, which always answers a call of a hash. -/
def asFlurry (B : (leaf I w S).Adversary (Vouched G I × Signed w)) : Setup.Adversary G I K w := fun i =>
  (fun (c, s) => ⟨⟨c.r, s.pk, s.msg, s.m, s.few, s.sig⟩, c.V, c.vouches⟩) <$> (B i).via fun
    | .inl (.inl y) => (·.getD 0) <$> call (R := Setup.Move.Reply) (.core (.h y))
    | .inl (.inr x) => (·.getD x.law.support_nonempty.some) <$> call (R := Setup.Move.Reply) (.core (.g x))
    | .inr x => call (R := Setup.Move.Reply) x.1
/-- The context string of Flurry's certificates. -/
def flurryContext : Bytes := "nilas-root/flurry".toList.map fun ch => Fin.ofNat 256 ch.toNat
variable (I w) in
/-- Flurry under any root that shares `H` with it. -/
abbrev join (Z₀ : Oracles) (root : Root (sharedH.sum Z₀))
    (holds : root.I × (leaf I w S).I → root.Q → Vouched G I → Prop) : Join :=
  .plain sharedH Z₀ (labels G) root (leaf I w S) holds flurryContext Fields.bytes
/-- The most calls of the hashes in one step of Flurry's game. -/
def work (G : Setting) (qI : ℕ) : ℕ := (2 * G.N ^ 2 + 2 * G.N + 1) * qI + G.N ^ 2 + 4 * G.N + 16

/-- The second reduction, in the vocabulary of Flurry's game. -/
def reduced {Z₀ : Oracles} {root : Root (sharedH.sum Z₀)} {holds} (A : (join I w S Z₀ root holds).game.Adversary (Output (join I w S Z₀ root holds) × Vouched G I)) :
    Setup.Adversary G I K w := asFlurry S ((toLeaf (join I w S Z₀ root holds) Prod.fst fun o _ => o.2).run A)

/-- **The leaf.** A forgery against the leaf is a win in Flurry's game. -/
def LeafWins : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) w qI, Bounded I K qI → ∀ B, (leaf I w S).forge B ≤ Setup.chance S (asFlurry S B)
/-- **The join.** It meets the conditions on the format, and its costs with the root's. -/
def JoinFits : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) w qI, Bounded I K qI → ∀ Z₀ root holds, let Y := join I w S Z₀ root holds
  Y.Ok ∧ ∀ all own w₀, root.toChallenger.Works all (own || ·.isLeft) w₀ → Y.Costs all w₀ (work G qI) (G.N * qI) own
/-- **The bound.** The chance that a verifier accepts a certificate string without enough passes, or accepts more
signatures under a passed certificate on the game's one list than there are requests on the message that all honest
signers bound, is at most the root's advantage plus the chance in Flurry's game. Certificates under other names are not
counted. -/
def Adds : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) w qI, Bounded I K qI → ∀ Z₀ root holds (A : (join I w S Z₀ root holds).game.Adversary (Output (join I w S Z₀ root holds) × Vouched G I)),
  (join I w S Z₀ root holds).broken A ≤ (join I w S Z₀ root holds).rootTerm A + Setup.chance S (reduced S A)
/-- **The counts.** The second reduction makes as many moves of each kind as the adversary does, its calls of the hashes are
the adversary's plus the root's honest calls and the approvers' tests, on the paths that occur and, if the root's count
holds on every path, on every path, and a bound by the rules on oracles carries over. So it meets the premises of
`Flurry.Setup.Unforgeable`, `Flurry.Setup.Calls` and the classical half of `Flurry.Setup.Adversaries`; for a quantum
adversary the bound by rules serves `Flurry.Setup.Unforgeable`. -/
def Counted : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) w qI, Bounded I K qI → ∀ Z₀ root holds (A : (join I w S Z₀ root holds).game.Adversary (Output (join I w S Z₀ root holds) × Vouched G I)) N qD v w₀,
  root.toChallenger.Works false Sum.isLeft w₀ → (∀ i, (A i).Calls Sum.isRight N ∧
    (A i).Calls (Move.toLeaf (Y := join I w S Z₀ root holds) fun x => match x.1 with | .core x => x.isDraw | _ => false) qD ∧
    (A i).Calls (Move.toLeaf (Y := join I w S Z₀ root holds) fun x => match x.1 with | .core x => x.isReveal | _ => false) v) →
  Setup.Moves (reduced S A) N qD v ∧
  (∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Setup.Move.isHash (reduced S A i) (q + (w₀ + G.N * qI) * (N + 1))) ∧
  (root.toChallenger.Works true Sum.isLeft w₀ → ∀ q, (∀ i, (A i).Calls Sum.isLeft q) →
    ∀ i, (reduced S A i).Calls Setup.Move.isHash (q + (w₀ + G.N * qI) * (N + 1))) ∧
  ∀ r : Rules, r.Bounds Sum.isLeft A → (r.under (max · 1) ((w₀ + G.N * qI) * (N + 2))).Bounds Setup.Move.isHash (reduced S A)
/-- **Flurry under a root**: the four parts together. -/
def UnderRoot : Prop := LeafWins ∧ JoinFits ∧ Adds ∧ Counted
end NilasRoot.FlurryLeaf
