import RangeKeys.Statement.Terms
import NilasRoot.Statement.Nilas
/-! # Range keys under a root key

The game of range keys is a scheme of short-lived keys in the sense of `NilasRoot.Statement`. The hash `H` of FIPS 204 is
shared with the root, and the commitment oracle is the scheme's own. The coins of honest dealers are no oracle here: the
challenger keeps them in its state. An approver is shown a member list and a card, tests all `D` vouches under the keys
of the list, and approves the string `h ‖ pk ‖ terms` under the context of certificates. A verifier under the root tests
stock signatures alone. The claims are on one list, the game's own, and its hash `h` is a fixed string. The terms are
bytes that honest signers vouch for. No clock is modelled, so nothing is said of a key after its range. Under `Root.threshold` a verifier counts as misled only while the model protects the root's key, which commands to move it can end though the parties refuse them. -/
noncomputable section
namespace RangeKeys.Root
open Common NilasRoot Classical Finset Function
variable (G : Setting) {α : Type}

/-! ## Oracles and coins -/
abbrev commits : Oracles := ⟨Label G × Op, fun _ => Dig × Cover G, fun _ => unif _⟩
abbrev Open : Oracles := sharedH.sum (commits G)
/-- The coins drawn so far. -/
abbrev Drawn := Label G → Option (Coins G)
variable {G}
/-- A point of the game, as a call of an oracle or a read of coins. -/
def place : (z : Point G) → Prog ((Open G).Z ⊕ Label G) (Two (Open G).V fun _ => Coins G) z.Ans
  | .h x => call (Sum.inl (Sum.inl x)) | .g e op => call (Sum.inl (Sum.inr (e, op))) | .coins e => call (Sum.inr e)
/-- Code of the game, with the coins kept in a table. -/
def kept (p : O G α) (T : Drawn G) : (Open G).Code (α × Drawn G) :=
  (p.via place).serve (keeps fun e => Point.law (.coins e)) T
def onH (p : P α) : (Open G).Code α := p.via fun x => call (Sum.inl x)

/-! ## Cards and fields -/
/-- What an approver is shown: a member list and a card. -/
structure Card (G : Setting) where
  (list : Keys G) (rho : Rho) (t1 : Vec 6 (Fin 1024)) (terms : Bytes) (who : Fin G.D ↪ Party G) (vouches : Fin G.D → G.Γ.Sig)
/-- What the root certifies, after the hash of the list. -/
structure Fields where (rho : Rho) (t1 : Vec 6 (Fin 1024)) (terms : Bytes)
def Fields.bytes (h : Dig) (f : Fields) : Bytes := List.ofFn h ++ PK.encode ⟨f.rho, 0, f.t1⟩ ++ f.terms
/-- A formatted message with signatures. Under a seed other than the game's the adversary names the matrix. -/
structure Signed where (A : Mat) (msg : Bytes) (sigs : List Sig)
def Fields.key (f : Fields) (a : Rho × Mat) (s : Signed) : PK := ⟨f.rho, if f.rho = a.1 then a.2 else s.A, f.t1⟩
/-- The approver's test of the `D` vouches. -/
def testCard (c : Card G) : P (Option Fields) := do
  let v ← each G.D fun i => G.Γ.verify (c.list (c.who i)) (G.str ⟨c.rho, 0, c.t1⟩ c.terms) (c.vouches i)
  pure (if ∀ i, v i then some ⟨c.rho, c.t1, c.terms⟩ else none)
/-- The verifier's test of distinct stock signatures. -/
def testSigned (a : Rho × Mat) (f : Fields) (s : Signed) : P Prop := do
  let ok ← s.sigs.mapM (accepts call 55 (f.key a s) s.msg); pure (s.sigs.Nodup ∧ ∀ b ∈ ok, b)

/-! ## The game as a leaf -/
variable (G)
/-- The seed and matrix, the identity keys, the state of the game and the coins. -/
abbrev Held := ((Rho × Mat) × (Party G → G.Γ.PK × G.Γ.SK)) × State G × Drawn G
variable {G} in
/-- Fewer requests on the message are held under the certified key than there are signatures, or an honest signer of the card did not vouch for
this key with these terms. -/
def Faulty (c : Card G) (f : Fields) (s : Signed) (g : Held G) : Prop :=
  #(g.2.1.heldOn g.1.1 (f.key g.1.1 s) s.msg) < s.sigs.length ∨
    ∃ i, c.who i ∉ G.C ∧ (c.who i, G.str (f.key g.1.1 s) f.terms) ∉ g.2.1.vouched
/-- Signatures are unapproved if the list names the honest signers' own keys and the card or the signatures are faulty. -/
abbrev leaf : Leaf (Open G) where
  I := (Rho × Mat) × Keys G
  Q := {x : Move G // ¬ x.isHash}
  σ := Held G
  R x := x.1.Reply
  first := do
    let a ← sample (unif (Rho × Mat)); let k ← onH (each G.N fun _ => G.Γ.keygen)
    pure ((a, fun i => (k i).1), (a, k), .empty, fun _ => none)
  host x g := (fun r => (r.1.1, g.1, r.1.2, r.2)) <$>
    kept ((host g.1.1 x.1 g.2.1).via (below g.1.1.2 fun i => (g.1.2 i).2)) g.2.2
  Cert := Card G
  Fields := Fields
  Signed := Signed
  check c := onH (testCard c)
  passes f s g := onH (testSigned g.1.1 f s)
  unapproved c f s g := (∀ i, c.who i ∉ G.C → c.list (c.who i) = (g.1.2 (c.who i)).1) ∧ Faulty c f s g
variable {G}
/-- The same adversary, in the vocabulary of the game of range keys. -/
def asRange (B : (leaf G).Adversary (Card G × Signed)) : Adversary G := fun i =>
  (fun (c, s) => ⟨Fields.key ⟨c.rho, c.t1, c.terms⟩ i.1 s, c.terms, c.who, c.vouches, s.msg, s.sigs⟩) <$> (B i).via fun
    | .inl (.inl x) => call (R := Move.Reply) (.hash x)
    | .inl (.inr z) => call (R := Move.Reply) (.commit z.1 z.2)
    | .inr x => call (R := Move.Reply) x.1
/-- The context string of a certificate on a range key. -/
def rangeContext : Bytes := "nilas-root/range-keys".toList.map fun ch => Fin.ofNat 256 ch.toNat
variable (G)
/-- Range keys under any root that shares `H` with them. -/
abbrev under (h : Dig) (Z₀ : Oracles) (root : Root (sharedH.sum Z₀)) (holds : root.I × (leaf G).I → root.Q → Card G → Prop) :
    Join := .plain sharedH Z₀ (commits G) root (leaf G) holds rangeContext (Fields.bytes h)
variable {G} in
/-- The approvers' policy admits only lists that name the honest parties' own keys. -/
def OwnList {I Q : Type} (holds : I × (leaf G).I → Q → Card G → Prop) : Prop :=
  ∀ i x c, holds i x c → ∀ j ∉ G.C, c.list j = i.2.2 j
variable {G} in
/-- The chance that a verifier accepts a certificate string without enough passes, or under a passed card that is faulty. -/
def misled {h Z₀ root holds} (A : (under G h Z₀ root holds).game.Adversary (Output (under G h Z₀ root holds) × Card G)) : ℝ :=
  (under G h Z₀ root holds).game.adv (fun o => accepted (fun o' s => ¬ Certified o' s ∨
    ∃ u ∈ s.1.passes, u.cert = o.2 ∧ u.For o' ∧ Faulty o.2 u.fields o'.signed s.2.2) o.1) A
/-- The string of a vouch reads the key through its encoding alone. -/
def Encoded : Prop := ∀ pk pk' terms, pk.encode = pk'.encode → G.str pk terms = G.str pk' terms
/-- A bound on the calls of the oracles in one step of the game. -/
def stepCalls (w : ℕ) : ℕ := 2 * G.N * G.Λ + G.N * w + 8

/-! ## The claims -/
/-- A forgery against the leaf is a forged signature or card in the game of range keys, whose steps make a bounded number of calls. Each
card names an honest party. -/
def RangeLeaf : Prop := ∀ G : Setting, (Encoded G → ∀ B, (leaf G).forge B ≤ chance (asRange B) Ending.Broken) ∧
  ∀ E w, G.Fit E w → (leaf G).Works true (fun _ => true) (stepCalls G w) ∧ ∀ c : Card G, ∃ i, c.who i ∉ G.C
/-- **Range keys under a root.** Let identity signatures verify with no coins. If the approvers admit the game's own list
alone, the chance that a verifier is misled is at most `broken`, which is at most the root's advantage plus the chance in
the game of range keys. Under another policy `broken` does not count cards on other lists. The second reduction meets the
premises of `Binds` and `Classically`, with the root's honest calls of `H` and the approvers' tests as further calls. With the
root's costs the join meets `Join.Costs`, so `Counts`, `Passes`, `Reductions` and `Lifts` of `NilasRoot` apply to it. -/
def UnderRoot : Prop := ∀ (G : Setting) E w h Z₀ root holds, G.Fit E w → Encoded G →
  (∀ pk m s, NoDraw (G.Γ.verify pk m s)) → let Y := under G h Z₀ root holds
  Y.Ok ∧ (∀ all own w₀, root.toChallenger.Works all (own || ·.isLeft) w₀ → Y.Costs all w₀ (stepCalls G w) (G.D * w) own) ∧
  ∀ A : Y.game.Adversary (Output Y × Card G), let B := asRange ((toLeaf Y Prod.fst fun o _ => o.2).run A)
    (OwnList holds → misled A ≤ Y.broken A) ∧ Y.broken A ≤ Y.rootTerm A + chance B Ending.Broken ∧
    ∀ n m w₀, root.toChallenger.Works true Sum.isLeft w₀ →
      (∀ i, (A i).Calls Sum.isRight n ∧ Leaves (·.1.signed.sigs.length ≤ m) (A i)) → Asks B n m ∧
      (∀ k, (∀ i, (A i).Calls Sum.isLeft k) → ∀ i, Law.Calls Move.isHash (B i) (k + (w₀ + G.D * w) * (n + 1))) ∧
      ∀ v : Rules, v.Bounds Sum.isLeft A → let v' := v.under (max · 1) ((w₀ + G.D * w) * (n + 2))
        v'.Bounds Move.isHash B ∧ ∀ W eS μ, G.signer.Fit W eS μ → Y.broken A ≤ Y.rootTerm A + bound E B W eS μ w n m v'
/-- ML-DSA-65 verifies with no coins, and a string of the form prefix, key, terms reads the key through its encoding. -/
def StockMeets : Prop := (∀ full χ L ω pk m s, NoDraw ((World.rom.mldsa full χ L ω).verify pk m s)) ∧
  ∀ (G : Setting) (pre : Bytes), (G.str = fun pk terms => pre ++ pk.encode ++ terms) → Encoded G
end RangeKeys.Root
