import RangeKeys.Statement.ListsRoot
import RangeKeys.Statement.HashedLazy
/-! # Range keys under a root key, with digests as names

The game of `RangeKeys.Statement.Hashed` is a scheme of short-lived keys in the sense of `NilasRoot.Statement`. Its own
oracles are the commitment hash, `G_draw` and the two hashes of names, and `H` is shared with the root. An approver is shown a
list, a key for each place and a card. It computes the digest of the list, tests all `D` vouches on the string of a vouch, and
approves digest, key and terms under the context of certificates. A list may be one of this game's size or the bytes of any other
list. A verifier reads digest, key and terms from the certificate string and tests stock signatures alone. It is misled if it
takes more signatures than requests were held, at a met test of echoes, in sessions on a list of this size and these terms,
under a passed card on that list.

The approvers' policy must admit lists of this size only if they are sound and name the honest parties' own keys, which no
test shows. The claims put no premise on other lists and count nothing that is accepted under them. A verifier sees the digest
alone and cannot tell the size, so under approvers who admit other lists freely it accepts any message while `misled` is 0
(`RangeKeys.Witness.HashedRootStatement`). Real approvers must therefore be sound at every size. No game or claim here joins
the sizes: on another list the approver tests this size's `D` vouches under keys that the adversary names, and a card on another
list with the digest of a list of this size is not counted.

The limits of `RangeKeys.Statement.Hashed` stay: static corruption, ideal channels, the matrix drawn for the run, and one size
and one shape. Identity signatures verify with no coins. No clock is modelled, and the terms of a key and their dates are not
tested. Under `Root.threshold` nothing counts once commands to move the root's key, refused or not, have ended its protection. The reductions decide the policy `holds` at no counted cost, so the claims bound something of use only for a cheap one,
such as a test of `Card.Own` on a list of keys. The bounds with numbers end at solvers that first draw two tables of at least
`2^384` entries, and `Hashed.Lazy.Draws` gives them as solvers that read these on demand. Quantum adversaries are reached by the rules
on oracles, at their classical shadow. `Solvers` shows the reductions to be quantum programs when the root's own oracles are uniform
random functions and all of the root's calls are counted, which holds for some roots alone (`NilasRoot.Statement.Families`). It counts
calls and no gates, and keeps the limits of `RangeKeys.Statement.Quantum` and `Tight.Solves`: tables that are read in superposition need
memory with quantum access, and no clause bounds the tables of lots and seeds. `Hashed.OneMessage` is not composed under a root. -/
noncomputable section
namespace RangeKeys.HashedRoot
open Common NilasRoot RangeKeys.Lists RangeKeys.Hashed RangeKeys.FullRoot Classical Finset Function
open scoped BigOperators
variable {G : Setting} (B : Book G) (X : Full.Dealing G) {α : Type}

/-! ## Oracles and coins -/
/-- The two hashes of names. -/
abbrev names : Oracles := ⟨Name B, fun _ => Dig, fun _ => unif Dig⟩
/-- The scheme's own oracles: the commitment hash, `G_draw` and the hashes of names. -/
abbrev own : Oracles := (owned (bare G) (bareDealing X)).sum (names B)
abbrev Opens : Oracles := sharedH.sum (own B X)
variable {B X}
/-- A point of the game, as a call of an oracle or a read of coins. -/
def place : (z : Hashed.Point B X) →
    Prog ((Opens B X).Z ⊕ Coin (bare G)) (Two (Opens B X).V (Coin.Ans (bareDealing X))) z.Ans
  | .inl (.h x) => call (Sum.inl (Sum.inl x))
  | .inl (.g e op) => call (Sum.inl (Sum.inr (Sum.inl (Sum.inl (e, op)))))
  | .inl (.draw e σ) => call (Sum.inl (Sum.inr (Sum.inl (Sum.inr (e, σ)))))
  | .inl (.seed e) => call (Sum.inr (Coin.seed e))
  | .inl (.coef e) => call (Sum.inr (Coin.coef e))
  | .inl (.mask κ i) => call (Sum.inr (Coin.mask κ i))
  | .inr x => call (Sum.inl (Sum.inr (Sum.inr x)))
/-- Code of the game, with the coins kept in a table. -/
def kept (p : Hashed.Code B X α) (T : Drawn (bare G) (bareDealing X)) : (Opens B X).Code (α × Drawn (bare G) (bareDealing X)) :=
  (p.via place).serve (keeps Coin.law) T
def onH (p : P α) : (Opens B X).Code α := p.via fun x => call (Sum.inl x)
/-- The digest of a list. -/
def lidOf (x : Members B ⊕ Bytes) : (Opens B X).Code Dig := call (Q := (Opens B X).Z) (R := (Opens B X).V) (Sum.inr (Sum.inr (Name.list x)))

/-! ## Cards and fields -/
variable (B)
/-- What an approver is shown: a list of this size or the bytes of another, a key for each place, and a card. -/
structure Card where
  (list : Members B ⊕ Bytes) (keys : Party G → G.Γ.PK) (rho : Rho) (t1 : Vec 6 (Fin 1024)) (terms : Bytes)
  (who : Fin G.D ↪ Party G) (vouches : Fin G.D → G.Γ.Sig)
/-- What the root certifies: the digest of the list, the key and the terms. -/
structure Fields where (lid : Dig) (rho : Rho) (t1 : Vec 6 (Fin 1024)) (terms : Bytes)
variable {B}
def Card.pk (c : Card B) : PK := ⟨c.rho, 0, c.t1⟩
/-- The fields as the verifier of signatures reads them. -/
def Fields.plain (f : Fields) : Root.Fields := ⟨f.rho, f.t1, f.terms⟩
/-- The certificate string: digest, key and terms. -/
def Fields.bytes (f : Fields) : Bytes := f.plain.bytes f.lid
/-- The approver's test: the digest of the list, and the `D` vouches on digest, key and terms. -/
def testCard (c : Card B) : (Opens B X).Code (Option (Fields)) := do
  let d ← lidOf c.list
  let v ← onH (each G.D fun i => G.Γ.verify (c.keys (c.who i)) (B.str d c.pk c.terms) (c.vouches i))
  pure (if ∀ i, v i then some ⟨d, c.rho, c.t1, c.terms⟩ else none)
/-- The output of the game with digests for a list of this size. -/
def output (a : Rho × Mat) (c : Card B) (L : Members B) (s : Root.Signed) : Hashed.Forgery B :=
  ⟨L, c.terms, Root.Fields.key ⟨c.rho, c.t1, c.terms⟩ a s, c.who, c.vouches, s.msg, s.sigs⟩
/-- The list has this size, is sound, and each of its honest places shows the key of its identity. -/
def Card.Own (c : Card B) (pub : Fin B.n → G.Γ.PK) : Prop :=
  ∃ L, c.list = .inl L ∧ L.Sound ∧ ∀ i j, L.1 i = some j → c.keys i = pub j

/-! ## The game as a leaf -/
variable (B X)
/-- The seed and matrix, the identity keys, the state of the game and the coins. -/
abbrev Held := ((Rho × Mat) × (Fin B.n → G.Γ.PK × G.Γ.SK)) × Hashed.State B × Drawn (bare G) (bareDealing X)
variable {B X} in
/-- The list has this size, and fewer requests are held than there are signatures. -/
def Faulty (c : Card B) (s : Root.Signed) (g : Held B X) : Prop :=
  ∃ L, c.list = .inl L ∧ #(g.2.1.held g.1.1 (output g.1.1 c L s)) < s.sigs.length
abbrev leaf : Leaf (Opens B X) where
  I := (Rho × Mat) × (Fin B.n → G.Γ.PK)
  Q := {x : Hashed.Move B X // ¬ x.isHash}
  σ := Held B X
  R x := x.1.Reply
  first := do
    let a ← sample (unif (Rho × Mat)); let k ← onH (each B.n fun _ => G.Γ.keygen)
    pure ((a, fun i => (k i).1), (a, k), .empty, fun _ => none)
  host x g := (fun r => (r.1.1, g.1, r.1.2, r.2)) <$>
    kept ((Hashed.host g.1.1 x.1 g.2.1).via (Hashed.below fun j => (g.1.2 j).2)) g.2.2
  Cert := Card B
  Fields := Fields
  Signed := Root.Signed
  check c := testCard c
  passes f s g := onH (Root.testSigned g.1.1 f.plain s)
  unapproved c _ s g := c.Own (fun j => (g.1.2 j).1) ∧ Faulty c s g
variable {B X}
instance : Inhabited (Members B) := ⟨(fun _ => none, [])⟩
/-- The same adversary, in the vocabulary of the game with digests. A card of another size gives an output that no test passes. -/
def asHashed (A : (leaf B X).Adversary (Card B × Root.Signed)) : Hashed.Adversary B X := fun i =>
  (fun (c, s) => output i.1 c (c.list.elim id fun _ => default) s) <$> (A i).via fun
    | .inl (.inl x) => call (R := Hashed.Move.Reply) (.hash x)
    | .inl (.inr (.inl (.inl z))) => call (R := Hashed.Move.Reply) (.commit z.1 z.2)
    | .inl (.inr (.inl (.inr z))) => call (R := Hashed.Move.Reply) (.draw z.1 z.2)
    | .inl (.inr (.inr x)) => call (R := Hashed.Move.Reply) (.name x)
    | .inr x => call (R := Hashed.Move.Reply) x.1
variable (B X)
/-- The game with digests under any root that shares `H` with it. -/
abbrev under (Z₀ : Oracles) (root : Root (sharedH.sum Z₀)) (holds : root.I × (leaf B X).I → root.Q → Card B → Prop) : Join :=
  .plain sharedH Z₀ (own B X) root (leaf B X) holds Root.rangeContext Fields.bytes
variable {B X} in
/-- The approvers' policy admits a list of this size only if it is sound and names the honest parties' own keys. -/
def OwnLists {I Q : Type} (holds : I × (leaf B X).I → Q → Card B → Prop) : Prop :=
  ∀ i x c, holds i x c → (∃ L, c.list = .inl L) → c.Own i.2.2
variable {B X} in
/-- The chance that a verifier accepts a certificate string without enough passes, or more signatures than held requests
under a passed card of this size. -/
def misled {Z₀ root holds} (A : (under B X Z₀ root holds).game.Adversary (Output (under B X Z₀ root holds) × Card B)) : ℝ :=
  (under B X Z₀ root holds).game.adv (fun o => accepted (fun o' s => ¬ Certified o' s ∨
    ∃ u ∈ s.1.passes, u.cert = o.2 ∧ u.For o' ∧ Faulty o.2 o'.signed s.2.2) o.1) A
/-- The string of a vouch reads the key through its encoding alone. -/
def Encoded : Prop := ∀ d pk pk' terms, pk.encode = pk'.encode → B.str d pk terms = B.str d pk' terms
/-- A bound on the calls of the oracles in one step of the game with digests. -/
def stepCalls (w : ℕ) : ℕ := 8 * G.N * G.Λ + (B.n + 1) * w + 16

/-! ## The claims -/
/-- A forgery against the leaf is a win in the game with digests, whose steps make a bounded number of calls. A test of a card
gives the card's own key and terms. -/
def HashedLeaf : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G),
  (Encoded B → ∀ A, (leaf B X).forge A ≤ Hashed.chance (asHashed A)) ∧
  (∀ E w, B.Fit E w → (leaf B X).Works true (fun _ => true) (stepCalls B w)) ∧
  ∀ c : Card B, Leaves (fun o => ∀ f ∈ o, f.rho = c.rho ∧ f.t1 = c.t1 ∧ f.terms = c.terms) (testCard (X := X) c)
/-- **The game with digests under a root.** Let identity signatures verify with no coins. If the approvers admit lists of this size
only when they are sound with the honest parties' own keys, the chance that a verifier is misled under a card of this size is at most `broken`, which is at
most the root's advantage plus the chance in the game with digests. The second reduction meets the premises of that game's
claims, with the root's honest calls of `H` and the approvers' tests as further calls. -/
def UnderRoot : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) E w Z₀ root holds, B.Fit E w → Encoded B →
  (∀ pk m s, NoDraw (G.Γ.verify pk m s)) → let J := under B X Z₀ root holds
  J.Ok ∧ (∀ all own w₀, root.toChallenger.Works all (own || ·.isLeft) w₀ → J.Costs all w₀ (stepCalls B w) (G.D * w + 1) own) ∧
  ∀ A : J.game.Adversary (Output J × Card B), let A' := asHashed ((toLeaf J Prod.fst fun o _ => o.2).run A)
    (OwnLists holds → misled A ≤ J.broken A) ∧ J.broken A ≤ J.rootTerm A + Hashed.chance A' ∧
    ∀ n m w₀, root.toChallenger.Works true Sum.isLeft w₀ →
      (∀ i, (A i).Calls Sum.isRight n ∧ Leaves (·.1.signed.sigs.length ≤ m) (A i)) → Hashed.Asks A' n m ∧
      (∀ k, (∀ i, (A i).Calls Sum.isLeft k) → ∀ i, Law.Calls Hashed.Move.isHash (A' i) (k + (w₀ + G.D * w + 1) * (n + 1))) ∧
      ∀ v : Rules, v.Bounds Sum.isLeft A → (v.under (max · 1) ((w₀ + G.D * w + 1) * (n + 2))).Bounds Hashed.Move.isHash A'
/-- **The bound under the rules on oracles**, which ends in ML-DSA-65's own problems for each session, at the forger that reads
its two functions on demand. -/
def Unforgeable : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w Z₀ root holds, B.Fit E w → X.Fit →
  Encoded B → (∀ pk m s, NoDraw (G.Γ.verify pk m s)) → OwnLists holds → ∀ W eS μ, G.signer.Fit W eS μ →
  let J := under B X Z₀ root holds
  ∀ (A : J.game.Adversary (Output J × Card B)) (n m w₀ : ℕ) (v : Rules), root.toChallenger.Works true Sum.isLeft w₀ →
    (∀ i, (A i).Calls Sum.isRight n ∧ Leaves (·.1.signed.sigs.length ≤ m) (A i)) → v.Bounds Sum.isLeft A → Lazy.NotNegative v →
    let A' := asHashed ((toLeaf J Prod.fst fun o _ => o.2).run A)
    let v₁ := v.under (max · 1) ((w₀ + G.D * w + 1) * (n + 2))
    let v₂ := (v₁.under (max · 1) (B.added w n)).under id ((pool B fun _ => ∅).added 0 (n + 2))
    misled A ≤ J.rootTerm A + Hashed.forged A' + price c v₁ n +
      liftFew v₂ 0 0 (innerFew (G := bare (bare G)) E (Lazy.start c E A') B.most W eS μ 0 (sent G (n + 2)) m v₂)
/-- **With numbers**, for classical adversaries with `k` calls of oracles and `n` moves, on ideal channels, up to `2^40` opened
sessions and `t` calls in all, with the adversary's counted twice. Both bounds hold MSIS if two signatures may be output. The first ends in ML-DSA-65's own problems for each
session, and the second in one SelfTargetMSIS target and MLWE-G, an assumption of its own, for each session. -/
def AtRows : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w Z₀ root holds, B.Fit E w → X.Fit →
  Encoded B → (∀ pk m s, NoDraw (G.Γ.verify pk m s)) → OwnLists holds → ∀ row, G.OnRow row → B.most ≤ 2 ^ 40 →
  let J := under B X Z₀ root holds
  ∀ (A : J.game.Adversary (Output J × Card B)) (k n m w₀ t : ℕ), root.toChallenger.Works true Sum.isLeft w₀ →
    (∀ i, (A i).Calls Sum.isLeft k ∧ (A i).Calls Sum.isRight n ∧ Leaves (·.1.signed.sigs.length ≤ m) (A i)) →
    let A' := asHashed ((toLeaf J Prod.fst fun o _ => o.2).run A)
    2 * (k + (w₀ + G.D * w + 1) * (n + 1)) + B.more w n m ≤ t → t ≤ 2 ^ 130 →
    misled A ≤ J.rootTerm A + Hashed.forged A' + Hashed.lattice c E A' m row.widths 1 1.004 +
      (1 / 2 ^ 249 + t ^ 2 * 2 ^ G.N / 2 ^ 511) ∧
    misled A ≤ J.rootTerm A + Hashed.forged A' + Hashed.target c E A' m row.widths 1 (1 + 1 / 2 ^ 23) +
      (1 / 2 ^ 149 + t ^ 2 * 2 ^ G.N / 2 ^ 511)
/-- **With numbers, against quantum adversaries**, at the classical shadow, with the figures of `Hashed.AtRowsQuantum` and
`Hashed.TightAtRowsQuantum`. The counts of moves and signatures hold on every branch. The terms are advantages of programs around the shadow. -/
def AtRowsQuantum : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w Z₀ root holds, B.Fit E w → X.Fit →
  Encoded B → (∀ pk m s, NoDraw (G.Γ.verify pk m s)) → OwnLists holds → ∀ row, G.OnRow row → B.most ≤ 2 ^ 40 →
  let J := under B X Z₀ root holds
  ∀ (𝒜 : Quantum.Attacker J.game.I _ (Two J.all.V J.game.R) (Output J × Card B)) (k d h n m w₀ t : ℕ),
    root.toChallenger.Works true Sum.isLeft w₀ → 𝒜.Caps Sum.isLeft 1 k d h → let A := 𝒜.shadow
    (∀ i, (A i).Calls Sum.isRight n ∧ Leaves (·.1.signed.sigs.length ≤ m) (A i)) → d ≤ k → t ≤ 2 ^ 256 →
    let A' := asHashed ((toLeaf J Prod.fst fun o _ => o.2).run A); let s := k + h + (w₀ + G.D * w + 1) * (n + 2) + B.more w n m
    (s ≤ t → misled A ≤ J.rootTerm A + Hashed.forged A' + Hashed.lattice c E A' m row.widths 1.001 1.007 +
      (t ^ 3 / 2 ^ 503 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 269 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508)) ∧
    (s + 30000 * (B.most + 1) ≤ t → misled A ≤ J.rootTerm A + Hashed.forged A' + Hashed.target c E A' m row.widths 1.001 1.003 +
      (t ^ 3 / 2 ^ 502 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 149 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508))
section Quantum
variable {B X} {Q Z' I' α' T : Type} {R : Q → Type} {V : Z' → Type}
/-- The routine for a call of an oracle under a root. The root's own oracles are private random functions, and the other calls go
to the routine `ans` of the game with digests. -/
def routed {Z₀ : Oracles} (ans : (x : Hashed.Move B X) → Prog (Q ⊕ Z') (Two R V) x.Reply) : (z : (sharedH.sum (Z₀.sum (own B X))).Z) →
    Prog (Q ⊕ Z₀.Z ⊕ Empty ⊕ Z') (Two R (Two Z₀.V (Two Nothing V))) ((sharedH.sum (Z₀.sum (own B X))).V z)
  | .inl x => right (right (ans (.hash x)))
  | .inr (.inl z) => call (Sum.inr (Sum.inl z))
  | .inr (.inr (.inl (.inl z))) => right (right (ans (.commit z.1 z.2)))
  | .inr (.inr (.inl (.inr z))) => right (right (ans (.draw z.1 z.2)))
  | .inr (.inr (.inr x)) => right (right (ans (.name x)))
/-- A reduction `S` of the game with digests, run after `toLeaf` and `asHashed`, is the run of a layer with this routine. -/
def Runs (Z₀ : Oracles) (root : Root (sharedH.sum Z₀)) (holds : root.I × (leaf B X).I → root.Q → Card B → Prop) (o' : Q → Bool)
    (S : Hashed.Adversary B X → I' → Prog Q R α') (fits : T → Prop) (ans : T → (x : Hashed.Move B X) → Prog (Q ⊕ Z') (Two R V) x.Reply)
    (kinds : List Type) (k n s : ℕ) : Prop := let J := under B X Z₀ root holds
  ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _) (T' : Type) (data : σ → T') (part : T' → T) (ans' : _),
    (∀ t z, ans' t (Sum.inl z) = routed (ans (part t)) z) ∧
    Hop.Reduction ⟨σ, _, _, ν, first, host, last⟩ Sum.isLeft o' (fun A : J.game.Adversary (Output J × Card B) =>
      S (asHashed ((toLeaf J Prod.fst fun o _ => o.2).run A))) data (fun t => fits (part t)) ans' kinds k n s
/-- The same for a reduction `S` of the first game, after the forger that reads its two functions on demand. A move costs three times
the calls of the root and the approvers, and four times the calls that it costs in `Hashed.Lazy.RunsAfter`. -/
def RunsAfter (c : Cut G) (E : Fin G.f ↪ Party G) (Z₀ : Oracles) (root : Root (sharedH.sum Z₀))
    (holds : root.I × (leaf B X).I → root.Q → Card B → Prop) (kinds₀ : List Type) (w w₀ : ℕ)
    (S : RangeKeys.Adversary (bare (bare G)) → I' → Prog Bytes (fun _ => Out) α') (fits : T → Prop)
    (ans : T → (x : RangeKeys.Move (bare (bare G))) → Prog (Bytes ⊕ Z') (Two (fun _ => Out) V) x.Reply) (k n : ℕ) : Prop :=
  Runs Z₀ root holds (fun _ => true) (fun ℬ => S (Lazy.start c E ℬ))
    (fun t : Unit × Full.Shown (bare (bare G)) (bareDealing (bareDealing X)) × T => fits t.2.2)
    (fun t x => (Lazy.reads c t.1 x).via (Hop.readsBoth (Full.after ans) t.2))
    (kinds₀ ++ Fin c.M :: Bits G :: (X.Bits × Op) :: Solver.kinds (bare (bare G))) 3
    ((w₀ + G.D * w + 1) * 3 + 4 * (Lazy.perStep B w * k + (G.N + 3) * (2 * n))) 6
end Quantum
open Solver ShortLived in
/-- **The reductions below the root's term are quantum programs** around a quantum adversary of the composition, if the root's own
oracles are uniform on the types `kinds₀` and a step of the root makes at most `w₀` calls of oracles. The cuts change nothing, by
`UnderRoot` and `Hashed.Lazy.Solves`. -/
def Solvers : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w (Z₀ : Oracles) (root : Root (sharedH.sum Z₀))
  (holds : root.I × (leaf B X).I → root.Q → Card B → Prop) (kinds₀ : List Type) (w₀ : ℕ), B.Fit E w → Hop.Uniform Z₀.ν kinds₀ →
  root.toChallenger.Works false (fun _ => true) w₀ → ∀ (W : Widths) σ0 (u m : ℕ), let G' := bare (bare G)
  (Nonempty G.Γ.Sig → ∀ j : Fin B.n, Runs Z₀ root holds Sum.isLeft (Hashed.toEuf · j) (fun _ => True) Hashed.eufRoutine
    (kinds₀ ++ [Dig × Cover (bare G), X.Bits × Op, Dig]) 1
    (w₀ + G.D * w + 1 + 4 * ((G.N + 4) * G.Λ + 3 * G.N + 6 + (B.n + 1) * w)) 1) ∧
  RunsAfter c E Z₀ root holds kinds₀ w w₀ (fun 𝒜 => toMsis (Solver.cut m 𝒜)) (fun _ => True) (passing fun x => call (Sum.inl x))
    1 (perMove G' 0 + 7 * m) ∧
  (∀ j, RunsAfter c E Z₀ root holds kinds₀ w w₀
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey W (ShortLived.cut m (toRank (G := G') E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G' 0 + 2 * (G.L + 7 * m + 2)) ∧
    RunsAfter c E Z₀ root holds kinds₀ w w₀
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis W (ShortLived.cut m (toRank (G := G') E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G' 0 + 2 * (G.L + 3 * m + 2)) ∧
    RunsAfter c E Z₀ root holds kinds₀ w w₀ (Tight.keySolver (G := G') E W σ0 u m j)
      (fun t : Tables G' => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 (perMove G' 0 + 3 * (G.L + 7 * m + 4))) ∧
  RunsAfter c E Z₀ root holds kinds₀ w w₀ (Tight.sisSolver (G := G') E W u m)
    (fun t : Tables G' => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 (perMove G' 0 + 3 * (G.L + 7 * m + 4))
/-- Under the same premises the forger against the root is a quantum program, with one call for a call (`NilasRoot.Reductions`). -/
def RootForger : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) E w (Z₀ : Oracles) (root : Root (sharedH.sum Z₀))
  (holds : root.I × (leaf B X).I → root.Q → Card B → Prop) (kinds₀ : List Type) (w₀ : ℕ), B.Fit E w → Encoded B →
  (∀ pk m s, NoDraw (G.Γ.verify pk m s)) → Hop.Uniform Z₀.ν kinds₀ → root.toChallenger.Works false (fun _ => true) w₀ →
  let J := under B X Z₀ root holds; let L := toRoot J (β := Output J × Card B) Prod.fst
  Nonempty (Output J × Card B) → ∀ s, Hop.Reduction L Sum.isLeft Sum.isLeft L.run (fun _ => ()) (fun _ => True)
    (fun _ x => Prod.fst <$> L.host x s) (Out :: (Dig × Cover (bare G)) :: (X.Bits × Op) :: Dig :: kinds₀) 1
    (stepCalls B w + (G.D * w + 1)) 1
/-- A vouch of the form prefix, digest, key and terms reads the key through its encoding. -/
def StockMeets : Prop := ∀ (G : Setting) (B : Book G) (pre : Bytes),
  (B.str = fun d pk terms => pre ++ List.ofFn d ++ pk.encode ++ terms) → Encoded B
end RangeKeys.HashedRoot
