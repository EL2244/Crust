import Refine.StatelessKeygen.Statement.Once
import Refine.StatelessKeygen.Statement.Restart
/-!
# What an honest party seals is true, and the trits

The claims are on the specification alone. Each exception names its inputs: two inputs of G' with one value, or a failure of
the KEM on one seed and the sender's own coins. That a signature on a header or a forward comes from its party is outside: the
claims take what the honest party signed.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust Classical
open Refine.Stateless (str8)

/-- On the coins with which i, of purpose seed σ, seals to j under the key of the seed, decapsulation under this seed does not
give back the key, or the ciphertext has another length than 1568 bytes. -/
def Setting.KemFails (E : Setting) (σ : Bytes) (i j : ℕ) (seed : Bytes) : Prop :=
  ∃ y ∈ E.encaps (E.kemKey seed) (E.key (E.kappa σ) "coins" (E.π ++ n4 i ++ n4 j ++ E.keyHash (E.kemKey seed))),
    ¬ (E.decaps seed y.1 = some y.2 ∧ y.1.length = 1568)
/-- Two other inputs have one value of G' under the purpose p. -/
def Calls.Collide (C : Calls) (p : String) (x y : Bytes) : Prop := x ≠ y ∧ C.G p x = C.G p y
/-- What the hash of an item reads. -/
def Item.code (x : Item) : Bytes := n4 x.dest ++ x.hk ++ x.ct ++ str8 x.masked
/-- The inputs of Λ, or of the table hashes of one dealer, differ between the two lists and have one value. -/
def Setting.ListsCollide (E : Setting) (L L' : Listed) : Prop :=
  let code (L : Listed) := E.π ++ n4 L.length ++ L.flatMap fun h => n4 h.src ++ E.tableHash h.src h.table
  E.Collide "list" (code L) (code L') ∨ ∃ g ∈ L, ∃ g' ∈ L', g'.src = g.src ∧
    E.Collide "table" (E.π ++ n4 g.src ++ apart g.src g.table) (E.π ++ n4 g.src ++ apart g.src g'.table)
/-- Party j holds true bytes of 32 bytes at each place that the list needs. -/
def Setting.HoldsTrue (E : Setting) (L : Listed) (j : ℕ) (b : Held) : Prop :=
  ∀ x ∈ needed L j, ∃ y ∈ b x.1 x.2, y.length = 32 ∧ E.Meets L x y

/-- **Honest items.** -/
structure Honest : Prop where
  /-- An item of a deal opens at the party under whose key it was made, to true bytes and the dealer's part. -/
  dealOpens : ∀ (E : Setting) sk σ i d hs g items, E.deal sk σ i d hs = .ok (g, items) → E.ValidHeader g →
    ∀ x ∈ items, ∀ σ' d', (∀ h ∈ hs.find? (·.src = x.dest), h.keys[i]! = E.kemKey (E.kemSeed σ' i d')) →
      E.KemFails σ i x.dest (E.kemSeed σ' i d') ∨
        ∃ b ∈ E.openDeal σ' x.dest d' g x, E.TrueDeal g x.dest b ∧ b.drop 64 = E.part σ x.dest
  /-- A complaint on the header of a deal, or on a header with the same dealer, table hash and item hashes, proves the dealer
  false only by a failure on the shown seed or a collision. -/
  dealStands : ∀ (E : Setting) sk σ i d hs g items, E.deal sk σ i d hs = .ok (g, items) →
    ∀ h L c g', c.shown = .inl g' → g'.src = i → (∀ l < 4, g'.table[l]!.length = 64) →
      E.tableHash i g'.table = E.tableHash i g.table → g'.hashes = g.hashes → c.item.ct.length = 1568 → E.Proves h L c →
      E.KemFails σ i c.src c.seed ∨ (∃ x ∈ items, E.Collide "item" c.item.code x.code) ∨
        (∃ k ∈ hs, E.Collide "kem-key" k.keys[i]! (E.kemKey c.seed)) ∨
        E.Collide "table" (E.π ++ n4 i ++ apart i g'.table) (E.π ++ n4 i ++ apart i g.table)
  /-- A party's own reply Forward is made from true bytes, on the valid list and for the hello of a step of the request. -/
  ownForward : ∀ (C : Calls) j u sk p x rq w p', C.Sound j u sk → Reached C j u sk (fun _ _ => True) p →
    Request.read x = some rq → (C.env u).request p rq = (.ok (.forward w), p') → ∃ L k, .forward L k ∈ rq.stepList ∧
      (C.env u).ValidList L ∧ L.Whole ∧ k.src < 4 ∧
      ∃ b, (C.env u).HoldsTrue L j b ∧ (C.env u).forward sk p.disk.σ j L b k = .ok w
  /-- A complaint on the digest that a holder of true bytes signed in a forward, judged on any list with the same Λ, proves it
  false only by a failure on the shown seed or a collision. -/
  forwardStands : ∀ (E : Setting) sk σ i L b k w, E.forward sk σ i L b k = .ok w → k.src < 4 → E.HoldsTrue L i b →
    E.ValidList L → L.Whole → ∀ h L' c s, L'.Whole → E.lambda L' = E.lambda L → c.shown = .inr s → c.accused = i →
      E.itemHash c.item = E.itemHash w.item → c.item.ct.length = 1568 → E.Proves h L' c → E.KemFails σ i k.src c.seed ∨
        E.Collide "item" c.item.code w.item.code ∨ E.Collide "kem-key" k.keys[i]! (E.kemKey c.seed) ∨ E.ListsCollide L L'
  /-- A given set, or its hash, opens under the same pair key. -/
  givenOpens : ∀ (C : Calls) key kd g P W full set, g ≠ P → W ≠ P → g ≠ W → set.length = 76032 →
    C.openGiven key kd P (C.give key kd g P W full set) = some (if full then set else C.setHash kd P W set)
  /-- On values a with the opened cubes and the squares sq, each trit is 0, 1 or -1, and two roots of one cube give two trits. -/
  trits : ∀ cubes f, factors cubes = .ok f → ∀ x ∈ f, ∀ a sq : ℕ → Fq, a x.2 ^ 3 = x.1 → sq x.2 = a x.2 ^ 2 →
    (trit x a sq = 0 ∨ trit x a sq = 1 ∨ trit x a sq = -1) ∧
    ∀ a' sq' : ℕ → Fq, a' x.2 ^ 3 = x.1 → sq' x.2 = a' x.2 ^ 2 → trit x a' sq' = trit x a sq → a' x.2 = a x.2

end Refine.StatelessKeygen
