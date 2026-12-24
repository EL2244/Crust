import Refine.AllLive.Statement.Ends
/-! # An adversary that also calls the hash of a dealing

The adversary calls the table from which the code takes the bytes of its deal. A call names 64 bytes and N keys of 1,568 bytes at
the row of the game, and the code reads the hash at no other input that it uses. The adversary learns nothing unless a call holds the
dealer's 64 bytes. The calls are classical. No claim prices calls of this hash in superposition, and no control shows that the term is needed. -/
noncomputable section
namespace AllLive.Tie
open Classical Common
open AllLive (Ora rows stock3of5 advCpa advKey advTarget)
variable {Y : Setup}

abbrev Asker (Y : Setup) := (Y.r.Party → Option Bytes) →
  Prog ((Dig × (Y.r.Party → Rime.B 1568)) ⊕ (Ora Y.r Y.φ.kem ⊕ Move Y)) (Two (fun _ => Dig) (Replies Y)) (Bytes × Bytes × Bytes)
/-- Its calls of the hash read the table d. -/
def Asker.on (B : Asker Y) (d : Y.Dealings) : Player Y := fun i => (B i).via fun | .inl z => pure (d z.1 z.2) | .inr y => call y
/-- It answers these calls from a uniform table of its own, whose cells it draws on first use. -/
def Asker.alone (B : Asker Y) : Player Y := fun i => aside (fun _ : Dig × (Y.r.Party → Rime.B 1568) => unif Dig)
  ((B i).via fun | .inl z => call (Sum.inr z) | .inr y => call (Sum.inl y))
/-- **Calls of the hash of a dealing cost n / 2^512.** With n such calls the chance of a win is at most that of the adversary that
answers them alone, to which Carried and Secure apply with the same counts of other calls and of moves, and n / 2^512. -/
def Asked : Prop := ∀ (Y : Setup) (K : Calls Y) (B : Asker Y) (n : ℕ), Y.r ∈ rows → (∀ i, Law.Calls Sum.isLeft (B i) n) →
  (∀ g, played K B.on g ≤ wins K B.alone g + n / 2 ^ 512) ∧ above (played K B.on) ≤ chance K B.alone + n / 2 ^ 512 ∧
  ∀ q M, (∀ d, Counted (B.on d) q M) → Counted B.alone q M
/-- **The number of WithNumbers, with up to 2^96 calls of this hash.** The advantages are those of the reductions at the adversary that
answers these calls alone. -/
def AskedNumbers : Prop := ∀ φ C qc qs, let Y : Setup := ⟨φ, stock3of5, C, qc, qs⟩
  ∀ (K : Calls Y) (B : Asker Y) (S : Finset stock3of5.Party) (n q M : ℕ), (∀ i, Law.Calls Sum.isLeft (B i) n) → n ≤ 2 ^ 96 →
    C.card < 3 → Disjoint S C → S.card = 3 → 1 ≤ qs → qs ≤ 2 ^ 64 → qc ≤ 2 ^ 68 → (∀ d, Counted (B.on d) q M) → qc ≤ M →
    q + 5 * M + 1740 * (M + 2) ≤ 2 ^ 96 → (∀ j ∉ C, advCpa (toModel B.alone) j ≤ 1 / 2 ^ 128) → φ.kem.fails ≤ 1 / 2 ^ 128 →
    advKey S (toModel B.alone) ≤ 1 / 2 ^ 128 → advTarget S (toModel B.alone) ≤ 1 / 2 ^ 128 →
    above (played K B.on) ≤ 21 / 2 ^ 128 + 1 / 2 ^ 416
/-- **The input of this hash names the dealer's bytes, the row and the keys.** -/
def Framed : Prop := ∀ r ∈ rows, ∀ r' ∈ rows, ∀ (s s' : Dig) (ek : r.Party → Rime.B 1568) (ek' : r'.Party → Rime.B 1568),
  bs s ++ rowName r ++ each ek = bs s' ++ rowName r' ++ each ek' → s = s' ∧ r = r' ∧ HEq ek ek'
/-- Some adversary with one call of this hash and one move meets the counts of Asked, and its forgery shows the answer. -/
def AskerCounts : Prop := ∀ Y : Setup, ∃ B : Asker Y, (∀ i, Law.Calls Sum.isLeft (B i) 1) ∧ (∀ i, ¬ Law.Calls Sum.isLeft (B i) 0) ∧
  (∀ d, Counted (B.on d) 0 1) ∧ ∀ d d', B.on d = B.on d' → d 0 0 = d' 0 0
end AllLive.Tie
