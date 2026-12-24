import Mathlib

/-!
# The dispute of a test in form T

This file defines four rules, D1 to D4, that name cheaters after a failed test, on values and on one view. In D1 the coordinator lists the parties that report a
failure, and each member answers with the values of its pairs toward them. In D2 a judge names a member whose answers do not fit what it opened. In D3 a party
whose partner signed another value opens their pad key, which the judge tests. By D4 the listed parties are silent if D2 and D3 leave no member named or silent.
One model serves the early test (K4, on rows and on samples) and the final test
of the main form (K8). `EarlyClaim` and `FinalClaim` give the formulas for these two tests of proofs/glaze-lasting-pool.md.

What the model takes and leaves.
* All values are read modulo `Q`, in any commutative ring. `ρ j h` is the sum of the polynomial that `j` handed to `h`, or its
  residue on samples. The column tests are passed.
* One view serves all members and the judge: one `χ`, one `G`, one list, one vector `sent j` and one answer of each member.
  This is given by the types. Two views or lists, which a corrupt coordinator may bring about, are not in Lean.
* A pad key (section 2 of proofs/glaze-lasting-names.md) is read with the names of its pair and set-up. Signatures, paths and roots are ideal: the records of a party
  toward a partner are the hashes that it signed there. No two keys that are held or opened meet in the hash (`Clean`).
* `Forms` holds what a party does and tests by itself. `Follows` adds two acts that need an honest coordinator, which shows
  each answer to the partner that it names and lists just the parties that report. Its sums are true. A *cheater* is a
  member outside `Follows`.
* All members answer in D1. One that does not is silent by the word itself, and the cases in which a member that follows the steps of a session falls silent are not in Lean.
* D4 rests on the fact that the test then holds on true sums at each listed party whose answers are true, and this is shown.
* Not in Lean: that answers show nothing, K3 and its bound, a judge that has to test the sums of the coordinator, and all terms for forged signatures and collisions.
-/

noncomputable section

namespace Glaze.Lasting.Names

open Finset Matrix
open scoped Classical

/-- The sum `∑ ± a i` over the partners of `j` in `S`, with a plus toward higher ranks and a minus toward lower ones. -/
def signed {V : Type} [AddCommGroup V] {N : ℕ} (S : Finset (Fin N)) (j : Fin N) (a : Fin N → V) : V :=
  ∑ i ∈ S.erase j, if j < i then a i else -a i

/-- One test in form T with its dispute. `key j i` is the pad key that `j` holds for `i`, and `records j i` are the hashes that `j`
signed toward `i`. `sent j` is the public vector of `j` in D2, `veil` is what the stream on a key adds to it, and `pc k h` is the
residue on the key `k` in the pads toward `h`. The set `listed` is the list of D1, `answer j i h` is the value that `j` signs for
its partner `i` and the verifier `h`, and `opened a b` is the key, if any, that `a` opens toward `b` in D3. -/
structure Dispute (R Λ Key Hash : Type) (N : ℕ) where
  S : Finset (Fin N)
  listed : Finset (Fin N)
  hash : Key → Hash
  key : Fin N → Fin N → Key
  records : Fin N → Fin N → Set Hash
  χ : Λ → R
  sent : Fin N → Λ → R
  veil : Key → Λ → R
  pc : Key → Fin N → R
  ρ : Fin N → Fin N → R
  answer : Fin N → Fin N → Fin N → R
  opened : Fin N → Fin N → Option Key

namespace Dispute
variable {R Λ Key Hash : Type} [CommRing R] [Fintype Λ] {N : ℕ} (t : Dispute R Λ Key Hash N)

/-- The zero-share of `j`, on one stream for each of its keys. -/
def pad {V : Type} [AddCommGroup V] (stream : Key → V) (j : Fin N) : V := signed t.S j fun i => stream (t.key j i)

/-- The value `q` on a key, for the verifier `h`. -/
def q (k : Key) (h : Fin N) : R := t.pc k h + t.χ ⬝ᵥ t.veil k

/-- The claims `c_j` of a party that follows the steps. -/
def claims (j : Fin N) : Λ → R := t.sent j + t.pad t.veil j

/-- The target `τ_h`, on true sums. -/
def target (h : Fin N) : Λ → R := ∑ j ∈ t.S.erase h, t.sent j - t.pad t.veil h

/-- K4 or K8 at `h`: the values `ρ` and its own pad toward `h` add up to `⟨χ, τ_h⟩`. -/
def Holds (h : Fin N) : Prop := ∑ j ∈ t.S.erase h, t.ρ j h + t.pad (t.pc · h) h = t.χ ⬝ᵥ t.target h

/-- The equation of D2 for `j` toward `h`. -/
def D2 (j h : Fin N) : Prop := t.ρ j h - t.χ ⬝ᵥ t.sent j = signed t.S j fun i => t.answer j i h

/-- The two ends of a pair signed different values for some listed verifier. -/
def Differ (a b : Fin N) : Prop := ∃ h ∈ t.listed, t.answer a b h ≠ t.answer b a h

/-- The judge names `b`: it misses D2, or a key that passes its record gives another value than it signed (D3). -/
def Named (b : Fin N) : Prop :=
  (∃ h ∈ t.listed, h ≠ b ∧ ¬t.D2 b h) ∨
    ∃ a ∈ t.S.erase b, ∃ k, t.opened a b = some k ∧ t.hash k ∈ t.records b a ∧ ∃ h ∈ t.listed, t.answer b a h ≠ t.q k h

/-- `a` is silent in D3: its key misses the record, or the value of the signer fits, or both ends differ and open nothing. -/
def Mute (a : Fin N) : Prop :=
  ∃ b ∈ t.S.erase a,
    (∃ k, t.opened a b = some k ∧ (t.hash k ∉ t.records b a ∨ ∀ h ∈ t.listed, t.answer b a h = t.q k h)) ∨
    (t.Differ a b ∧ t.opened a b = none ∧ t.opened b a = none)

/-- `a` is silent in D3, or by D4: it is listed, and D2 and D3 leave no member named or silent. -/
def Silent (a : Fin N) : Prop := t.Mute a ∨ (a ∈ t.listed ∧ ∀ b ∈ t.S, ¬t.Named b ∧ ¬t.Mute b)

/-- No two keys that are held or opened have one hash. -/
def Clean : Prop := Set.InjOn t.hash {k | ∃ a b, k = t.key a b ∨ t.opened a b = some k}

/-- What `j` does by itself if it follows the steps. It opens its claims under its pads, answers on its keys, signed one
record for each partner, stored only on records that fit its keys, and opens a key only where the partner differs. -/
structure Forms (j : Fin N) : Prop where
  opens : ∀ h ∈ t.S.erase j, t.ρ j h = t.χ ⬝ᵥ t.claims j + t.pad (t.pc · h) j
  answers : ∀ i ∈ t.S.erase j, ∀ h ∈ t.listed, t.answer j i h = t.q (t.key j i) h
  signs : ∀ a ∈ t.S.erase j, t.records j a = {t.hash (t.key j a)}
  stored : ∀ b ∈ t.S.erase j, t.hash (t.key j b) ∈ t.records b j
  only : ∀ b ∈ t.S.erase j, ∀ k, t.opened j b = some k → t.Differ j b ∧ k = t.key j b

/-- `j` follows the steps beside an honest coordinator. It opens a key wherever the partner differs, and it is listed just
if the test fails at it. -/
structure Follows (j : Fin N) : Prop extends t.Forms j where
  shown : ∀ b ∈ t.S.erase j, t.Differ j b → t.opened j b ≠ none
  reports : j ∈ t.listed ↔ ¬t.Holds j

end Dispute

/-- **The sum of D2.** Let D2 hold toward `h` for all other members, let both ends of each pair give one value for `h`, and
let those of `h` be true. Then the test holds at `h`. -/
def CancelClaim : Prop :=
  ∀ (R Λ Key Hash : Type) [CommRing R] [Fintype Λ] (N : ℕ) (t : Dispute R Λ Key Hash N) (h : Fin N), h ∈ t.S →
    (∀ j ∈ t.S.erase h, t.D2 j h) → (∀ a ∈ t.S, ∀ b ∈ t.S.erase a, t.answer a b h = t.answer b a h) →
    (∀ i ∈ t.S.erase h, t.answer h i h = t.q (t.key h i) h) → t.Holds h

/-- **No false name, on one view.** No answer or opened key names a member that follows the steps, whatever is
listed or shown, and neither of two such members opens a key toward the other. If all members do, the test holds at each. -/
def FormsClaim : Prop :=
  ∀ (R Λ Key Hash : Type) [CommRing R] [Fintype Λ] (N : ℕ) (t : Dispute R Λ Key Hash N), t.Clean → t.listed ⊆ t.S →
    (∀ j ∈ t.S, t.Forms j → ¬t.Named j ∧ ∀ i ∈ t.S.erase j, t.Forms i → t.opened j i = none) ∧
    ((∀ j ∈ t.S, t.Forms j) → ∀ h ∈ t.S, t.Holds h)

/-- **A dispute ends in a name or a silent member.** Beside an honest coordinator no member that follows the steps is silent. If the test
fails at one of them, D2 or D3 names a cheater or shows a silent one. Each report, true or false, ends in a cheater that
is named or silent. -/
def DisputeClaim : Prop :=
  ∀ (R Λ Key Hash : Type) [CommRing R] [Fintype Λ] (N : ℕ) (t : Dispute R Λ Key Hash N), t.Clean → t.listed ⊆ t.S →
    (∀ j ∈ t.S, t.Follows j → ¬t.Silent j) ∧
    (∀ h ∈ t.S, t.Follows h → ¬t.Holds h → ∃ j ∈ t.S, ¬t.Follows j ∧ (t.Named j ∨ t.Mute j)) ∧
    (t.listed.Nonempty → ∃ j ∈ t.S, ¬t.Follows j ∧ (t.Named j ∨ t.Silent j))

/-- **The early test.** With `sent j = z^(j) - G ct^(j)` and `veil = G ps`, the target is that of K4 on the sums `z` and `ct`, the
claims of a party that forms its phase and `z^(j)` as in steps 1 and 3 are `y - G ⟨a, λ_j x_j⟩`, and `q` is that of D1. -/
def EarlyClaim : Prop :=
  ∀ (R Key Hash : Type) [CommRing R] (N m n : ℕ) (t : Dispute R (Fin m) Key Hash N) (G : Matrix (Fin m) (Fin n) R)
    (z : Fin N → Fin m → R) (ct : Fin N → Fin n → R) (ps : Key → Fin n → R),
    (∀ j, t.sent j = z j - G *ᵥ ct j) → (∀ k, t.veil k = G *ᵥ ps k) →
    (∀ h ∈ t.S, t.target h = ∑ j ∈ t.S, z j - z h - G *ᵥ (∑ j ∈ t.S, ct j - ct h + t.pad ps h)) ∧
    (∀ (j : Fin N) (y : Fin m → R) (ax nz : Fin n → R),
      let sa := ax + nz + t.pad ps j
      let res := sa - ct j
      let ph := nz - res
      z j = y + G *ᵥ ph → t.claims j = y - G *ᵥ ax) ∧
    ∀ k h, t.q k h = t.pc k h + t.χ ⬝ᵥ G *ᵥ ps k

/-- **The final test.** With the padded claims of step 9 for `sent` and minus the streams under the label *lane* for `veil`, a
party that sent its claims `c` plus its zero-share has the claims `c` and the target `cl - c` of K8, and `q` has a minus. -/
def FinalClaim : Prop :=
  ∀ (R Λ Key Hash : Type) [CommRing R] [Fintype Λ] (N : ℕ) (t : Dispute R Λ Key Hash N) (lane : Key → Λ → R),
    (∀ k, t.veil k = -lane k) →
    (∀ j ∈ t.S, ∀ c, t.sent j = c + t.pad lane j → t.claims j = c ∧ t.target j = ∑ i ∈ t.S, t.sent i - c) ∧
    ∀ k h, t.q k h = t.pc k h - t.χ ⬝ᵥ lane k

end Glaze.Lasting.Names

end
