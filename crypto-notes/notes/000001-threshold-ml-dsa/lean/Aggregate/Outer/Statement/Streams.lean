import Aggregate.Outer.Statement.FirstMessage
import Aggregate.Outer.Statement.Opening
/-! # Reading the opening's draws from the verifier's stream

This module describes how the outer verifier reads each run of draws of the opening, section 7.3 of specs/aggregate-proof-system.md, from the words of 64 bits
that the outer hash gives in a round. `RunLawStmt` states that, at a depth of
at most 32, each such reading sends uniform words to a uniform draw, so a uniform stream gives the distribution of the
protocol tree's draws. `RbrStmt` puts the round-by-round error of the opening, behind the rounds that reduce the
constraint system to one linear claim, into the form of a doomed predicate. Its extractor reads only the word
committed in the tree of level 0.
-/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

/-- A word of 64 bits, as the outer verifier draws it from the outer hash's output in a round. -/
abbrev Word := Fin (2 ^ 64)

/-- A way to read one draw from the verifier's stream. The field `w` is the number of words taken in order, and `run`
turns these words into the draw. -/
structure Decode (C : Type) where
  w : ℕ
  run : (Fin w → Word) → C

/-- The reading `d` keeps the uniform distribution. Mapping the uniform distribution on `d.w` words through `d.run` gives
the uniform distribution on `C`. -/
def Decode.Uniform {C : Type} [Fintype C] [Nonempty C] (d : Decode C) : Prop :=
  (PMF.uniformOfFintype (Fin d.w → Word)).map d.run = PMF.uniformOfFintype C

/-- Reads one word as itself, as for the test word of a nonce. It takes the first word of the stream. -/
def Decode.word : Decode Word := ⟨1, fun v => v 0⟩

/-- Reads an element of E_2 from two words, as `Chal` does in section 3 of specs/aggregate-proof-system.md. The
equivalence `e` names the element by its two limbs, word 0 first. -/
def Decode.elem {E : Type} (e : Word × Word ≃ E) : Decode E := ⟨2, fun v => e (v 0, v 1)⟩

/-- Reads two draws in turn. The first `a.w` words go to `a`, and the next `b.w` words go to `b`. -/
def Decode.pair {A B : Type} (a : Decode A) (b : Decode B) : Decode (A × B) :=
  ⟨a.w + b.w, fun v => (a.run fun i => v (Fin.castAdd b.w i), b.run fun i => v (Fin.natAdd a.w i))⟩

/-- Reads `m` draws of one kind in turn, each from `a.w` words. Draw `i` reads the words at places i * a.w + j for j <
a.w. -/
def Decode.pi {A : Type} (m : ℕ) (a : Decode A) : Decode (Fin m → A) :=
  ⟨m * a.w, fun v i => a.run fun j => v ⟨i * a.w + j, by
    have h1 := i.2; have h2 := j.2
    calc (i : ℕ) * a.w + j < (i + 1) * a.w := by rw [Nat.succ_mul]; omega
      _ ≤ m * a.w := Nat.mul_le_mul_right _ h1⟩⟩

/-- Reads the `t` query rows of a level from wq = ceil(t / 2) index words, as in step 3 of the opening. Query `q` is word
q mod wq shifted right by 32 floor(q / wq) bits, then reduced modulo 2^depth. -/
def Decode.rows (t depth : ℕ) : Decode (Fin t → Fin (2 ^ depth)) :=
  ⟨(t + 1) / 2, fun iw q => ⟨(iw ⟨q % ((t + 1) / 2), Nat.mod_lt _ (by have := q.2; omega)⟩ : ℕ) /
    2 ^ (32 * (q / ((t + 1) / 2))) % 2 ^ depth, Nat.mod_lt _ (by positivity)⟩⟩

/-- Reads a draw from the first `d.w` words of a stream of `W` words, where `h` says that `d.w` is at most `W`. It ignores
the other words. The stream starts at the first word that a round draws, which is the first word of the round's block
1 in section 3 of specs/aggregate-proof-system.md. -/
def Decode.pad {C : Type} (d : Decode C) (W : ℕ) (h : d.w ≤ W) : (Fin W → Word) → C :=
  fun v => d.run fun i => v (Fin.castLE h i)

section Runs
variable {E : Type} (e : Word × Word ≃ E) (nz : ℕ)

/-- Reads the run `Points` of the opening: `nz` pairs `(z_s, y_s)` of elements of E_2, each pair from four words. -/
def Decode.points : Decode (Fin nz → E × E) := pi nz ((elem e).pair (elem e))

/-- Reads the draws of a fold with no points after it: the nonce's test word, then the challenges `r` and `beta`. -/
def Decode.lastFold : Decode (Word × (E × E)) := word.pair ((elem e).pair (elem e))

/-- Reads the draws of a fold followed by new points. It takes the nonce's test word, then `r` and `beta`, then `nz`
points. -/
def Decode.fold : Decode (Word × ((E × E) × (Fin nz → E × E))) :=
  word.pair (((elem e).pair (elem e)).pair (points e nz))

/-- Reads the draws of a merge: the nonce's test word, then the `nz` weights `eta_s`. -/
def Decode.merge : Decode (Word × (Fin nz → E)) := word.pair (pi nz (elem e))

/-- Reads the draws of step 3 of the last level in the opening. It takes the nonce's test word, then the `t` query rows at
the given depth, then the `nz` weights `ga_s`. -/
def Decode.lastIndex (t depth : ℕ) : Decode (Word × ((Fin t → Fin (2 ^ depth)) × (Fin nz → E))) :=
  word.pair ((rows t depth).pair (pi nz (elem e)))

/-- Reads the draws of step 3 of a level other than the last in the opening. It takes the nonce's test word, the `t` query
rows at the given depth, the `nz` weights `ga_s`, then the `t` weights `gb_h`. -/
def Decode.index (t depth : ℕ) :
    Decode (Word × ((Fin t → Fin (2 ^ depth)) × (Fin nz → E) × (Fin t → E))) :=
  word.pair ((rows t depth).pair ((pi nz (elem e)).pair (pi t (elem e))))

/-- Reads the draws of a last round of the opening: the nonce's test word, then the challenge `r`. -/
def Decode.finalRound : Decode (Word × E) := word.pair (elem e)

end Runs

/-- Each run of draws of steps 2 and 7 of the outer verifier keeps the uniform distribution when read in the verifier's
order. This holds for any finite nonempty type `E` whose elements are named by pairs of words through the bijection
`e`, any count `nz` of points, any count `t` of queries, and any `depth` of at most 32. The runs are the points, a
level's last fold, another fold, a merge, the query draws of the last level and of another level, and a final round. -/
def RunLawStmt : Prop :=
  ∀ (E : Type) [Fintype E] [Nonempty E] (e : Word × Word ≃ E) (nz t depth : ℕ), depth ≤ 32 →
    (Decode.points e nz).Uniform ∧ (Decode.lastFold e).Uniform ∧ (Decode.fold e nz).Uniform ∧
    (Decode.merge e nz).Uniform ∧ (Decode.lastIndex e nz t depth).Uniform ∧
    (Decode.index e nz t depth).Uniform ∧ (Decode.finalRound e).Uniform

/-- The opening has round-by-round error `κ` for any verifier `acc` that realises its tree of rounds `outerCheck` and
reads tree 1's word from its first message through `dec`. The hypotheses are these: `kd.levels` starts with the level
`l`, `nz` is at least 2, the levels meet `levelsOk` at `κ`, `cm` is injective below 2^27, and `dec` is zero on columns
from `cols` on. Also, for each statement `x`, each table `W` that vanishes from `cols * 2 ^ (kd.mu - l.k)` on and is
no witness makes the front doomed at `κ` for the claim that the weighted sum of `W` equals the value. Under them, take
any extractor `ext` that returns a witness whenever the list `Candidates` of candidate witnesses holds one. Then a
round-by-round proof over `n + 1` rounds exists whose extractor is `ext` applied to the word decoded from the first
message. -/
def RbrStmt : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Fintype E] [CharP E 2] (nz cols : ℕ) (κ : ℚ)
    (cm : ℕ → K) (kd : Kind) (l : Lv) (rest : List Lv) (X M Y : Type) [Fintype Y] [Nonempty Y]
    (Wit : X → (ℕ → K) → Prop) (front : X → Prot (E × (ℕ → E))) (dec : X → M → ℕ → ℕ → K)
    (acc : X → List (M × Y) → M → Prop) (n : ℕ),
    kd.levels = l :: rest → 2 ≤ nz → levelsOk (Fintype.card E) nz κ kd.mu kd.levels →
    Set.InjOn cm (Set.Iio (2 ^ 27)) → (∀ x m r t, cols ≤ t → dec x m r t = 0) →
    (∀ x (W : ℕ → K), (∀ y, cols * 2 ^ (kd.mu - l.k) ≤ y → W y = 0) → ¬ Wit x W →
      Doomed (ENNReal.ofReal κ)
        (fun o => ∑ y ∈ range (2 ^ kd.mu), o.2 y * algebraMap K E (W y) = o.1) (front x)) →
    (∀ x, RealisesFirst (acc x) n (dec x) fun f =>
      outerCheck nz (fun r => algebraMap K E (cm r)) kd (front x) fun r t => algebraMap K E (f r t)) →
    ∀ ext : X → (ℕ → ℕ → K) → ℕ → K,
      (∀ x f, (∃ W ∈ Candidates cm kd.mu l f, Wit x W) → Wit x (ext x f)) →
      ∃ h : RBR (n + 1) Wit acc (ENNReal.ofReal κ),
        ∀ x tr m, h.E x tr m = ext x (dec x (firstMsg tr m))

end Aggregate.Iop
