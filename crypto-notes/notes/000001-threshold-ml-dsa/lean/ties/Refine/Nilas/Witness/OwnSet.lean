import Refine.Nilas.Witness.Seeded
import Refine.Nilas.Witness.Leak
/-!
# The three games are won with identity keys of ML-DSA-65 too

The controls that win with no step of a party take identity keys of ML-DSA-87. On a list of ML-DSA-65 the crate's call of Verify on a vouch takes only what the
game's verifier takes. So the keys here have the key vector 0, under which anyone signs, and the forger makes both vouches itself.
-/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Common Rust nilas

/-- The key of ML-DSA-65 whose seed repeats the byte `j` and whose key vector is 0. -/
def zeroKey (j : Fin 256) : Bytes := (PK.of (fun _ => j, 0) 0).encode
/-- An identity scheme that binds nothing, with one such key. -/
def laxOwn : Keys := ⟨fun _ => pure (some (zeroKey 0, [])), fun _ _ _ => pure (some (.replicate 3309 0)), fun _ _ _ => pure True⟩
/-- **Wins for sure at threshold 2**, under calls that meet all laws. A forger with ten oracle calls and no other move wins on fresh bytes,
also where the list must hold no key twice, and on the streams of draws in both forms. With an Offer and a Leak more, at a second party,
such a forger has both wins of the game with leaks. All calls return, nobody is corrupted, and the verifier passes the forgery. All
parties have the same key. -/
def WinsAtOwnSet : Prop := ∀ row, let Y : Setting := ⟨2, row, laxOwn, .MlDsa65⟩
  Y.Ok → ∃ C : Calls Y, let X g a := C.X (C.O g a); let passes g a o := ∃ v, @verdict (X g a) o = some (some v)
    Seeded.Streams C.toOutside ∧ (∀ g a c, (@enrol (X g a) Y.ids c).isSome) ∧
    (∃ A : Adversary Y, Counted A 10 0 0 1 ∧ chance C.toOutside 1 A = 1 ∧ chanceFew 1 C.toOutside 1 A = 1 ∧ ∀ g a keys s,
      ∀ r ∈ (Common.fixed g ((A (a, keys)).serve (host C.X (C.O g a)) s)).support, r.2 = s ∧ passes g a r.1) ∧
    (∃ A : Seeded.Adversary Y, Seeded.Moves A 0 0 1 ∧ (∀ i, (A i).Calls Seeded.Move.isOracle 10) ∧ ∀ seedNamed,
      Seeded.chance seedNamed C.toOutside 1 A = 1 ∧ ∀ g u a keys s,
      ∀ r ∈ (Common.fixed g ((A (a, keys)).serve (Seeded.host seedNamed C.X (C.O g a) u) s)).support, r.2 = s ∧ passes g a r.1) ∧
    ∃ A : Leaky.Adversary Y, Leaky.Moves A 2 1 1 ∧ (∀ i, (A i).Calls Leaky.Move.isOracle 10) ∧
      (∀ whole, Leaky.chance whole C.toOutside 2 A = 1) ∧ ∀ g a c₀ c₁,
      ∃ ps, [c₀, c₁].mapM (@enrol (X g a) Y.ids) = some ps ∧ ∀ r ∈ (Common.fixed g ((A (a, ps.map Party.key)).serve
        (Leaky.host C.X (C.O g a)) (⟨ps, [], fun _ => none, 0, [], false, []⟩, []))).support,
        r.2.2 = [0] ∧ r.2.1.broke = false ∧ r.2.1.corrupt = [] ∧ passes g a r.1
/-- The same scheme with a key for each seed, whose key vector is 0. -/
def ownApart : Keys := { laxOwn with keygen := fun s => pure (some ((PK.of (s, 0) 0).encode, [])) }
/-- **Both wins with leaks, on keys that differ.** On each path where the two seeds differ, a forger with ten oracle calls, an Offer and a Leak
has both wins against the party whose run did not leak. All calls return, nobody is corrupted, and the verifier passes the forgery. No
chance is stated. -/
def WinsApart : Prop := ∀ row, let Y : Setting := ⟨2, row, ownApart, .MlDsa65⟩
  Y.Ok → ∃ (C : Calls Y) (A : Leaky.Adversary Y), Leaky.Moves A 2 1 1 ∧ (∀ i, (A i).Calls Leaky.Move.isOracle 10) ∧
    ∀ g a c₀ c₁, c₀.1 ≠ c₁.1 → let X := C.X (C.O g a)
      ∃ ps, [c₀, c₁].mapM (@enrol X Y.ids) = some ps ∧ (ps.map Party.key).Nodup ∧ ∀ r ∈ (Common.fixed g ((A (a, ps.map Party.key)).serve
        (Leaky.host C.X (C.O g a)) (⟨ps, [], fun _ => none, 0, [], false, []⟩, []))).support,
        (r.2.2 = [0] ∧ r.2.1.broke = false ∧ r.2.1.corrupt = []) ∧
        ∀ whole, (∃ v, @verdict X r.1 = some (some v)) ∧ @wins Y X r.1 (@Leaky.tested X whole r.1 r.2)
end Refine.Nilas.Code
