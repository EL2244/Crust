import Refine.Freshet.Witness.Run.Votes
import Refine.Freshet.Witness.Run.Assemble
import Refine.Mldsa.Proof.Verify
import Refine.Nilas.Proof.Signs.Outputs
/-! # Gathering votes on natural numbers -/
noncomputable section
namespace Refine.Freshet.Run
open Common Rust Spec Finset Classical
open Fips204.Twin hiding cut first pack
open Refine.Nilas (field)
open Refine.Flurry (div_pair mod_pair)
open Refine.RangeKeys.Spec (Vals cut zeros unpack lagrange points blend subVals)

/-- The polynomial that the rows of the first three votes give. A row stands at place a + 16. -/
def polyT (a : ℕ) (N : List ℕ) : List ℕ := [0, 1].map fun e => acrossT ([0, 1, 2].map fun j => (pieces N[j]! (a + 16) 2)[e]!) 0
/-- All four checks fit this polynomial, which goes to k. -/
def tallyT (dg : Bytes) (lock a : ℕ) (N : List ℕ) (k : List ℕ → Bool) : Bool := force N fun N => force (polyT a N) fun p =>
  allN 4 (fun j => (pieces N[j]! (a + 16) 2).all canon && le a (piece N[j]! 0 a) == checkT dg lock (j + 1) (atT p (j + 1))) && k p
def powerT (g k : ℕ) : ℕ := if k = g % 256 then (if 256 ≤ g then 8380416 else 1) else 0
/-- Element r of the response, from the shares S under their pads R. -/
def responseT (shift : ℕ) (S R : ℕ → ℕ) (r : ℕ) : ℕ := force (wts (8380416 - r % 2)) fun w => mkq fun k =>
  now (256 * (r / 2) + k) fun m => Nat.add (sumN 3 fun j => Nat.mul w[j]! (Nat.add (dig 23 (S j) m) (Nat.mul 8380416 (dig 24 (R j) m))))
    (if r = 0 then powerT (shift % 512) k else if r = 1 then powerT (shift / 512) k else 0)
/-- The finalize votes N give the signature σ. -/
def finalT (Z : ℕ) (dg pk ct : Bytes) (shift W : ℕ) (N : List ℕ) (σ : Bytes) : Bool := forceB dg fun dg => now W fun W =>
  force N fun N => tallyT dg 1 24 N fun p => tab 4 (fun j => piece N[j]! 132 2208) fun S =>
  tab 3 (fun j => padN dg (j + 1) (atT p (j + 1))) fun R => allN 4 (fun j => allN 768 fun k => Nat.blt (dig 23 (S j) k) 8380417) &&
    allN 3 (fun j => holds 768 (R j)) && assembleT Fips204.ml65 Z pk ct (responseT shift S R) (fun r x => dig 4 W (256 * r + x)) σ

theorem number_get (L : List Bytes) (j : ℕ) : (L.map number)[j]! = number L[j]! := by
  by_cases h : j < L.length
  · simp [h]
  · rw [getElem!_neg (L.map number) j (by simpa using h), getElem!_neg L j h]; rfl
theorem canon_poly (a : ℕ) (N : List ℕ) : (polyT a N).all canon = true := by simp [polyT, canon_across]
theorem first_four {p : ℕ → Prop} (h : ∀ j < 4, p (j + 1)) : firstOf p 3 [1, 2, 3, 4] = [1, 2, 3] ∧
    firstOf p 4 [1, 2, 3, 4] = [1, 2, 3, 4] ∧ four.parties.filter p = [1, 2, 3, 4] := by
  have h1 : p 1 := h 0 (by omega)
  have h2 : p 2 := h 1 (by omega)
  have h3 : p 3 := h 2 (by omega)
  have h4 : p 4 := h 3 (by omega)
  simp [firstOf, show four.parties = [1, 2, 3, 4] from rfl, h1, h2, h3, h4]
def shareOf (v : Bytes) : Vals := (List.range 768).map fun k => (field 23 (v.drop 132) k : Fq)

variable [Lock] {O : Oracles} (hO : Real O) {lock a : ℕ} {tab keys t dg M : Bytes} {L : List Bytes}
def ballotAt (a : ℕ) (v : Bytes) : Ballot := ⟨v.take a, cut v a 16, els (pieces (number v) (a + 16) 2), cut v (a + 16 + 52) 40⟩
/-- The tally of all four votes, with an opened polynomial. -/
def tallied (lock a : ℕ) (dg : Bytes) (L : List Bytes) (p : List F) (tests : ℕ) : Tally :=
  ⟨lock, dg, L.map (some <| ballotAt a ·), [], p, tests⟩
theorem ballot_get (hL : L.length = 4) (p tests) {j : ℕ} (hj : j < 4) :
    (tallied lock a dg L p tests).ballot (j + 1) = some (ballotAt a L[j]!) := by
  simp [Tally.ballot, tallied, hL, hj]
theorem tally_add (ha : a = if lock = 0 then 32 else 24) {x : Tally} (hx : x.lock = lock) {i : ℕ} (hi : i < 4) (h : x.ballots[i]! = none)
    {v : Bytes} (lv : a + 68 ≤ v.length) (c : (pieces (number v) (a + 16) 2).all canon = true) :
    x.add four (i + 1) v = .ok { x with ballots := x.ballots.set i (some (ballotAt a v)) } := by
  rw [Tally.add, show four.n = 4 from rfl, if_neg (by omega), if_neg (by simp [Tally.Has, Tally.ballot, h]), readBallot, hx, ← ha,
    show four.f + 1 = 2 from rfl, readElems_eq v (by omega) c]; rfl
include hO
theorem tally_spec (hL : L.length = 4) (lv : ∀ j < 4, a ≤ L[j]!.length) {k} (c : tallyT dg lock a (L.map number) k = true) :
    let p := polyT a (L.map number)
    k p = true ∧ (∀ j < 4, (pieces (number L[j]!) (a + 16) 2).all canon = true) ∧
      (∀ j < 4, L[j]!.take a = check O dg lock (j + 1) (valueAt (els p) (j + 1))) ∧
      (∀ j < 4, (tallied lock a dg L (els p) 1).Fits O (j + 1)) ∧
      (tallied lock a dg L [] 0).open O four [1, 2, 3, 4] = tallied lock a dg L (els p) 1 := by
  simp only [tallyT, force_eq, Bool.and_eq_true, allN_iff, beq_iff_eq, number_get] at c
  obtain ⟨c, ck⟩ := c
  intro p
  have chk (j : ℕ) (hj : j < 4) : L[j]!.take a = check O dg lock (j + 1) (valueAt (els p) (j + 1)) := by
    rw [valueAt_eq _ _ rfl, check_eq hO (y := atT p (j + 1)) _ _ _ (canon_at ..), ← (c j hj).2, ← cut_le _ (by simpa using lv j hj), cut_zero]
  have pass (u n) (j : ℕ) (hj : j < 4) : (tallied lock a dg L u n).Passes O (j + 1) (els p) := ⟨_, ballot_get hL u n hj, chk j hj⟩
  refine ⟨ck, fun j hj => (c j hj).1, chk, fun j hj => ⟨nofun, pass _ _ j hj⟩, ?_⟩
  obtain ⟨f1, -, f2⟩ := first_four (p := (tallied lock a dg L [] 0).Has) fun j hj => by rw [Tally.Has, ballot_get hL _ _ hj]; rfl
  have g : (tallied lock a dg L [] 0).guess four [1, 2, 3] = els p := by
    have e (k : ℕ) : carry ([1, 2, 3].map fun j => (((tallied lock a dg L [] 0).ballot j).map (·.row[k]!)).getD 0)
        (lagrange (points [1, 2, 3]) 0) = el (acrossT ([0, 1, 2].map fun j => (pieces (L.map number)[j]! (a + 16) 2)[k]!) 0) := by
      rw [← carry_eq]
      simp only [List.map_cons, List.map_nil, els, number_get, ← els_get, ballot_get hL [] 0 (j := 0) (by omega),
        ballot_get hL [] 0 (j := 1) (by omega), ballot_get hL [] 0 (j := 2) (by omega)]
      rfl
    exact congrArg₂ List.cons (e 0) (congrArg₂ List.cons (e 1) rfl)
  rw [Tally.open, show four.t = 3 from rfl, f1, Tally.present, f2, if_neg (by simp [tallied]), if_pos ⟨rfl, rfl⟩, if_pos, g]
  · rfl
  rw [Tally.Keeps, g, (first_four (pass _ _)).2.2]; decide

end Refine.Freshet.Run
