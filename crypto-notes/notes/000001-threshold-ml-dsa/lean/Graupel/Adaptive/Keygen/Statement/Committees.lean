import Graupel.Adaptive.Keygen.Statement.Many
/-! # Many committees on the lattice engine under adaptive corruption

This is part (a) for several committees. Each one plays the game of Many, with a threshold and a size of its own. All committees
call the same oracles and read one common string. Its escrow matrices go by the number of a party, so committees share them. Falls
have no cap. The adversary wins by a forgery under the key of a session whose committee has had fewer than T falls. A named layer
for each committee plays all others itself, so the bound is a sum over the committees of the bound of Many.

*More than Theorem B in proofs/adaptive-graupel.md gives.* There the game ends at T falls in any committee. Here no key moves between committees and no
record is shared, so further falls elsewhere are free. Places may fall one by one. The specification draws a fresh hk and ML-KEM key
for each place, and neither exists here. So the fall of a machine is the falls of its places, one in each committee at most (the last
section), and the coins of rounds 0 to 22 show by the move tape.
*Differences.* The number of committees, their thresholds and their sizes are fixed before the string, where that file lets them
appear at any time. A list of all 8,128 shapes for each committee has 357,632 terms for each start, T for a shape, which is under 11.5 bits more than at 128 of 128. One cap n on starts serves all
committees. Tags, nonces and tosses go by committee, where the specification parts them by the hash of the committee, and no term
pays for this. The count M holds the moves in all committees and enters each term. Each term pays for the trapdoors and for a collision of the hash, where
Theorem B pays once. The sizes of Many add up, so 2 ^ 10 committees with one start cost 10 bits, and at 128 of 128 they have 2 ^ 29 terms of LWE
against 2 ^ 22.2 there (computed). The ideal parts and the limits of Many hold here too, and no claim bounds the layer's work. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Committees
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo Coins soundnessError)
open Graupel.Keygen.Whole (checks price)
open Graupel.Keygen.Program (layout rules draw)
open Net (Seat Base alone rivals)
open Many (Later Stage)

/-! ## One committee with no cap on falls -/
section
variable (T N : ℕ) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ)
/-- The fall of party i in a session, as in Game but for the cap. -/
def fell (i : Party) (u : Later T N loads D F c) : Many.Shown D (E := E) × Later T N loads D F c := let g := u.2.2.1
  if i.val < N ∧ i ∉ fallen T N F g then (some (u.2.1.inside T u.1 i, g.state i), u.1, u.2.1, { g with log := g.log.add (.corrupt i) }, u.2.2.2)
  else (none, u)
/-- The answers of Many, but for falls and for the falls in a new session. -/
def uncapped (s : Crs (Base N)) : (x : Many.Move T N F) → Stage N (Later T N loads D F c) →
    Net.Code N (x.Ans T N D F × Stage N (Later T N loads D F c))
  | .fall i, (w, L, S) => pure (if i.val < N ∧ i ∉ L then (some (S.map fun u => (fell T N loads D F c i u.2).1), w, L ++ [i],
      S.map fun u => (u.1, (fell T N loads D F c i u.2).2)) else (none, w, L, S))
  | .pass d, (w, L, S) => if d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d then Net.later N do
      let H := host T N loads D F c
      let r := L.foldl (fun b i => let y := fell T N loads D F c i b.2; (b.1 ++ [y.1], y.2)) ([], (← H.init).2)
      (fun u => (some r.1, w, L, S ++ [(d, u)])) <$> H.enter (w.rows s d) r.2 else pure (none, w, L, S)
  | x, u => Many.answer T N loads D F c n s x u
/-- The state of a committee, with the table of its tosses. -/
abbrev Hall := Stage N (Later T N loads D F c) × ((z : Echo × Net.Digest N) → Option (Coins (Base N)))
def Hall.start : Hall T N loads D F c := ((⟨fun _ => [], [], fun _ => [], false⟩, [], []), fun _ => none)
/-- What a committee of N reads of the common string. -/
def reading (z : Crs (Base 128)) : Crs (Base N) := ⟨z.a, z.ka, z.ca, z.cb, z.cm, z.Ae, fun j => z.W (Seat.party j)⟩
def inHall (z : Crs (Base 128)) (x : Many.Move T N F) (u : Hall T N loads D F c) : Keygen.Code (x.Ans T N D F × Hall T N loads D F c) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (uncapped T N loads D F c n (reading N z) x u.1).serve (keeps fun _ => unif _) u.2
end

/-! ## The game -/
variable {K : ℕ} (T N : Fin K → ℕ) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ)
/-- A move of Many in committee k. -/
abbrev Move := (k : Fin K) × Many.Move (T k) (N k) F
abbrev Move.Ans (x : Move T N F) : Type := x.2.Ans (T x.1) (N x.1) D F
abbrev Halls := (k : Fin K) → Hall (T k) (N k) loads D F c
def answer (z : Crs (Base 128)) (x : Move T N F) (u : Halls T N loads D F c) : Keygen.Code (x.Ans T N D F × Halls T N loads D F c) :=
  (fun r => (r.1, update u x.1 r.2)) <$> inHall (T x.1) (N x.1) loads D F c n z x.2 (u x.1)
/-- The adversary names a committee, a session and a forgery. -/
abbrev Adversary := Crs (Base 128) → Prog (Move T N F) (Move.Ans T N D F) (Fin K × ℕ × Forgery types)
def forge (A : Adversary T N D F) : ℝ := (Env.random (laws Query.law Keygen.Whole.Stream.dist)).Pr do
  let z ← Moulin.Engine.draws Moulin.Engine.crs
  let r ← (A z).serve (answer T N loads D F c n z) fun _ => .start ..
  let k := r.1.1; let u := (r.2 k).1
  (u.2.1.length < T k ∧ ·) <$> u.2.2[r.1.2.1]?.elim (pure False) fun v => (host (T k) (N k) loads D F c).last r.1.2.2 v.2

/-! ## The layer for committee k -/
variable (k : Fin K)
/-- The string of committee k, with the rows of z at all further places. -/
def filled {N : ℕ} (s : Crs (Base N)) (z : Crs (Base 128)) : Crs (Base 128) :=
  ⟨s.a, s.ka, s.ca, s.cb, s.cm, s.Ae, fun j => if l : j.val < N then s.W ⟨j, l⟩ else z.W j⟩
/-- Moves in committee k pass on. The layer answers all others, and passes their calls of oracles on. -/
def serving (z : Crs (Base 128)) (x : Move T N F) (u : Halls T N loads D F c) :
    Prog (Many.Move (T k) (N k) F) (Many.Move.Ans (T k) (N k) D F) (x.Ans T N D F × Halls T N loads D F c) :=
  if e : x.1 = k then match x, e with | ⟨_, y⟩, rfl => (·, u) <$> call y
  else (answer T N loads D F c n z x u).via fun y => call (R := Many.Move.Ans (T k) (N k) D F) (.ask y)
def layer (A : Adversary T N D F) : Many.Adversary (T k) (N k) D F := fun s => do
  let z := filled s (← Moulin.Engine.draws Moulin.Engine.crs)
  (·.1.2) <$> (A z).serve (serving T N loads D F c n k z) fun _ => .start ..

/-! ## The claims -/
/-- The counts of Many, over all committees. -/
def Counted (A : Adversary T N D F) (qH M : ℕ) : Prop :=
  ∀ z, Law.Calls (fun x => Many.isOracle _ _ F x.2) (A z) qH ∧ Law.Calls (fun x => Many.isLate _ _ F x.2) (A z) M
def Always (p : ∀ K (T N : Fin K → ℕ) (_ : Table → Prop) (D : Tape) (E : Evaluator) (F : Primitives E) (_ : Count) (_ : ℕ),
    Adversary T N D F → Prop) : Prop := ∀ K T N loads D E F c n A, (∀ k, 2 ≤ T k ∧ T k ≤ N k ∧ N k ≤ 128) → p K T N loads D E F c n A
/-- **The split by committees.** -/
def Splits : Prop := Always fun _ T N loads D _ F c n A =>
  forge T N loads D F c n A ≤ ∑ k, Many.forge (T k) (N k) loads D F c n (layer T N loads D F c n k A)
/-- A step of signing in another committee costs 2 ^ 14 calls at most. -/
def Costs : Prop := Always fun _ T N loads D _ F c n A => ∀ qH M k, Counted T N D F A qH M →
  Many.Counted (T k) (N k) D F (layer T N loads D F c n k A) (qH + 16384 * M) M
/-- **Many committees**, for n starts of each party in each committee. -/
def Holds (b : Net.Bound) : Prop := Always fun _ T N loads D E F c n A => ∀ ε qH M, 0 ≤ ε → IdealKeygen.Blind E →
  IdealKeygen.Correct E ε → Counted T N D F A qH M → forge T N loads D F c n A ≤ ∑ k, ∑ h : Seat (N k) with h.val < T k, ∑ m ∈ range n,
    let T := T k; let N := N k; let X := layer _ _ loads D F c n k A
    let ρ := rules N N (rivals N h) 0 1; let P := (draw (alone T N F c h) N N (rivals N h) 0).after layout
    let B := Many.cell T N loads D F c n h m X
    P.trapdoorTerms ρ B + soundnessError 1 + Moulin.Engine.factor 1 * (P.hidingTerms ρ B + checks (qH + 32771 * M) +
      price (b T N F c ε (Solo.forger T N F c h.party (Many.soloist T N loads D F c n h m X)) (qH + 32771 * M) (M + 1)))
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, Holds (Net.replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → Holds (Net.replaced x (advStock passes pre S))

/-! ## Machines -/
variable {Machine : Type} (place : (k : Fin K) → Seat (N k) ↪ Machine)
/-- The adversary makes the moves above or corrupts a machine, which shows its states in all committees. -/
abbrev Thief := Crs (Base 128) → Prog (Move T N F ⊕ Machine)
  (Two (Move.Ans T N D F) fun _ => Fin K → Option (List (Many.Shown D (E := E)))) (Fin K × ℕ × Forgery types)
/-- The fall of a machine is the fall of each of its places. The game with machines is forge of this adversary, to
which the claims above apply. No further claim states this join. -/
def seated (A : Thief T N D F (Machine := Machine)) : Adversary T N D F := fun z => (A z).via fun
  | .inl x => call x
  | .inr a => each K fun k => if e : ∃ j, place k j = a then call (R := Move.Ans T N D F) ⟨k, .fall e.choose.party⟩ else pure none
/-- The fall of a machine counts as K moves. -/
def Seats : Prop := ∀ K (T N : Fin K → ℕ) D (E : Evaluator) (F : Primitives E) (Machine : Type) place (A : Thief T N D F (Machine := Machine)) qH M f,
  (∀ z, Law.Calls (Sum.elim (fun x => Many.isOracle _ _ F x.2) fun _ => false) (A z) qH ∧
    Law.Calls (Sum.elim (fun x => Many.isLate _ _ F x.2) fun _ => false) (A z) M ∧ Law.Calls Sum.isRight (A z) f) →
  Counted T N D F (seated T N D F place A) qH (M + K * f)
end Graupel.Adaptive.Keygen.Committees
