import Refine.SeedEngine.Statement.Honest
import Refine.SeedEngine.Statement.LinkModel
/-! # The rows and the gap of the link are those of the model

These claims read no code. A memory of values holds the values of wires in the place of points. On it the rows of the link state that
the tree accepts, and the gap is the tested residue of the model. On points, rows and gap share those of the values. Typed and Shares
hold no vector modulo p. So the gap modulo p that the code sends (LinkGaps) is joined to no honest value. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open _root_.SeedEngine (slack claimed gammaWeight parts hat AcceptsAt)
open Common (Bytes)

/-! ## Rows -/
/-- The wires that take the rows of the dealers are distinct. -/
def RowsApart (P : Plan) : Prop := ((dealers P).flatMap fun d => [d.left.val, d.right.val, d.claims.val, d.last.val]).Nodup
/-- The rows of dealer d hold on the wires r: left times right is the claim in each layer, and the parts of the last row add up to zero. -/
def RowsHold (r : ℕ → Vec) (d : Dealer) : Prop := (r d.left.val).mul (r d.right.val) = r d.claims.val ∧ (r d.last.val).ks.sum = 0
/-- **The rows hold exactly if the tree accepts** the list, from the claim of the notes and under the coins of the listed parts. -/
def RowsAccept : Prop := ∀ P y g χ v, Plain P → LinkOk P → RowsApart P → ∀ d ∈ dealers P, (∀ w ∈ leafWires P d, v.points w = v.values w) →
  (RowsHold (rowsOf P y g χ v).points d ↔ AcceptsAt first (leaves P y χ v d) d.depth.val (claimOf χ d (noteAt P v))
    (partOf P v d) (linkCoin g d.owner.val (pair (replyAt P v d.list.val).ks)))

/-- The numbers N_t and k_t that the bits of the sums u hold. -/
def numberN (x : Mem) (u : Sums) (t : ℕ) : ℕ := let m := u.modulus.val
  SeedEngine.number (fun i : Fin (widthN m) => weightOfN m i) fun i => decide ((x.values u.nu_bits.val).ks.getD (widthN m * t + i) 0 = 1)
def numberK (x : Mem) (u : Sums) (t : ℕ) : ℕ := let m := u.modulus.val
  SeedEngine.number (fun i : Fin (widthK m) => 2 ^ i.val) fun i => decide ((x.values u.quotients.val).ks.getD (widthK m * t + i) 0 = 1)
/-- **The leaves multiply to the claim exactly if the weighted slack is zero**, for all notes e and all bits. -/
def ProductSlack : Prop := ∀ P x y χ (e : Sums → ℕ → ℕ), LinkOk P → Typed P x → ∀ d ∈ dealers P,
  (∏ b : List.Vector Bool d.depth.val, leaves P y χ x d b.toList = claimOf χ d e ↔ (d.sums.val.map fun u => let m := u.modulus.val
    ∑ t ∈ range (sumCount m), χ (9 * m + t) * (slack (modValue m) (sumZ P y x d m t) (e u t) (numberN x u t) (numberK x u t) : Expo)).sum = 0)

/-- Dealer d entered N, k, its notes and its list by the rules, and the replies show the notes and the list less its mask. -/
structure DealsTruly (P : Plan) (y : Linked) (g : Bytes) (χ : ℕ → Expo) (v : Mem) (d : Dealer) : Prop where
  sums : ∀ u ∈ d.sums.val, v.values u.nu_bits.val = bitsOfN v u ∧ v.values u.quotients.val = bitsOfK P y v d u ∧
    replyAt P v u.gaps.val = noteOf P y v d u
  list : v.points (listWire P d) = (enterList P y g χ v d).values (listWire P d)
  mask : (v.values (listMask P d)).Fills (deg P) 1 .K (d.depth.val * (d.depth.val + 1))
  reply : replyAt P v d.list.val = (v.points (listWire P d)).sub (v.values (listMask P d))
/-- **An honest dealer meets its rows.** Typed admits no vector modulo p, so this has no case for a dealer with sums modulo p, also if
it has sums modulo q. -/
def HonestRows : Prop := ∀ P y g χ v, Plain P → LinkOk P → RowsApart P → Shaped P y → Typed P v → ∀ d ∈ dealers P,
  (∀ w ∈ leafWires P d, v.points w = v.values w) → DealsTruly P y g χ v d → RowsHold (rowsOf P y g χ v).points d

/-! ## The gap -/
/-- A tie is a lane of a vector of ties under the modulus m. It has a weight in each sum t and a side. -/
abbrev Tie (P : Plan) (m : ℕ) := (i : {i : Fin P.ties.val.length // modOf P i = m}) × Fin (tied P i.1)
abbrev Res (m : ℕ) := ZMod (modValue m)
def tieWeight (P : Plan) (y : Linked) (m t : ℕ) (ι : Tie P m) : Res m := (((y.weights[ι.1.1.val]!)[t]!).getD ι.2 0 : ℕ)
def sideAt (P : Plan) (x : Mem) (m : ℕ) (ι : Tie P m) : Res m := (((sides P ι.1.1).flatMap fun w => residues m (x.points w)).getD ι.2 0 : ℕ)
/-- The vectors of numbers of a dealer under the modulus m, and the numbers of all dealers in tie ι, where a l i ι is the factor of
number i of vector l. -/
def numbersUnder (P : Plan) (d : Dealer) (m : ℕ) : List ℕ := (nats d.numbers.val).filter fun l => (numbersAt P l).modulus.val = m
def numbersIn (P : Plan) (x : Mem) (m : ℕ) (a : ℕ → ℕ → Tie P m → Res m) (ι : Tie P m) : Res m := ((dealers P).map fun d =>
  ((numbersUnder P d m).map fun l => ∑ i ∈ range (numbersAt P l).count.val, a l i ι * numberAt P x l i).sum).sum
/-- The factors in the state are those of the model for the factors a. -/
def Factored (P : Plan) (y : Linked) (m : ℕ) (a : ℕ → ℕ → Tie P m → Res m) : Prop := ∀ d ∈ dealers P, ∀ l ∈ numbersUnder P d m,
  ∀ i < (numbersAt P l).count.val, ∀ t < sumCount m, factor P y l t i = hat (tieWeight P y m t) (a l i)
/-- The sides of all ties are there. -/
def SidesThere (P : Plan) (x : Mem) : Prop := ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (x.points w).There
/-- f on the sums of a dealer under the modulus m, or zero if it has none. -/
def under (d : Dealer) (m : ℕ) (f : Sums → ℕ) : ℕ := ((d.sums.val.filter (·.modulus.val = m)).map f).sum
/-- **The parts of Δ_t add up to the tested residue of the model**, the left side of TieError. So they have its right side too, for all
numbers N and k. A direct factor stands in the tie of its own lane alone. Typed and SidesThere admit no tie modulo p, so this has no
case on a plan with such a tie. -/
def GapError : Prop := ∀ P y v m, Plain P → LinkOk P → Typed P v → SidesThere P v →
  let ν (d : Dealer) (t : ℕ) : ℕ := under d m fun u => residue m (v.points u.nu.val) t
  let e (d : Dealer) (t : ℕ) : ℕ := under d m (noteAt P v · t)
  (∀ t, ∑ s ∈ range P.terms.slots.val, gapAt (Res m) P y v m s t =
    ((dealers P).map fun d => (ν d t + e d t : Res m)).sum - ∑ ι, tieWeight P y m t ι * sideAt P v m ι) ∧
  (∀ a, Factored P y m a → ∀ t < sumCount m, ∀ N k : Dealer → ℕ, ∑ s ∈ range P.terms.slots.val, gapAt (Res m) P y v m s t =
    ∑ ι, tieWeight P y m t ι * (numbersIn P v m a ι - sideAt P v m ι) + ((dealers P).map fun d => (ν d t - N d : Res m)).sum -
      ((dealers P).map fun d => (slack (modValue m) (sumZ P y v d m t) (e d t) (N d) (k d) : Res m)).sum) ∧
  ∀ l < P.numbers.val.length, (numbersAt P l).modulus.val = m → ∀ j a, (numbersAt P l).factors = .Direct j a →
    ∀ i < (numbersAt P l).count.val, ∀ t,
      factor P y l t i = hat (tieWeight P y m t) fun ι => if ι.1.1.val = j.val ∧ ι.2.val = i then a.val else 0
/-- All ties under the modulus m hold on v, for factors that the state holds. -/
def TiesHold (P : Plan) (y : Linked) (v : Mem) (m : ℕ) : Prop := ∃ a, Factored P y m a ∧ ∀ ι, numbersIn P v m a ι = sideAt P v m ι
def NotesTrue (P : Plan) (y : Linked) (v : Mem) : Prop :=
  ∀ d ∈ dealers P, ∀ u ∈ d.sums.val, v.points u.nu.val = v.values u.nu.val ∧ replyAt P v u.gaps.val = noteOf P y v d u
/-- **The gap is zero** if all ties hold and all notes are true. Typed and SidesThere admit no tie modulo p, so this has no case on a
plan with such a tie, and the half on gapOfP speaks of no tie. -/
def GapZero : Prop := ∀ P y v, Plain P → LinkOk P → Typed P v → SidesThere P v → NotesTrue P y v →
  (TiesHold P y v 0 → ∑ s ∈ range P.terms.slots.val, gapOf P y v s = 0) ∧ (TiesHold P y v 1 → ∑ s ∈ range P.terms.slots.val, gapOfP P y v s = 0)

/-! ## On points -/
/-- **Rows and gap are shared.** Let the holders in S hold the public vectors of v, and let their wires share those of v with degree f.
Lists and the residues ν stand in slot 0. Then the wires of the first line share those of v, and so do the part of the last row and the
parts of the gaps in each slot. Shares is false modulo p. So the clause on gaps has no case, in either half, if a dealer has sums modulo
p or a tie lies modulo p. -/
def LinkShares : Prop := ∀ P y g χ (x : ℕ → Mem) (v : Mem) S f, RowsApart P → (∀ j ∈ members S, (x j).publics = v.publics) →
  let On (w s : ℕ) := Shares P (node P w).ring (node P w).count.val s S f (fun j => (x j).points w) (v.points w)
  let r (m : Mem) := (rowsOf P y g χ m).points
  (∀ d ∈ dealers P, On (listWire P d) 0 → (∀ w ∈ leafWires P d, On w (node P w).slot.val) →
    (∀ w ∈ [d.left.val, d.right.val, d.claims.val], Shares P .K d.depth.val 0 S f (fun j => r (x j) w) (r v w)) ∧
    ∀ s, OnCurve (pointE (deg P)) (slotE P.terms s) S f (fun j => (r (x j) d.last.val).ks.getD s 0) ((r v d.last.val).ks.getD s 0)) ∧
  ((∀ d ∈ dealers P, ∀ w ∈ nuWires d, On w 0) → (∀ i < P.ties.val.length, ∀ w ∈ sides P i, On w (node P w).slot.val) →
    ∀ s, OnCurve (fun j => inF (pointQ j)) (inF (slotQ s)) S f (fun j => gapOf P y (x j) s) (gapOf P y v s) ∧
      OnCurve (fun j => inP (pointS j)) (inP (-s)) S f (fun j => gapOfP P y (x j) s) (gapOfP P y v s))

/-- All claims of this file. -/
def LinkJoined : Prop := RowsAccept ∧ ProductSlack ∧ HonestRows ∧ GapError ∧ GapZero ∧ LinkShares

end Refine.SeedEngine.Batch
