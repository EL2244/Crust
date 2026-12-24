-- Counterpart under static corruption: `MoulinHelped.Model.PackedParty`.
import MoulinHelped.Adaptive.Static.Model.Party
/-! # An honest party of a packed batch, and the choice of engine

This file is the static model at a given set of corrupt parties (the class Bad). It claims nothing on falls.

In a packed batch each party opens a relation by sending its value on its points less its point of a fresh cover, to
the coordinator alone. The coordinator gives most opened values back as points. The root β of an opened square differs
from slot to slot, so the coordinator gives β and δ = 1 / β as packed values, a sign enters as the pair (a, δ), and
the check adds the relations (a - β)(a + β) = 0 and δ β = 1. Relation number g weighs γ^g σ^(h + 1) in slot h, so errors
cannot cancel across slots. A party that is no holder keeps no outputs, tests no tag and ends at the commit point.

The smaller audit of a packed batch has no theorem on the rate at which it catches false rounding. That an honest
packed batch ends is shown in the static family, and only for the numbers of slots that the rule of selection picks, which picks none for f
below 3. -/
open Moulin Moulin.Proof.Nonce MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
namespace Packed
variable {G : Setup} {β : Type} (t : Task G)

/-- Polynomial g that reply n gave in deal b. -/
def given (b : Bool) (n g : ℕ) : Affine := cell b (place t b n + g)
/-- The plain dealt values after the mixing masks. -/
def plainValue (n : ℕ) : Affine := cell false (rest t false + n)
/-- The kept dealt values after the tied covers. -/
def keptValue (n : ℕ) : Affine := cell true (rest t true + n)
/-- The tied cover of opening j in round 6 (a nonce mask in use) or in round 11 (an output of the noise program). -/
def tiedOf (r : Broadcast G) (n j : ℕ) : ℕ := let e := 11 * polysPerUnit t
  if n = 6 then e * candidateOf t r (j / e) + j % e else e * t.candidates + j - 2 * attemptGroups t
/-- The cover of opening j in round n, where r is reply 3. -/
def coverOf (r : Broadcast G) (n j : ℕ) : ℕ := if n = 5 ∧ j < polysPerVector t then mixAt t j
  else if j < ahead t n ∨ n = 11 ∧ 2 * attemptGroups t ≤ j then width t * mixing t + tiedOf t r n j
  else width t * (mixing t + tied t) + start t n + j - ahead t n
/-- The fresh sharing that masked opening j of round n gives. -/
def out (n j : ℕ) : Affine := plainValue t (start t n + j) + given t false n (if n = 5 then polysPerVector t + j else j)
/-- The sharing that mixed opening p gives. -/
def mixed (p : ℕ) : Affine := cell false (mixAt t p) + given t false 5 p
/-- Slot s of nonce polynomial p, as a kept value. -/
def nonceSlot (r : Broadcast G) (p s : ℕ) : Affine := cell true (tieAt t (tiedOf t r 6 p) s) + given t true 6 (t.slots * p + s)
/-- Vector e of n in the block of polynomial p, at p. -/
def inBlock (n e p : ℕ) : ℕ := 44 * polysPerUnit t * (n * (p / (44 * polysPerUnit t)) + e) + p % (44 * polysPerUnit t)
/-- Sign n under the weight w, as the pair (w a, δ). -/
def sign (w : Fp) (n : ℕ) : Affine × Affine := (w • plainValue t n, given t false 3 (roots t + n))
/-- A weighted sum of 14 signs of a block, as pairs. -/
def signs (w : Fin 14 → ℤ) (p : ℕ) : List (Affine × Affine) := List.ofFn fun e => sign t ((w e : Fp) / 2) (inBlock t 22 e p)
/-- The part of the batch program that runs slot by slot: the factors of each nonce coordinate, the bits, and the noise
and masks. -/
def program : Program Affine (ℕ → Option (ℕ → Affine)) := .step ((List.range (zeroed t 4)).map fun j =>
    let e := j / (44 * polysPerUnit t); let p := inBlock t 1 (e / 3) (j % (44 * polysPerUnit t))
    if 3 * polysPerVector t ≤ j then ⟨[sign t 2⁻¹ (19 * polysPerVector t + j)], (2⁻¹ : Fp) • 1, false⟩ else if e % 3 = 0 then ⟨signs t V p, 0, false⟩
    else if e % 3 = 1 then ⟨(List.range' 14 7).map fun e => sign t 2⁻¹ (inBlock t 22 e p), (7 / 2 : Fp) • 1, false⟩
    else ⟨[sign t 1 (inBlock t 22 21 p)], 0, false⟩)
  fun _ => noiseAndMasks (attemptGroups t) fun g j => out t 4 (3 * polysPerVector t + 764 * g + j)
/-- A relation on packed values: in each slot s the products plus l give z s, a kept or opened value. A mixed opening has z = 0 here, and the check adds its right side apart. -/
structure SlotRelation where (pairs : List (Affine × Affine)) (l : Affine := 0) (z : ℕ → Affine := 0)
/-- The mixed openings of round 5 and the nonce openings of round 6. -/
def leading (r : Broadcast G) (n : ℕ) : List SlotRelation := (List.range (ahead t n)).map fun p => let u := p / polysPerUnit t
  if n = 5 then ⟨signs t M p ++ [(out t 4 (inBlock t 3 0 p), out t 4 (inBlock t 3 1 p))], 0, 0⟩
  else ⟨[(out t 4 (inBlock t 3 2 p), ∑ e ∈ range 44, (Pal (u % 44) e : Fp) • mixed t (polysPerUnit t * (u - u % 44 + e) + p % polysPerUnit t))], 0, nonceSlot t r p⟩
/-- The nonce of attempt τ by coefficient. -/
def nonceCoeffs (r : Broadcast G) (τ : ℕ) : ℕ → Affine :=
  below 2816 fun g => nonceSlot t r (polysPerUnit t * (11 * τ + g / 256) + g % 256 % polysPerUnit t) (g % 256 / polysPerUnit t)
/-- The products of nonces with the key mask, less their masks. They open unpacked among the dealers. -/
def crossRelations (r : Broadcast G) : List (List (Affine × Affine) × Affine) := (List.range (256 * t.attempts)).map fun n => ((List.range 11).map fun b =>
  (scaleOf t.row b • slot (nonceCoeffs t r (n / 256)) b (n % 256), slot (keptValue t) b (255 - n % 256)), -keptValue t (2816 + n))
variable (i : Party G)
/-- The relations l of round n on the party's points, each less its cover. -/
def covered (r : Broadcast G) (n : ℕ) (l : List SlotRelation) (o : PartyState G) : Vals := ofP fun j =>
  l[j]?.elim 0 fun x => onPoints (eval t i o) (x.pairs, x.l) - covers t i o (coverOf t r n j)
/-- An echo goes from each party of the batch to each holder. -/
def echo : Finset (Party G) := if i ∈ t.holders then t.parties else {i}

/-- Rounds 4 to 11. It gives the result in each slot, all relations and the opened cross products. -/
def openings (r₃ : Broadcast G) : Program Affine β → ℕ → List SlotRelation → Vals → PreCommit G ((ℕ → Option β) × List SlotRelation × Vals)
  | .step cl k, n, seen, u => if n < 11 then
      let less (x : ℕ → Affine) := leading t r₃ n ++ cl.zipIdx.map fun y => ⟨y.1.pairs, y.1.v - x y.2, 0⟩
      .send { body := fun o => { (if n = 4 then t.plan.audit t i o r₃ else {}) with
           covered := covered t i r₃ n (less fun j => plainValue t (start t n + j)) o
           sum := if n = 7 then o.padded t i 7 (256 * t.attempts) fun j => (crossRelations t r₃)[j]?.elim 0 (onPoints (eval t i o)) else 0 } }
        fun r _ => openings r₃ (k ((List.range cl.length).map fun j => (0, out t n j))) (n + 1) (seen ++ less (out t n))
          (if n = 7 then r.sum else u)
    else .send { echo := echo t i, body := fun o => { covered := covered t i r₃ n (cl.map fun x => ⟨x.pairs, x.v, 0⟩) o } } fun r _ =>
      let got (s j : ℕ) : Fp × Affine := let y := (r.word (t.slots * j + s)).1
        (y, (if j < 2 * attemptGroups t then 0 else cell true (tieAt t (tiedOf t r₃ n j) s)) + y • 1)
      let ends (s : ℕ) := match k ((List.range cl.length).map (got s)) with | .done x => some x | _ => none
      if ∀ s < t.slots, (ends s).isSome then .done (ends, seen ++ cl.zipIdx.map fun y => ⟨y.1.pairs, y.1.v, fun s => (got s y.2).2⟩, u) else .fail
  | _, _, _, _ => .fail

/-- The weight that carries the Hadamard mixing into the check, at the point x. -/
def mixWeight (r σ : Kp) (e x : ℕ) : Kp := ∑ s ∈ range t.slots, (weight slotAt (range t.slots) s x).1 •
  (unmix (fun p => r ^ (p % polysPerUnit t) * σ ^ (p / polysPerUnit t + 1)) (polysPerUnit t * s + e) * (σ ^ (s + 1))⁻¹)
/-- The packed part of the check on the values v of the party at the point x. -/
def packedPart (v : Affine → Fp) (x : ℕ) (r σ : Kp) (l : List SlotRelation) : InnerProduct :=
  let w := combined v r (l.map fun y => ((y.pairs, y.l), 0)); let n := (l.map (·.pairs.length)).sum
  ⟨fun e => if e < n then w.x e else if e = n then -w.z else if e ≤ n + polysPerUnit t then
      -∑ u ∈ range (11 * t.attempts), v (mixed t (polysPerUnit t * u + e - n - 1)) • r ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1) else 0,
    fun e => if e < n then w.y e else if e = n then 1 else if e ≤ n + polysPerUnit t then mixWeight t r σ (e - n - 1) x else 0, 0⟩
/-- The unpacked part, on the cross products, with the right sides of the packed relations. -/
def plainPart (v : Affine → Fp) (r σ : Kp) (l : List SlotRelation) (l' : List OpenedRelation) : InnerProduct :=
  let w := combined v r l'; ⟨fun e => r ^ l.length * w.x e, w.y, r ^ l.length * w.z +
    (l.zipIdx.map fun y => ∑ s ∈ range t.slots, v (y.1.z s) • (r ^ (y.2 + 1) * σ ^ (s + 1))).sum⟩
/-- The element of Kp at place n. -/
def quad (x : Vals) (n : ℕ) : Kp := (wide (skip (n, 0) x)).1
/-- The opening of one fold in round n, on both parts at once. -/
def foldRound (n : ℕ) (R : Fold) (σ : Kp) (x x' : PartyState G → InnerProduct) (m : PartyState G → ℕ → Kp) : PreCommit G Sums := do
  let μ : Kp := ∑ s ∈ range t.slots, (weight G.point t.parties i (slotAt s)).1 • σ ^ (s + 1)
  let (r, _) ← exchange { body := fun o => { sum := cut (16 * R.len - 16, 0) (ofP (flatten fun e => μ * R.masked (x o) 0 e +
    (weightIn t.dealers.toFinset i).1 • R.masked (x' o) (m o) e) + padOver i t.parties o.streams (.opening (.ofNat 32 n))) } }
  pure fun e => quad r.sum (8 * e)
/-- The random combination for the degree test of deal b, over dealt and given values. -/
def fitOf (r : Kp × Kq) (b : Bool) (o : PartyState G) : Vals := let x := points t i o b
  let n := ((count t b).1 - 8, (count t b).2 - 32); let g := place t b 11 - (count t b).1
  fitSum (n.1 + g, n.2) r (cat n x (cat (g, 0) (skip (n.1 + 8, 0) x) (skip n x)))
/-- The batched check of a packed batch, with the slot challenge σ ≠ 0. -/
def check (l : List SlotRelation) (l' : List OpenedRelation) : PreCommit G Unit := do
  let P := plan t; let v := eval t i; let D := t.dealers.toFinset
  let ch (o n) := quad (points t i o true) (rest t true + 2816 + 256 * t.attempts + n)
  let x₀ (o n) := quad (points t i o false) ((count t false).1 - 24 + n)
  let y := (← fitted D t.f (← listing i D ∅ fun o => cat (8, 0) (narrow (ch o 0, 0))
    (narrow (ch o 8, (wide (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (points t i o true))).2)))) 0
  let r₀ := wide y; let σ := quad y 8
  require (σ ≠ 0)
  let c₁ (o) := packedPart t (v o) (G.point i) r₀.1 σ l; let c₁' (o) := plainPart t (v o) r₀.1 σ l l'; let ρ₂ (o e) := ch o (32 + 8 * e)
  let τ₂ ← foldRound t i 13 P.second σ c₁ c₁' ρ₂
  let (r₁, _) ← openCoin t i fun o => narrow (ch o 16, 0)
  let c₃ (o) := (P.second.folded (c₁ o) 0 0 r₁).cons (x₀ o 0) (x₀ o 8)
  let c₃' (o) := (P.second.folded (c₁' o) (ρ₂ o) τ₂ r₁).cons (ch o (16 * P.k1 + 16)) (ch o (16 * P.k1 + 24))
  let ρ₄ (o e) := ch o (16 * P.k1 + 32 + 8 * e)
  let τ₄ ← foldRound t i 15 P.fourth σ c₃ c₃' ρ₄
  let (r₂, _) ← openCoin t i fun o => narrow (ch o 24, 0)
  require (∀ e ∈ Icc 1 P.k2, r₂ ≠ (e : Kp))
  let e ← listing i t.parties (echo t i) fun o => let x := P.fourth.folded (c₃ o) 0 0 r₂; let x' := P.fourth.folded (c₃' o) (ρ₄ o) τ₄ r₂
    cat (24, 0) (ofP (flatten (nth ![x.x 0, x.y 0, quad (fitOf t i r₀ false o) 0])))
      (if i ∈ t.holders then cat (24, 0) (ofP (flatten (nth ![x'.x 0, x'.y 0, x'.z]))) (fitOf t i r₀ true o) else 0)
  let p ← fitted t.parties (deg t) fun j => cut (24, 0) (e j)
  let w := (← fitted t.holders t.f fun j => skip (24, 0) (e j)) 0
  require (∑ s ∈ range t.slots, σ ^ (s + 1) * (quad (curve (deg t) p (slotAt s)) 0 * quad (curve (deg t) p (slotAt s)) 8) +
    quad w 0 * quad w 8 = quad w 16)

/-- The packed engine, from the deal to the commit point. Only holders pass. -/
def engine : PreCommit G (PrepResult G) := do
  let _ ← exchange { body := fun o => { deal := fun b => entry t i o b, toCoordinator := toldCovers t i o } }
  let (r, _) ← exchange { echo := echo t i, body := fun o =>
    { covered := covered t i {} 3 ((List.range (roots t)).map fun n => ⟨[(plainValue t n, plainValue t n)], 0, 0⟩) o, toCoordinator := t.plan.roundingMessage t i o } }
  require (#r.audited = t.audits ∧ r.audited ⊆ range t.candidates)
  let (ends, l, u) ← openings t i r (program t) 4 ((List.range (roots t)).flatMap fun n => let β := given t false 3 n
    [⟨[(plainValue t n - β, plainValue t n + β)], 0, 0⟩, ⟨[(given t false 3 (roots t + n), β)], -1, 0⟩]) 0
  check t i l ((crossRelations t r).zipIdx.map fun y => (y.1, (u y.2).1))
  let _ ← exchange { echo := echo t i, step := .commit }
  require (i ∈ t.holders)
  let coin (τ : ℕ) := if τ < t.attempts then (ends (τ % t.slots)).bind (· (τ / t.slots)) else none
  pure ⟨fun τ => (coin τ).map fun _ => 0, fun i o x n => match x with
    | .keyMask => (eval t i o (below 2816 (keptValue t) n), 0)
    | .nonce τ => if (coin τ).isSome ∧ n < 2816 then (eval t i o (nonceCoeffs t r τ n), (points t i o true (2816 * candidateOf t r τ + n)).2) else 0
    | .cross τ => if (coin τ).isSome ∧ n < 256 then (eval t i o (keptValue t (2816 + 256 * τ + n)) + (u (256 * τ + n)).1, 0) else 0
    | .noise τ => (eval t i o ((coin τ).getD 0 n), 0)
    | .macKeys => cut t.macCount (skip ((count t true).1 - 8 - t.macCount.1, 2816 * t.candidates) (points t i o true)) n | _ => 0⟩
end Packed
variable {G : Setup} (t : Task G) (P : Plan) (i : Party G)
/-- An honest party's steps up to the commit point: a first round of nonces, and then the packed engine, or the deal with
the plain engine. In a resharing the commit point is the echo after the deal. -/
def Plan.party : PreCommit G (PrepResult G) := do
  let _ ← exchange {}
  if t.slots ≠ 0 then Packed.engine t i else
  let _ ← exchange { body := fun o => { deal := fun b => P.entry t i o b } }
  if t.receivers = ∅ then P.engine t i else do
    let _ ← exchange { echo := t.parties ∪ t.receivers, step := .commit }
    pure ⟨fun _ => none, fun i o => fun
      | .keyMask => P.points t i o true | .part => if i ∈ t.parties then P.outputs t true [i] fun _ => o.curve t i true 0 else 0 | _ => 0⟩
end MoulinHelped.Adaptive
