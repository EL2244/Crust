-- Counterpart under static corruption: `MoulinHelped.Model.PackedSteps`.
import MoulinHelped.Adaptive.Static.Model.CheckTerms
import MoulinHelped.Adaptive.Static.Model.PackedParty
/-! # The packed batch on replies and on values

This file is the static model at a given set of corrupt parties (the class Bad). It claims nothing on falls.

No party reads an opened value before round 11, so the relations of each round follow from the task and from reply 3.
Here γ n is reply n. The values of a run are one vector V: V true n is the total of kept place n, and V false (k n +
s) is slot s of plain place n. -/
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} (t : Task G)

/-- The outputs of the packed program in one slot, by group of attempts. -/
abbrev Coins := ℕ → Option (ℕ → Affine)
/-- The program after n rounds, which waits at round n + 4. -/
def prog : ℕ → Program Affine Coins
  | 0 => program t
  | n + 1 => match prog n with | .step cl k => k ((List.range cl.length).map fun j => (0, out t (n + 4) j)) | p => p
/-- The relations of the program in round n, from 4 to 11. -/
def claimsAt (n : ℕ) : List (Relation Affine) := match prog t (n - 4) with | .step cl _ => cl | _ => []
/-- The relations of round n, less the sharings x that their openings give. -/
def less (r : Broadcast G) (n : ℕ) (x : ℕ → Affine) : List SlotRelation :=
  leading t r n ++ (claimsAt t n).zipIdx.map fun y => ⟨y.1.pairs, y.1.v - x y.2, 0⟩
/-- The openings of round n, from 3 to 11. -/
def showsAt (r : Broadcast G) (n : ℕ) : List SlotRelation :=
  if n = 3 then (List.range (roots t)).map fun n => ⟨[(plainValue t n, plainValue t n)], 0, 0⟩
  else if n < 11 then less t r n fun j => plainValue t (start t n + j) else (claimsAt t 11).map fun x => ⟨x.pairs, x.v, 0⟩
variable (γ : ℕ → Broadcast G)
/-- The opened value number j of round 11 at slot s, with the output that it gives. -/
def got (s j : ℕ) : Fp × Affine := let y := ((γ 11).word (t.slots * j + s)).1
  (y, (if j < 2 * attemptGroups t then 0 else cell true (tieAt t (tiedOf t (γ 3) 11 j) s)) + y • 1)
/-- The noise values of slot s, once the program has ended. -/
def ends (s : ℕ) : Option Coins := match prog t 7 with
  | .step cl k => (match k ((List.range cl.length).map (got t γ s)) with | .done x => some x | _ => none)
  | _ => none
/-- The relations of round n that the check weighs. -/
def checkedAt (n : ℕ) : List SlotRelation :=
  if n = 3 then (List.range (roots t)).flatMap fun n => let β := given t false 3 n
    [⟨[(plainValue t n - β, plainValue t n + β)], 0, 0⟩, ⟨[(given t false 3 (roots t + n), β)], -1, 0⟩]
  else if n < 11 then less t (γ 3) n (out t n) else (claimsAt t 11).zipIdx.map fun y => ⟨y.1.pairs, y.1.v, fun s => (got t γ s y.2).2⟩
/-- All relations that the check weighs. -/
def checked : List SlotRelation := (List.range' 3 9).flatMap (checkedAt t γ)
/-- The unpacked products with their opened sums. -/
def spent : List OpenedRelation := (crossRelations t (γ 3)).zipIdx.map fun y => (y.1, ((γ 7).sum y.2).1)
/-- The first kept place mod P of the MAC keys and masks. -/
def mid : ℕ := (count t true).1 - 8 - t.macCount.1
/-- The noise of an attempt. -/
def coinOf (τ : ℕ) : Option (ℕ → Affine) := if τ < t.attempts then (ends t γ (τ % t.slots)).bind (· (τ / t.slots)) else none
/-- The outputs as shared values. -/
def outs : Outputs Affine := ⟨fun τ => (coinOf t γ τ).map fun _ => 0, fun
  | .keyMask => below 2816 (keptValue t)
  | .nonce τ => fun n => if (coinOf t γ τ).isSome then nonceCoeffs t (γ 3) τ n else 0
  | .cross τ => fun n => if (coinOf t γ τ).isSome ∧ n < 256 then keptValue t (2816 + 256 * τ + n) + ((γ 7).sum (256 * τ + n)).1 • 1 else 0
  | .noise τ => (coinOf t γ τ).getD 0 | .macKeys => below t.macCount.1 fun n => cell true (mid t + n) | _ => 0⟩
/-- The result of the steps. -/
def ended : PrepResult G := ⟨(outs t γ).revealed, fun i o x n => (eval t i o ((outs t γ).shared x n), match x with
  | .nonce τ => if (coinOf t γ τ).isSome ∧ n < 2816 then (points t i o true (2816 * candidateOf t (γ 3) τ + n)).2 else 0
  | .macKeys => if n < t.macCount.2 then (points t i o true (2816 * t.candidates + n)).2 else 0 | _ => 0)⟩

/-- The relations, the coins and the sums of the check. -/
structure Course where (l : List SlotRelation) (l' : List OpenedRelation) (r₀ : Kp × Kq) (σ : Kp) (τ₂ : Sums) (r₁ : Kp) (τ₄ : Sums) (r₂ : Kp)
/-- The value at 0 of the dealers' list in reply n. -/
def listed (n : ℕ) : Vals := ((fit G.point t.dealers.toFinset t.f (γ n).list).getD 0) 0
/-- The relations, coins and sums, as the replies γ give them. -/
def course : Course := ⟨checked t γ, spent t γ, wide (listed t γ 12), quad (listed t γ 12) 8, fun e => quad (γ 13).sum (8 * e),
  (wide (listed t γ 14)).1, fun e => quad (γ 15).sum (8 * e), (wide (listed t γ 16)).1⟩
/-- The first kept place of the check's values, or the first plain one. -/
def top (b : Bool) : ℕ := if b then rest t true + 2816 + 256 * t.attempts else (count t false).1 - 24
variable (y : Course) (v : Dealt) (x : ℕ)
/-- The field element at place n among the check's own values. -/
def ch (b : Bool) (n : ℕ) : Kp := ofCoords fun c => v b (top t b + n + c)
/-- The masks of the first fold. -/
def mask2 (e : ℕ) : Kp := ch t v true (32 + 8 * e)
/-- The masks of the second fold. -/
def mask4 (e : ℕ) : Kp := ch t v true (16 * (plan t).k1 + 32 + 8 * e)
/-- The packed part of the check after its first coins, on the values v of a party at the point x. -/
def c₁ := packedPart t (read v) x y.r₀.1 y.σ y.l
/-- The unpacked part after these coins. -/
def c₁' := plainPart t (read v) y.r₀.1 y.σ y.l y.l'
/-- The packed part after the first fold, with a random pair in front. -/
def c₃ := ((plan t).second.folded (c₁ t y v x) 0 0 y.r₁).cons (ch t v false 0) (ch t v false 8)
/-- The unpacked part after the first fold, with a random pair in front. -/
def c₃' := ((plan t).second.folded (c₁' t y v) (mask2 t v) y.τ₂ y.r₁).cons (ch t v true (16 * (plan t).k1 + 16)) (ch t v true (16 * (plan t).k1 + 24))
/-- The packed part after the second fold. -/
def c₅ := (plan t).fourth.folded (c₃ t y v x) 0 0 y.r₂
/-- The unpacked part after the second fold. -/
def c₅' := (plan t).fourth.folded (c₃' t y v) (mask4 t v) y.τ₄ y.r₂
variable (i : Party G)
/-- The weight of party i over the slots. -/
def mu (σ : Kp) : Kp := ∑ s ∈ range t.slots, (weight G.point t.parties i (slotAt s)).1 • σ ^ (s + 1)
/-- What party i sends in the first fold, before its pad. -/
def field2 (e : ℕ) : Kp := mu t i y.σ * (plan t).second.masked (c₁ t y v (G.point i)) 0 e +
  (weightIn t.dealers.toFinset i).1 • (plan t).second.masked (c₁' t y v) (mask2 t v) e
/-- The same in the second fold. -/
def field4 (e : ℕ) : Kp := mu t i y.σ * (plan t).fourth.masked (c₃ t y v (G.point i)) 0 e +
  (weightIn t.dealers.toFinset i).1 • (plan t).fourth.masked (c₃' t y v) (mask4 t v) e

/-- The party's points modulo P. -/
def vals (o : PartyState G) : Dealt := fun b n => (points t i o b n).1
def listSent (s echo : Finset (Party G)) (x : PartyState G → Vals) : Outgoing G (PartyState G) :=
  { body := fun o => { entry := fun _ => if i ∈ s then x o else 0 }, echo := echo, lists := i ∈ s }
def sumSent (n len : ℕ) (x : PartyState G → ℕ → Kp) : Outgoing G (PartyState G) :=
  { body := fun o => { sum := cut (len, 0) (ofP (flatten (x o)) + padOver i t.parties o.streams (.opening (.ofNat 32 n))) } }
/-- The party's entry in the last test. -/
def gate (o : PartyState G) : Vals := let v := vals t i o; let c := c₅ t y v (G.point i); let c' := c₅' t y v
  cat (24, 0) (ofP (flatten (nth ![c.x 0, c.y 0, quad (fitOf t i y.r₀ false o) 0])))
    (if i ∈ t.holders then cat (24, 0) (ofP (flatten (nth ![c'.x 0, c'.y 0, c'.z]))) (fitOf t i y.r₀ true o) else 0)
/-- Round n of party i, from 1 to 18. It reads the replies before n alone. -/
def sentAt (n : ℕ) : Outgoing G (PartyState G) := let y := course t γ; let D := t.dealers.toFinset
  if n ≤ 1 then {}
  else if n = 2 then { body := fun o => { deal := fun b => entry t i o b, toCoordinator := toldCovers t i o } }
  else if n = 3 then { echo := echo t i, body := fun o => { covered := covered t i {} 3 (showsAt t {} 3) o, toCoordinator := t.plan.roundingMessage t i o } }
  else if n < 11 then { body := fun o => { (if n = 4 then t.plan.audit t i o (γ 3) else {}) with
      covered := covered t i (γ 3) n (showsAt t (γ 3) n) o
      sum := if n = 7 then o.padded t i 7 (256 * t.attempts) fun j => (crossRelations t (γ 3))[j]?.elim 0 (onPoints (eval t i o)) else 0 } }
  else if n = 11 then { echo := echo t i, body := fun o => { covered := covered t i (γ 3) 11 (showsAt t (γ 3) 11) o } }
  else if n = 12 then listSent i D ∅ fun o => cat (8, 0) (narrow (ch t (vals t i o) true 0, 0))
    (narrow (ch t (vals t i o) true 8, (wide (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (points t i o true))).2))
  else if n = 13 then sumSent t i 13 (16 * (plan t).second.len - 16) fun o => field2 t y (vals t i o) i
  else if n = 14 then listSent i D ∅ fun o => narrow (ch t (vals t i o) true 16, 0)
  else if n = 15 then sumSent t i 15 (16 * (plan t).fourth.len - 16) fun o => field4 t y (vals t i o) i
  else if n = 16 then listSent i D ∅ fun o => narrow (ch t (vals t i o) true 24, 0)
  else if n = 17 then listSent i t.parties (echo t i) (gate t y i)
  else { echo := echo t i, step := .commit }
/-- The tests on reply n, which all parties make alike. -/
def Test (n : ℕ) : Prop := let y := course t γ; let fits := (fit G.point t.dealers.toFinset t.f (γ n).list).isSome
  if n = 3 then #(γ 3).audited = t.audits ∧ (γ 3).audited ⊆ range t.candidates
  else if n = 11 then ∀ s < t.slots, (ends t γ s).isSome
  else if n = 12 then fits ∧ y.σ ≠ 0 else if n = 14 then fits
  else if n = 16 then fits ∧ ∀ e ∈ Icc 1 (plan t).k2, y.r₂ ≠ (e : Kp)
  else if n = 17 then ∃ p ∈ fit G.point t.parties (deg t) fun j => cut (24, 0) ((γ 17).list j),
    ∃ w ∈ fit G.point t.holders t.f fun j => skip (24, 0) ((γ 17).list j),
      ∑ s ∈ range t.slots, y.σ ^ (s + 1) * (quad (curve (deg t) p (slotAt s)) 0 * quad (curve (deg t) p (slotAt s)) 8) +
        quad (w 0) 0 * quad (w 0) 8 = quad (w 0) 16
  else True
/-- All tests up to n pass. -/
def Goes (n : ℕ) : Prop := ∀ e ≤ n, Test t γ e

variable (V : Dealt)
/-- The values that slot s sees. -/
def atSlot (s : ℕ) : Dealt := fun b n => if b then V true n else V false (t.slots * n + s)
/-- The right side of relation number j in slot s, if that relation is mixed. -/
def rightOf (j s : ℕ) : Fp := let p := j - (2 * roots t + zeroed t 4)
  if 2 * roots t + zeroed t 4 ≤ j ∧ p < polysPerVector t then
    unmix (fun e => mixed t (p - p % polysPerUnit t + e % polysPerUnit t) (atSlot t V (e / polysPerUnit t))) (polysPerUnit t * s + p % polysPerUnit t) else 0
/-- Each packed relation holds in each slot, and each unpacked one holds. -/
def Met (l : List SlotRelation) (l' : List OpenedRelation) : Prop := (∀ x ∈ l.zipIdx, ∀ s < t.slots,
  onPoints (read (atSlot t V s)) (x.1.pairs, x.1.l) = x.1.z s (atSlot t V s) + rightOf t V x.2 s) ∧ MoulinHelped.Adaptive.Met V l'
/-- The gap of the relations x s of the slots beside the relation x', on the pieces that the round R reads. -/
def gapOf (R : Fold) (σ : Kp) (x : ℕ → InnerProduct) (x' : InnerProduct) : Kp :=
  R.gap x' - ∑ s ∈ range t.slots, σ ^ (s + 1) * ∑ e ∈ Ico (R.first * R.size) (R.len * R.size), (x s).x e * (x s).y e
/-- That gap in the second round of the check. -/
def gap1 : Kp := gapOf t (plan t).second y.σ (fun s => c₁ t y (atSlot t V s) (slotAt s)) (c₁' t y V)
def gap3 : Kp := gapOf t (plan t).fourth y.σ (fun s => c₃ t y (atSlot t V s) (slotAt s)) (c₃' t y V)
def gap5 : Kp := (c₅' t y V).gap 0 1 -
  ∑ s ∈ range t.slots, y.σ ^ (s + 1) * ((c₅ t y (atSlot t V s) (slotAt s)).x 0 * (c₅ t y (atSlot t V s) (slotAt s)).y 0)
/-- The coins at which a false claim turns true, for the first challenge and then for each fold. -/
def Bad0 : Finset (Kp × Kp) := {r | ¬ Met t V y.l y.l' ∧ r.2 ≠ 0 ∧ gap1 t { y with r₀ := (r.1, y.r₀.2), σ := r.2 } V = 0}
def Bad1 : Finset Kp := {r | gap1 t y V ≠ 0 ∧ gap3 t { y with r₁ := r } V = 0}
def Bad2 : Finset Kp := {r | gap3 t y V ≠ 0 ∧ gap5 t { y with r₂ := r } V = 0}
/-- The sums that true messages give in the first fold. -/
def sum2 (e : ℕ) : Kp := ∑ s ∈ range t.slots, y.σ ^ (s + 1) * (plan t).second.masked (c₁ t y (atSlot t V s) (slotAt s)) 0 e +
  (plan t).second.masked (c₁' t y V) (mask2 t V) e
/-- The same in the second fold. -/
def sum4 (e : ℕ) : Kp := ∑ s ∈ range t.slots, y.σ ^ (s + 1) * (plan t).fourth.masked (c₃ t y (atSlot t V s) (slotAt s)) 0 e +
  (plan t).fourth.masked (c₃' t y V) (mask4 t V) e

/-- The slot serves nothing. -/
def Spare (n s : ℕ) : Prop := if n < 22 * polysPerVector t then 256 ≤ polysPerUnit t * s + n % polysPerUnit t else t.attempts ≤ t.slots * ((n - 22 * polysPerVector t) / 764) + s
/-- The places whose values are drawn again: the mixing masks, each sign at a slot that serves, the masks, the nonces of
unaudited candidates, the key mask and the masks of the cross terms. -/
def Free (r : Broadcast G) (b : Bool) (n : ℕ) : Prop :=
  if b then (∃ p < polysPerVector t, ∃ s < t.slots, n = tieAt t (tiedOf t r 6 p) s) ∨
    (∃ j < 242 * attemptGroups t, ∃ s < t.slots, n = tieAt t (11 * polysPerUnit t * t.candidates + j) s) ∨ rest t true ≤ n ∧ n < top t true ∨
    mid t ≤ n ∧ n < (count t true).1 - 8
  else let e := n / t.slots; (∃ p < polysPerVector t, e = mixAt t p) ∨
    rest t false ≤ e ∧ e < top t false ∧ ¬ (e < rest t false + roots t ∧ Spare t (e - rest t false) (n % t.slots))
/-- The move of a tie in slot s, if the values move by the given vector. -/
def tieMove (δ : Bool → Vals) (s n : ℕ) : Fp := let g := n / width t
  if g < mixing t then unmix (fun p => (δ false (t.slots * (width t * (g - g % polysPerUnit t + p % polysPerUnit t) + n % width t) + p / polysPerUnit t)).1) (polysPerUnit t * s + g % polysPerUnit t)
  else if g < mixing t + tied t then (δ true (tieAt t (n - width t * mixing t) s)).1 else 0
end MoulinHelped.Adaptive.Packed
