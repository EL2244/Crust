import Refine.SeedEngineFirm.Statement.Relay
import Refine.SeedEngineFirm.Statement.HonestFit
import Refine.SeedEngine.Statement.HonestShort
/-! # A round among honest senders shows values

These claims read no code. All senders follow the machine of a party on keys of one set-up. -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- v holds count values of a ring, as a reply does. -/
def Values (ring : Ring) (count : ℕ) (v : Vec) : Prop := ∃ b, decode ring count b = some v
/-- Points of bits lie in E. Points modulo 2^n are held in n bits or more and lie in the Galois ring, and elements of its check ring have n bits. -/
def Inside (m : ℕ) : Ring → Vec → Prop
  | .Bit, v => ∀ y ∈ v.ks, ∃ a < 2 ^ m, inE m a = y
  | .Z n, v => v.In (.Z n) ∧ v.Points m n.val
  | .L n, v => v.In (.L n)
  | _, _ => True
/-- Lane by lane, the points y of the holders in S share the values v in slot s with degree d. -/
def Shared (P : Plan) (ring : Ring) (count s S d : ℕ) (y : ℕ → Vec) (v : Vec) : Prop :=
  let On {R : Type} [CommRing R] (A : Batch.Reading R) := A.Shares count s S d y ((A.lanes v).getD · 0)
  Values ring count v ∧ (∀ j ∈ members S, Inside (deg P) ring (y j)) ∧ match ring with
    | .Residue => On readQ
    | .F => On readF
    | .Short => On readS
    | .P26 => On readT
    | .Z n | .L n => On (readZ P n.val)
    | _ => On (readE P)

/-! ## Draws -/
/-- The sum of all pieces of count values of a ring, from place a of the region G on. -/
def allPieces (aes : Cipher) (t : keys.Terms) (setup : Bytes) (seed : ℕ → Bytes) (rid : Bytes) (G : Region) (ring : Ring) (count a : ℕ) : Vec :=
  let X (i : ℕ) (κ : Bytes) : ℕ := cellAt aes t.long κ G (a + i)
  let all {R : Type} [AddCommMonoid R] (g : ℕ → Bytes → R) := (List.range count).map fun i => overAll t setup seed rid G (g i)
  match ring with
  | .Residue => .q (all (X · ·))
  | .F => .f (all fun i κ => fOf ((List.range 11).map fun c => X (11 * i + c) κ))
  | .Short => .ten (all (X · ·))
  | .P26 => .p26 (all fun i κ => pOf ((List.range 26).map fun c => X (26 * i + c) κ))
  | .Z n => .two n.val (all (X · ·))
  | .L n => .two n.val (all fun i κ => along (genL n.val) 256 fun c => X (256 * i + c) κ)
  | _ => .k (all fun i κ => pieceK ring (longTape aes t.long κ) (2 * G.start.val + a) i)
/-- **Drawn points share the sum of the pieces** with degree f in the slot of their region, under any name and for any choice D of regions.
Modulo 2^n they do so in all bits that are held. A holder that knows the values holds this sum. -/
def DrawsShare : Prop := ∀ aes P setup seed A k rid (D : ℕ → Prop) (x : ℕ → Mem), FirmOk P → OneSetup P.terms setup seed A k →
  ∀ w < P.nodes.val.length, ∀ r a, (node P w).op = .Drawn r a → D r.val → let n := node P w; let G := region P r.val
    let y (j : ℕ) := drawnOn aes P (k j) rid D (x j)
    let v (ring : Ring) := allPieces aes P.terms setup seed rid G ring n.count.val a.val
    let On (ring : Ring) := Shared P ring n.count.val G.slot.val A P.terms.f.val (fun j => (y j).points w) (v ring)
    On n.ring ∧ (∀ c b, n.ring = .Z c → 1 ≤ b.val → b.val ≤ heldBits P w → On (.Z b)) ∧
      ∀ j ∈ members A, Owns G.family j → (y j).values w = v n.ring

/-! ## A round -/
/-- All preparers x stand before round r with equal digests, prepare as z and send m. They hold no crew, as in a run, or crews of their keys
under one kid. -/
structure AllSend (aes : Cipher) (P : Plan) (k : ℕ → keys.Keys) (r : ℕ) (x z : ℕ → Member) (m : ℕ → Bytes) : Prop where
  plan : FirmOk P
  keys : ∃ setup seed, OneSetup P.terms setup seed (preparers P) k
  crews : (∀ j ∈ members (preparers P), (x j).crew = none) ∨
    ∃ kid, ∀ j ∈ members (preparers P), ∃ c ∈ (x j).crew, IsCrew (k j) kid (preparers P) c
  state : ∀ j ∈ members (preparers P), (x j).plan = P ∧ (x j).done + 1 = r ∧ (x j).now = .Working ∧
    ∀ l ∈ members (preparers P), (x j).g = (x l).g ∧ (x j).views = (x l).views
  sent : ∀ j ∈ members (preparers P), (x j).prepare = .ok (.ok (), z j) ∧ ∃ y, (x j).send aes (k j) = .ok (.ok (m j), y)
/-- The vectors y of the holders in U give zero under their weights at each slot of the vector l. -/
def Vanish (P : Plan) (l : Load) (ring : Ring) (U : ℕ) (y : ℕ → Vec) : Prop := ∀ s, l.slots.1 ≤ s → s < l.slots.1 + l.slots.2 →
  combine ring l.count (members U) (weightsAt P.terms U · s) y = .zero ring l.count

/-- **Pads cancel.** If the parts of a place are values, the padded parts add up to the sum of the parts. -/
def PadsCancel : Prop := ∀ aes P k r x z m, AllSend aes P k r x z m → ∀ p ∈ places P r, let s := step P p
  (∀ j ∈ members s.senders.val, Values s.ring s.count.val ((z j).part p)) → ∀ i,
    (listed s.senders.val).foldl (fun sum j => sum.add ((z j).padded (loads P r) i p)) (.zero s.ring s.count.val) =
      partSum P (z · |>.toParty) p
/-- **Covers vanish** on the slots of their bundle. -/
def CoversVanish : Prop := ∀ P setup seed k kid (c : ℕ → firm.crew.Crew) r g, FirmOk P → OneSetup P.terms setup seed (preparers P) k →
  (∀ j ∈ members (preparers P), IsCrew (k j) kid (preparers P) (c j)) → 1 ≤ r → r ≤ rounds P → ∀ l ∈ loads P r, l.Packed → ∀ a,
    Vanish P l l.ring (preparers P) fun j => coverOf P (c j) setup r g l a j
/-- **The words of a vector cancel** among its senders. -/
def WordsVanish : Prop := ∀ aes P k r x z m, AllSend aes P k r x z m → ∀ l ∈ loads P r, ∀ a ∈ l.word,
  Vanish P l (unitRing (classOf l.ring)) l.senders fun j => ((x j).words aes (k j) r)[a]!

/-- The degree that the senders of a place decode. -/
def decoded (P : Plan) (s : Step) : ℕ := if s.packed.isSome then 2 * P.terms.f.val else (members s.senders.val).card - 1
/-- Place p has the value e among the senders z. At a kept or open place the points of the form less the mask share a value in the slot of
the place, and further parts add the values in their slots. At an input, note or sum place the parts are values, and e is their sum. -/
def Worth (P : Plan) (z : ℕ → Member) (p : ℕ) (e : Vec) : Prop :=
  let s := step P p; let On (slot : ℕ) := Shared P s.ring s.count.val slot s.senders.val (decoded P s)
  if s.kind = .Kept ∨ s.kind = .Open then ∃ (v : Vec) (V : ℕ → Vec),
    On s.slot.val (fun j => masked (z j).mem.points s ((z j).mem.handed p)) v ∧
    (∀ a ∈ s.parts.val, On (node P a.val).slot.val (fun j => (z j).mem.points a.val) (V a.val)) ∧
    e = s.parts.val.foldl (fun u a => u.add (V a.val)) v
  else (∀ j ∈ members s.senders.val, Values s.ring s.count.val ((z j).part p)) ∧ e = partSum P (z · |>.toParty) p
/-- **A round shows values.** Let each place of the round have a value. Then all vectors are well formed, and the coordinator shows this
value at each place, plain, packed or bare. The claim does not speak of the tails of tallies. -/
def RoundShows : Prop := ∀ aes P k r x z m (e : ℕ → Vec), AllSend aes P k r x z m → (∀ p ∈ places P r, Worth P z p (e p)) →
  let M := (listed (preparers P)).map m
  (∀ i < (loads P r).length, ∀ j ∈ Desk.sendersAt P r i, (Desk.partAt P M r i j).isSome) ∧
  ∀ p ∈ places P r, decode (step P p).ring (step P p).count.val (Desk.shownAt P M r p) = some (e p)

end Refine.SeedEngineFirm.Honest
