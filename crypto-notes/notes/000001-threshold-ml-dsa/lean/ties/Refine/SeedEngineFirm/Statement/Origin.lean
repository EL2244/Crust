import Refine.SeedEngineFirm.Statement.Mirror
/-! # Origins

The paragraph on origins in section 5 of specs/exact-robust.md, with the low bits and rings of section 4 of specs/frazil-robust.md. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The number of a ring with its bits, and the number of a stream. -/
def ringCode : Ring → ℕ × ℕ
  | .Bit => (0, 0) | .Residue => (1, 0) | .K => (2, 0) | .F => (3, 0) | .Z n => (4, n.val) | .L n => (5, n.val)
  | .P => (6, 0) | .Six => (7, 0) | .Short => (8, 0) | .P26 => (9, 0) | .Large => (10, 0) | .Large6 => (11, 0)
def streamCode : Use → ℕ
  | .Source => 0 | .Mask => 1 | .Blind => 2 | .Release => 3 | .RunMask => 4 | .RunBlind => 5
/-- The set that a family names, its kind and its owner. -/
def familyCode : Family → ℕ × ℕ × ℕ
  | .All => (0, 0, 0) | .Known j U => (U.val, 1, j.val) | .One U => (U.val, 2, 0)
/-- Kind, slot, count of lanes and set. -/
def originHead (kind slot count U : ℕ) : Bytes := le 1 kind ++ le 1 slot ++ le 4 count ++ le 4 U
/-- The origin of a drawn wire under this kind. Pieces with a second form have none. -/
def drawnOrigin (P : Plan) (kind w : ℕ) : Bytes := let n := node P w
  match n.op with
  | .Drawn r a => let G := region P r.val; let y := familyCode G.family
    if w < P.nodes.val.length ∧ r.val < P.regions.val.length ∧ G.unit ≠ .Up ∧ G.unit ≠ .Down ∧ G.unit ≠ .Small then
      originHead kind G.slot.val n.count.val y.1 ++ le 1 y.2.1 ++ le 1 y.2.2 ++ le 1 (streamCode G.stream) ++
        le 1 (ringCode n.ring).1 ++ le 1 (ringCode n.ring).2 ++ le 8 G.start.val ++ le 8 a.val
    else []
  | _ => []
/-- The origin of a drawn wire, of its low bit or of a value of a set. Other wires have none. -/
def origin (P : Plan) (w : ℕ) : Bytes := let n := node P w
  if w < P.nodes.val.length then match n.op with
    | .OfSet U => originHead 2 n.slot.val n.count.val U.val
    | .Low a => drawnOrigin P 1 a.val
    | _ => drawnOrigin P 0 w
  else []

/-- Wire w of P and wire v of Q are drawn at one place of one stream, from one family and in one slot, ring and count. The name of the
stream, which is 0 in a batch, is free. -/
def OnePlace (P Q : Plan) (w v : ℕ) : Prop := ∃ r s a, (node P w).op = .Drawn r a ∧ (node Q v).op = .Drawn s a ∧
  let G := region P r.val; let H := region Q s.val
  G.stream = H.stream ∧ G.family = H.family ∧ G.unit = H.unit ∧ G.slot = H.slot ∧ G.start = H.start ∧
    (node P w).ring = (node Q v).ring ∧ (node P w).count = (node Q v).count
/-- They are such wires, their low bits, or values of one set in one slot and count. -/
def OneOrigin (P Q : Plan) (w v : ℕ) : Prop := OnePlace P Q w v ∨
  (∃ a b, (node P w).op = .Low a ∧ (node Q v).op = .Low b ∧ OnePlace P Q a.val b.val) ∨
  ∃ U, (node P w).op = .OfSet U ∧ (node Q v).op = .OfSet U ∧ (node P w).slot = (node Q v).slot ∧ (node P w).count = (node Q v).count

/-- **origin returns on all plans and wires,** and the plan of a mirror has the origins of the plan of its run. -/
def Origins : Prop := ∀ (P : Plan) (w : Wire),
  firm.lanes.Plan.origin P w ⦃ r => bytes r.val = origin P w.val ⦄ ∧ ∀ shadow, origin (bent P shadow) w.val = origin P w.val

/-- **An origin names a wire, whatever its number.** In a firm plan each wire that is drawn, the low bit of a drawn wire or a value of a set
has an origin. If bytes start with the origins of two wires, of one firm plan or of two, these wires come from one place. In batches under one
name on equal terms and preparers, wires drawn at one place have equal points and values at each holder. Which value of a set is meant, the caller says. -/
def OriginsName : Prop := ∀ P Q w v, FirmOk P → FirmOk Q →
  (w < P.nodes.val.length → IsDrawn P (lowOf P w) ∨ (∃ U, (node P w).op = .OfSet U) → origin P w ≠ []) ∧
  (∀ x y, origin P w ≠ [] → origin Q v ≠ [] → origin P w ++ x = origin Q v ++ y → x = y ∧ OneOrigin P Q w v) ∧
  (w < P.nodes.val.length → v < Q.nodes.val.length → OnePlace P Q w v → P.run = false → Q.run = false → P.terms = Q.terms →
    preparers P = preparers Q → ∀ aes k names, let a := allDrawn aes P k names; let b := allDrawn aes Q k names
      a.points w = b.points v ∧ a.values w = b.values v)

end Refine.SeedEngineFirm
