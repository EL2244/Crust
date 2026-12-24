import Rust.GlazeSamplesSetup.Funs
import Refine.GlazeLasting.Statement.SetupProgram
import Refine.GlazeLasting.Statement.SetupSteps
/-! # Layout, roles, lengths and fields of a set-up (section 5 of specs/glaze-lasting-samples.md, over section 5 of specs/glaze-lasting.md)

Roles, hand over, deal, layout and the bound b_W are those of the lasting key. With 220 transfers for trees the corrections of the two runs take 26 · 75 and
26 · 48 bytes. Step 6 has 10,240 and 8,960 bytes of trees, and 40 lists of differences of 17,472 and 88 bytes. 8,207 samples take 151,830 bytes. -/
noncomputable section
namespace Refine.GlazeSamples
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical
open Common (Bytes)
open GlazeLasting.Setup (Ask Grows handedFor proves source)
open MoulinUnaided.Wire (Box Engine Field FieldsAre Form Wide echo plain)

/-- The form on samples, with T and N in their ranges. -/
def ShapeIs (s : setup.shape.Shape) (a : Ask) : Prop := s.form = params.Form.SAMPLES ∧ s.threshold.val = a.T ∧ s.parties.val = a.N ∧ a.Fits
namespace Shape
/-- The bytes of the turn of transfers in a round, from the grower or from the holder. -/
def turn (round : ℕ) (grower : Prop) : ℕ :=
  if 11 ≤ round ∧ round < 18 ∧ (grower ↔ (round - 11) % 2 = 1) then [1188, 17280 + 1950, 32, 560, 17280 + 1248, 32, 560].getD (round - 11) 0 else 0
def keys : ℕ := 10240 + 8960 + 40 * (17472 + 88)
/-- The bytes on the link from a to b in a round, with the tag and without counters. -/
def linked (round a b : ℕ) : ℕ := let inner := turn round (Grows a b) + if round = proves (Grows a b) then keys else 0
  if 0 < inner then inner + 32 else 0
/-- Where the message that begins at byte i of y has its sealed part. With step 6 it follows the length of its counters in two bytes. -/
def span (round a b : ℕ) (y : Bytes) (i : ℕ) : Option (ℕ × ℕ) :=
  let x := if round = proves (Grows a b) then (i + 2, i + 2 + linked round a b + number ((y.drop i).take 2)) else (i, i + linked round a b)
  if x.2 ≤ y.length then some x else none
/-- The fields of a round on the channel: those of the lasting key, but for rounds 12, 20 and 22. -/
def fields {ε ω : Type} (a : Ask) (E : Engine ε ω) (round : ℕ) : List Field := let on r (f : Form) := plain r [f] .signers .signers
  if round = 12 then [on .listed (.bytes 151830)] else if round = 20 then [on .listed (.bytes 121), on .summed ⟨36, 44, 0⟩, on .handed (.bytes 96)]
  else if round = 22 then [echo "key-commit" [.bytes 81] .signers .signers, on .listed (.bytes 17), on .handed (.bytes 96)] else a.fields E round

/-- **The calls of setup/shape.rs give the numbers of the text.** -/
class Laws : Prop where
  counts : ∀ {s a}, ShapeIs s a → s.triangle ⦃ r => r.val = 135168 ⦄ ∧ s.masks ⦃ r => r.val = 8204 ⦄ ∧ s.transfers ⦃ r => r.val = 220 ⦄ ∧
    s.places ⦃ r => r.val = 8207 ⦄ ∧ s.trees ⦃ r => nats r.val = [10240, 8960] ⦄ ∧ s.differences ⦃ r => r.val = 17472 ⦄ ∧ s.keys ⦃ r => r.val = keys ⦄ ∧
    s.sums ⦃ r => r.val = a.sums ⦄ ∧ s.bound ⦃ r => r.val = a.bound ⦄
  source : ∀ (s : setup.shape.Shape) (i : Usize), i.val < 2 ^ 20 → s.source i ⦃ r => r.val = source i.val ⦄
  grouped : ∀ {s a} (j h t c : Usize), ShapeIs s a → j.val < a.N → h.val < a.N → j ≠ h → t.val < 54 → c.val < 9 →
    s.grouped j h t c ⦃ r => r.val = a.grouped j.val h.val t.val c.val ⦄
  grows : ∀ (s : setup.shape.Shape) x y, s.grows x y ⦃ b => b = true ↔ Grows x.val y.val ⦄
  handed_for : ∀ (s : setup.shape.Shape) h j, s.handed_for h j ⦃ r => r.val = handedFor h.val j.val ⦄
  handed : ∀ {s a} h, ShapeIs s a → s.handed h ⦃ r => r.val = a.handed h.val ⦄
  near : ∀ {s a} d (j : Usize), ShapeIs s a → j.val < 2 ^ 16 → s.near d j ⦃ b => b = true ↔ a.Near d.val j.val ⦄
  dealt_by : ∀ {s a} (d : Usize), ShapeIs s a → d.val < 2 ^ 16 → s.dealt_by d ⦃ r => nats r.val = a.dealtBy d.val ⦄
  proves : ∀ (s : setup.shape.Shape) r x y, s.proves r x y ⦃ b => b = true ↔ r.val = proves (Grows x.val y.val) ⦄
  turn : ∀ {s a} r (g : Bool), ShapeIs s a → s.turn r g ⦃ n => n.val = turn r.val g ⦄
  linked : ∀ {s a} r x y, ShapeIs s a → s.linked r x y ⦃ n => n.val = linked r.val x.val y.val ⦄
  span : ∀ {s a} r x y (b : Slice U8) (i : Usize), ShapeIs s a → i.val < 2 ^ 31 →
    s.span r x y b i ⦃ o => o.map (fun p => (p.1.val, p.2.val)) = span r.val x.val y.val (bytes b.val) i.val ⦄
  common : ∀ (s : setup.shape.Shape) r, s.common r ⦃ b => b = true ↔ r.val < 11 ∨ r.val = 12 ∨ 19 ≤ r.val ⦄
/-- **Layout and fields** are those of the text, the fields for an engine that meets Box. -/
def Laid : Prop := ∀ [Ext] s a, ShapeIs s a →
  s.layout ⦃ L => L.ciphertexts.val = a.ciphertexts ∧ L.pairs.val.map (fun x => (x.val[0]!.val, x.val[1]!.val)) = a.pairs ∧
    L.shown.val.flatMap (fun r => List.range' r.start.val (r.end.val - r.start.val)) = a.shown ∧ L.tosses.val = 3 ∧ L.attempts.val = 8 ⦄ ∧
  (Wide → ∀ (E ε ω : Type) (I : moulin_mpc.engine.Engine E) (En : Engine ε ω) σ L (_ : Box I L En σ), σ.signers = a.indices → ∀ r,
    s.fields I r L ⦃ v => FieldsAre v.val ⟨false, a.indices, 0⟩ (fields a En r.val) ⦄)
def Claim : Prop := Laws ∧ Laid
end Shape

end Refine.GlazeSamples
