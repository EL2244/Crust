import Refine.OutsideTables.Statement.Hand
import Rust.OutsideTables.Funs.Helper
/-! # A helper

Sections 3 and 4 of specs/outside-tables.md. The calls on a batch are taken as they return, and Statement.Batch states them. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.key (Share)
open outside_tables.order (Order)
open outside_tables.batch (Batch Made)
open outside_tables.helper (Helper)
open seed_engine (Abort)
open seed_engine.name (Request Salt)
open Common (Bytes)

structure FitHelper (H : Helper) : Prop where
  share : FitShare H.share
  keys : Fit H.keys ∧ H.keys.me = H.share.me
  layer : H.layer.val.val.length = parties (pro H.share)
  salt : ∀ s ∈ H.salt, s.kid = H.share.record.kid
def layerKeys (H : Helper) : List Bytes := keyList H.layer.val
/-- The request that a helper admits, with its order and the salt. -/
def joined (H : Helper) (b : Bytes) : Except Abort (Request × Order × Salt) := do
  let s ← orElse .Order (H.salt.filter fun _ => H.work = none)
  let r : Request ← if h : ∃ r, SeedEngine.Formed r ∧ requestBytes r = b then .ok h.choose else .error .Malformed
  need (SeedEngine.Admits r H.keys s) .Order
  let o ← orderOf (pro H.share) (bytes r.body.val)
  need (r.preparers.val = setOf (everyone (pro H.share))) .Order
  pure (r, o, s)

variable [X : Ext]
omit X in
/-- **A new helper** holds nothing. It tests the sizes in the terms of its keys and the digest in its share, and derives its layer keys. Key
generation alone tests hd against these terms. -/
def HelperStarts : Prop := Words64 → ∀ sh k x, FitShare sh → Fit k → FitPairs x → Helper.new sh k x ⦃ r =>
  if Frazil.Serves k.terms (pro sh).inner ∧ MadeOn sh k x then ∃ H, r = .Ok H ∧ FitHelper H ∧ H.share = sh ∧ H.keys = k ∧
    layerKeys H = layerOf x (kidOf sh) ∧ H.salt = none ∧ H.work = none ∧ nats H.used.val = [0, 0] ∧ H.drawn.val = [] else r = .Err .Order ⦄

/-- **Enrolment, salts and requests.** A salt that equals the one before is refused. join returns on all bytes where the batch starts, and counts the batch and its attempts. A refusal
before the start changes nothing. A salt names another set-up if the fresh bytes are all zero. -/
def HelperJoins : Prop := ∀ aes, Standard X aes → ∀ H, FitHelper H →
  Helper.record H = .ok H.share.record ∧ Helper.impl.used H = .ok H.used ∧ Helper.abandon H = .ok { H with salt := none, work := none } ∧
  (∀ S : U64, if Admitted (pro H.share) S.val then ∀ b, enrolment H.share (layerKeys H) S.val = some b →
    Helper.enrol H S ⦃ r => ∃ out, r = .Ok out ∧ bytes out.val = b ⦄ else Helper.enrol H S = .ok (.Err .Order)) ∧
  (∀ fresh, if H.work ≠ none then Helper.impl.salt H fresh = .ok (.Err .Order, H) else Helper.impl.salt H fresh ⦃ r H' =>
    ∃ s, Salt.draw H.keys H.share.record.kid fresh = .ok s ∧ FitHelper H' ∧ (s.setup = H.keys.«name» ↔ bytes fresh.val ≠ List.replicate 64 0) ∧
      if s.bytes.val = H.drawn.val then r = .Err .Used ∧ H' = H
      else ∃ out, r = .Ok out ∧ out.val = s.bytes.val ∧ H' = { H with salt := some s, drawn := out } ⦄) ∧
  ∀ b : Slice U8, match joined H (bytes b.val) with
    | .error e => Helper.join H b = .ok (.Err e, H)
    | .ok (r, o, s) => ∀ y, Batch.start H.share H.keys s (r, o) H.without = .ok y → match y with
      | .Err e => Helper.join H b = .ok (.Err e, { H with salt := none })
      | .Ok (B, out) => (∀ x ∈ H.used.val, x.val < 2 ^ 63) → Helper.join H b ⦃ y H' => y = .Ok out ∧
          H' = { H with salt := none, work := some B, used := H'.used } ∧ nats H'.used.val = List.zipWith (· + ·) (nats H.used.val) [1, count o 0] ⦄

/-- **Rounds and the hand-off,** where the batch returns. A refusal ends the batch, and so does the reply to Verdict. The hand-off follows
a pass alone, and the batch is then gone. No rule follows a helper along its calls, and it keeps no names. -/
def HelperHands : Prop := ∀ aes, Standard X aes → ∀ H (b : Slice U8) (fresh : Array U8 48#usize), FitHelper H →
  (H.work = none → Helper.waits_for_verdict H = .ok false ∧ Helper.step H b = .ok (.Err .Order, H) ∧
    Helper.verdict H fresh b = .ok (.Err .Order, H)) ∧
  ∀ B, H.work = some B → Helper.waits_for_verdict H = Batch.waits_for_verdict B ∧
    (∀ y B', Batch.step B H.share H.keys b = .ok (y, B') →
      Helper.step H b = .ok (y, { H with work := match y with | .Ok _ => some B' | .Err _ => none })) ∧
    ∀ y, Batch.finish B H.share b = .ok y → match y with
      | .Err e => Helper.verdict H fresh b = .ok (.Err e, { H with work := none })
      | .Ok m => FitMade (pro H.share) m → ∀ sent, handOff H.share (layerKeys H) m (bytes fresh.val) = some sent →
          Helper.verdict H fresh b ⦃ r H' => (∃ out, r = .Ok out ∧ bytes out.val = sent) ∧ H' = { H with work := none } ⦄

end Refine.OutsideTables
