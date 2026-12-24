import Refine.OutsideTables.Statement.Joined
import Refine.OutsideTables.Statement.Rules
/-! # The premises can be met -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open Common (Bytes)
open Refine.Frazil (Serves Rich)

/-- **Outside calls, rows and keys.** Some outside calls behave. Each line of the table has a row for each T of N. Under each row a run for
pair keys has sound keys, each helper has a share on keys that serve the row, and each holder admits some message. -/
def KeysMet : Prop := Words64 → (∃ (X : Ext) (aes : Cipher) (κ : Kem), Joined.Outside aes ∧ Encapsulates κ ∧ ∀ p, Row p → ∃ setup d,
    (∀ j, (d j).length = 64) ∧ ∀ s, ∃ x, honestPairs κ p setup d s = .ok x) ∧
  (∀ m h, table m h ≠ none → ∀ n t, 2 ≤ t → t ≤ n → n ≤ 64 → ∃ p, Row p ∧ nats [p.m, p.h, p.n, p.t] = [m, h, n, t]) ∧
  ∀ p, Row p → (∀ a < p.m.val, ∃ sh k x, FitShare sh ∧ Fit k ∧ FitPairs x ∧ MadeOn sh k x ∧ Serves k.terms p.inner ∧ pro sh = p ∧ sh.me.val = a) ∧
    (∀ j, p.m.val ≤ j → j < parties p → ∃ x b r, FitPairs x ∧ x.profile = p ∧ x.me.val = j ∧ admitted x b = .ok r) ∧
    (∃ o, Fits p o ∧ 0 < count o 0 ∧ 0 < count o 1 ∧ 0 < count o 2) ∧
    ∀ o, Fits p o → (∃ m, FitMade p m ∧ m.order = o) ∧ (∃ l y, handSums p o l = .ok y) ∧ ∃ l y, enrolSums p o.signers.val l = .ok y

variable [X : Ext]
/-- **A batch is entered.** Under each row each admitted order starts a batch at a helper through join, which takes a reply to Join with no
odd square, and a coordinator relays on the name and the plan of this run. A helper of key generation joins its run. -/
def BatchMet : Prop := ∀ aes, Joined.Outside aes → ∀ p, Row p →
  (∀ o, Fits p o → ∃ H b out H' B, Joined.Running aes H ∧ pro H.share = p ∧ helper.Helper.join H b = .ok (.Ok out, H') ∧ H'.work = some B ∧
    B.order = o ∧ (∃ (y : Slice U8) (r : seed_engine.run.Run), Joined.WetReply aes H.keys B y ∧ seed_engine.run.Run.take B.run H.keys y = .ok (.Ok (), r) ∧
      r.done.val = 0 ∧ ¬ Frazil.Batch.Refuses B.layout r) ∧
    ∃ c d R, Joined.Leading c d ∧ Desk.Small d ∧ c.record = H.share.record ∧ d.work = some (o, bytes B.run.rid.val, R) ∧ R.plan = B.run.plan) ∧
  (∃ k x K, Fit k ∧ FitPairs x ∧ x.profile = p ∧ Joined.Makes aes k x K ∧ K.inner.run.isSome) ∧ ∃ H, Joined.Hosted H ∧ H.profile = p

/-- **A signer takes, lists and passes each kind of entry.** On rich streams and under each row a signer lives through a request, Take and a
List. For each other kind but Mask some signer in shape passes an entry of this kind that names an open list, and one passes a Show of 1
that frees an attempt. Some signer with one open list of one position waits for Mask, and each such signer passes it if Pick does. The states past List are in shape and
are not shown reached. -/
def SignerMet : Prop := ∀ aes, Standard X aes → Rich → ∀ p, Row p →
  (∃ G m seen n S μ l, Is G m ∧ G.s.record.profile = p ∧ Lived G.s m seen [.listed n S μ l]) ∧
  (∀ kind ∈ [1, 3, 4, 5, 6, 7, 8], ∃ G m b out m', Is G m ∧ G.s.record.profile = p ∧ (b.getD 0 0).val = kind ∧
    (∃ o ∈ m.lists, o.coin.short = piece b 1 10) ∧ m.sign G.s none b = some (.ok out, m')) ∧
  (∃ G m b out m', Is G m ∧ G.s.record.profile = p ∧ b.getD 0 0 = 6 ∧ b.getD 12 0 = 1 ∧ m.sign G.s none b = some (.ok out, m') ∧
    (∀ h ∈ m.stock, ¬ Free h 0 1) ∧ ∃ h ∈ m'.stock, Free h 0 1) ∧
  let Waits (G : signer.Signer) (m : Memory) (o : Opened) (x : Place) (seeds : Bytes) :=
    Is G m ∧ G.s.record.profile = p ∧ m.lists = [o] ∧ o.places = [x] ∧ o.seeds = some seeds ∧ x.step = .Listed
  (∃ G m o x seeds, Waits G m o x seeds) ∧ ∀ G m o x seeds c, Waits G m o x seeds →
    pickAt G.s.record.group o.mu seeds o.first 0 (fun k => (nats x.took.w.val)[k.val]!) = some (some c) →
    ∃ out m', m.sign G.s none (2 :: o.coin.short ++ [0]) = some (.ok out, m')

/-- **A coordinator lists, asks and reads.** On rich streams and under each row some coordinator sends a List. For each kind of entry that has
an answer some coordinator waits for it, refuses the empty list of answers and takes some answers. After Mask, Open and Answer it sends
a next step, and after this Answer it holds a pass. These states are in shape and are not shown reached. No witness gives a signature. -/
def DeskMet : Prop := ∀ aes, Standard X aes → Rich → ∀ p, Row p →
  (∃ c b S out b', Desk.At c b ∧ Desk.Small b ∧ c.record.profile = p ∧ b.begin c.record S [] [] = (.ok (.list out), b')) ∧
  ∀ kind ∈ [0, 2, 3, 4, 5], ∃ c b f i, Desk.At c b ∧ Desk.Small b ∧ c.record.profile = p ∧ b.run = some f ∧ f.last = [(kind, i)] ∧
    (∃ b', b.round c.record [] = some (.error .Order, b')) ∧ ∃ answers y b', b.round c.record answers = some (.ok y, b') ∧
      (kind ∈ [2, 3, 4] → ∃ out, y = .step out) ∧ (kind = 4 → ∃ f' ∈ b'.run, f'.pass ≠ none)

end Refine.OutsideTables
