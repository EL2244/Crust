import Refine.OutsideTables.Statement.Keys
import Refine.Frazil.Statement.Batch
import Rust.OutsideTables.Funs.Batch
/-! # A helper in a batch

Section 4 of specs/outside-tables.md. The program and the work between its rounds are those of Frazil, on the sources of that file. The
calls start, take, send and finish of the engine are taken as they return. Laid, Took and Passed name what the claims ask of their
results. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.key (Share)
open outside_tables.batch (Batch Made)
open frazil.batch (Layout)
open seed_engine.run (Run)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Source Seeded Serves Sized deg ringBits places planes)
open Refine.Frazil.Script (vec)
open Refine.Frazil.Batch (gifts give formed Refuses Shaped Laid Took Passed tries kitsIn packedBits plusScaled)
open _root_.MoulinTables.Two (near)

/-- The share and the sources as the program of Frazil reads them: the ring forms of the key, r and the scaled masks. -/
def asBase (sh : Share) : frazil.key.Share := ⟨sh.record.group, sh.me, sh.own, vec [sh.s1], sh.ring, sh.gamma, sh.bound⟩
def asDrawn (d : draw.Drawn) : frazil.draw.Drawn := ⟨vec [], d.r, vec [], d.scaled, vec [], vec []⟩
/-- The batch after its work on the run r with the sources d. -/
def worked (sh : Share) (B : Batch) (d : draw.Drawn) (r : Run) : Batch :=
  let p := sh.record.profile.inner; let o := inner B.order
  { B with drawn := d, x := ⟨vec (B.x.val.val ++ formed p o B.layout r)⟩, run := (gifts p o (asBase sh) B.layout (asDrawn d) r).foldl give r }
/-- The drawn values are the points of some source with the degree of the base, and the vectors for all nonces of the layout have their lengths. -/
def Drawn (p : Profile) (B : Batch) : Prop := ∃ σ : Source, σ.deg = deg p.inner ∧ Drew σ p B.order B.drawn
def Nonces (p : Profile) (B : Batch) : Prop := B.x.val.val.length = B.layout.nonces.val.length ∧
  ∀ x ∈ B.x.val.val.zipIdx, ∀ a < 2, (x.1.val[a]!).val.length = deg p.inner * (places a * tries p.inner (inner B.order) x.2)

/-! ## What a batch has made -/
/-- The lengths and ranges of what a batch has made. -/
structure FitMade (p : Profile) (m : Made) : Prop where
  order : Fits p m.order
  counts : m.x.val.length = count m.order 0 ∧ m.u.val.length = count m.order 0 ∧ m.wires.val.length = count m.order 1 ∧
    m.bits.val.length = count m.order 1
  x : ∀ x ∈ m.x.val, ∀ a < 2, Sized (deg p.inner * places a) (2 ^ ringBits p.inner a) (x.val[a]!).val
  u : ∀ u ∈ m.u.val, Sized 256 P u.val
  wires : ∀ w ∈ m.wires.val, Has (wireLens p) w (vals w)
  bits : ∀ b ∈ m.bits.val, Sized 128 (2 ^ deg p.inner) b.val
/-- Item y is number y / κ of slot y mod κ. The replies are scaled to P and added to û and to r̂₀. -/
structure IsMade (p : Profile) (B : Batch) (r : Run) (g : Digest) (m : Made) : Prop where
  names : m.order = B.order ∧ m.rid = r.rid ∧ m.digest = g
  x : ∀ y, ∀ x ∈ m.x.val[y]?, ∀ a < 2, ∀ v ∈ B.x.val.val[y % slots p]?, nats (x.val[a]!).val = planes (places a) fun i =>
    laneG (deg p.inner) (ringBits p.inner a) (places a * tries p.inner (inner B.order) (y % slots p)) (v.val[a]!).val (places a * (y / slots p) + i)
  u : ∀ y, ∀ u ∈ m.u.val[y]?, ∀ d ∈ B.drawn.u.val[y]?, ∀ l ∈ B.layout.nonces.val[y % slots p]?, nats u.val =
    plusScaled P (2 ^ ringBits p.inner 0) 256 d.val ((Frazil.Batch.numbers r.store.publics l.shown).drop (256 * (y / slots p)))
  kits : ∀ y, ∀ w ∈ m.wires.val[y]?, ∀ d ∈ B.drawn.wires.val[y]?, ∀ b ∈ m.bits.val[y]?, ∀ l ∈ B.layout.kits.val[y % slots p]?,
    let e : ℕ := near P ((nats (Frazil.Batch.numbers r.store.publics l.shown))[y / slots p]! : ZMod (2 ^ 22))
    Has (wireLens p) w (vals d + (Pi.single 0 (e : Fp), 0)) ∧
    List.Forall₂ (fun b w => IsE (deg p.inner) b (lane (deg p.inner) ((kitsIn p.inner (inner B.order) (y % slots p) + 63) / 64)
      (packedBits r.store.points w) (y / slots p))) b.val l.verdicts.val

/-! ## Claims -/
variable [X : Ext]
/-- **Start** lays out the batch and joins the run, with nothing held. -/
def Starts : Prop := ∀ (sh : Share) k salt (q : seed_engine.name.Request) o without,
  Batch.start sh k salt (q, o) without = Layout.new sh.record.profile.inner k.terms (inner o) 0#u64 >>= fun
    | .Err e => .ok (.Err e)
    | .Ok (L, G) => Run.start k salt q (Frazil.Script.vec []).deref G >>= fun
      | .Err e => .ok (.Err e)
      | .Ok (r, out) => .ok (.Ok (⟨r, L, o, ⟨vec [], vec [], vec [], vec []⟩, ⟨vec []⟩, without⟩, out))

/-- **A step,** where the run returns. A refusal of the run is handed on. Else, if the run is not firm and has the stated shapes, the helper
draws its sources after Join, and refuses on an odd square, or does its work and sends the next message. The caller drops a batch that has refused. -/
def Steps : Prop := ∀ aes, Standard X aes → ∀ sh k (B : Batch) (reply : Slice U8) a r, let p := sh.record.profile; let o := inner B.order
  FitShare sh → Seeded k → Serves k.terms p.inner → Fits p B.order → Run.take B.run k reply = .ok (a, r) →
  match a with
  | .Err e => Batch.step B sh k reply = .ok (.Err e, { B with run := r })
  | .Ok _ => Laid p.inner o B.layout r.plan → Took p.inner o B.layout r → (r.done.val ≠ 0 → Drawn p B) → B.x.val.val.length < 2 ^ 30 →
      if Refuses B.layout r then Batch.step B sh k reply ⦃ y _ => y = .Err .Test ⦄ else
      ∃ d, (if r.done.val = 0 then Drew (ofBatch aes k (bytes r.rid.val)) p B.order d else d = B.drawn) ∧
        let W := worked sh B d r
        Drawn p W ∧ Batch.step B sh k reply = (fun x => (x.1, { W with run := x.2 })) <$> Run.send W.run k ∧
        if Frazil.Batch.dueNonces B.layout r = [] then W.x = B.x else B.x.val.val = [] → Nonces p W

/-- **Finish,** where the run returns, hands on a refusal of the run, or gives what the batch has made. -/
def Finishes : Prop := Words64 → ∀ sh (B : Batch) (reply : Slice U8) a r, let p := sh.record.profile; let o := inner B.order
  Batch.waits_for_verdict B = .ok (decide (B.run.stage = .Verdict)) ∧
  (Row p → Fits p B.order → Run.finish B.run reply = .ok (a, r) → match a with
  | .Err e => Batch.finish B sh reply = .ok (.Err e)
  | .Ok g => Shaped p.inner o B.layout → Passed p.inner o B.layout r → Drawn p B → Nonces p B →
      Batch.finish B sh reply ⦃ x => ∃ m, x = .Ok m ∧ IsMade p B r g m ∧ FitMade p m ⦄)

end Refine.OutsideTables
