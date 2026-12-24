import Refine.NunatakCores.Statement.Keygen
import Rust.NunatakCores.Funs.KeygenSealed
/-! # Key generation in the sealed form

Section 9 of specs/nunatak-cores.md. A maker owns its keys, which count its salts, and runs the machine of Statement/Keygen on them. -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.keygen.sealed (Maker)
open seed_engine.program (Plan)

/-- The maker m has the run g in work, which holds x on the plan P and started on the sealed keys of m. -/
structure Works (m : Maker) (g : keygen.Keygen) (P : Plan) (x : Holder) : Prop where
  work : m.work = some g ∧ Stands g P x
  keys : Seal.Sealed m.keys ∧ g.profile.sealed ∧ g.terms = m.keys.terms ∧ g.me = m.keys.me ∧ bytes g.setup.val = Seal.delta m.keys
/-- The share at a pass is that of the plain form, but for k_j, which comes from the keys, and for the digest that it keeps. -/
def Seals (m : Maker) (g : keygen.Keygen) (x : Holder) (a : Common.Bytes × Mem) (sh : key.Share) : Prop :=
  (∃ plain, Gives g x a plain ∧ sh = { plain with own := sh.own, setup := sh.setup }) ∧
    sealedOwn sh m.keys = some (bytes sh.own.val) ∧ FitShare sh ∧ HasAdmitted sh m.keys

/-- **The start.** It ends the run in work. It refuses a plain profile, keys of another dealer or other holders than the caller names and a
profile that is no row for the terms. Else it goes on as the sealed salt answers, on the digest that stands for kid. Plain keys give no salt. -/
def Begins [nunatak_cores.Ext] : Prop := Words64 →
  (∀ k, Maker.new k = .ok ⟨k, none⟩) ∧ (∀ m, Maker.impl.keys m = .ok m.keys) ∧
  ∀ (m : Maker) p o h fresh, Either m.keys ∨ Valid m.keys.terms ∧ m.keys.«seal» = none → FewKeys h → Maker.start m p (o, h) fresh ⦃ r m' =>
    if p.sealed ∧ OnRecord m.keys o h ∧ Row p ∧ Serves m.keys.terms p then
      ∃ kid x, bytes kid.val = standIn p m.keys.terms ∧ seed_engine.name.Salt.sealed m.keys kid kid fresh = .ok (x, m'.keys) ∧ match x with
        | .Ok s => (∃ v, r = .Ok v ∧ v.val = s.bytes.val) ∧ ∃ g P, Works m' g P ⟨some (s, P), none, polys 5 [], polys 6 []⟩ ∧ g.profile = p ∧
            bytes g.fresh.val = List.replicate 32 0
        | .Err e => r = .Err e ∧ m'.work = none
    else r = .Err .Order ∧ m' = { m with work := none } ⦄

/-- **Steps and the pass** read all bytes as the machine does, on the keys of the maker. With no run in work they refuse. The pass ends
the run, and refuses a kid on the caller's list with Used. -/
def Makes : Prop := Words64 → ∀ (X : nunatak_cores.Ext) aes, Aes X.toExt aes → Aligns X.toExt → ∀ (m : Maker) (b : Slice U8),
  (m.work = none → Maker.step m b = .ok (.Err .Order, m) ∧ Maker.waits_for_verdict m = .ok false ∧
    ∀ held, Maker.finish m held b = .ok (.Err .Order, m)) ∧
  ∀ g P x, Works m g P x → Maker.waits_for_verdict m ⦃ r => (r = true ↔ ∃ y ∈ x.run, y.stage = .Verdict) ⦄ ∧
    (∀ e x', step aes m.keys (names g.layout) x (bytes g.setup.val) (bytes b.val) = .ok (e, x') →
      Maker.step m b ⦃ r m' => Matches Same r e ∧ m'.keys = m.keys ∧ ∃ g', Keeps g g' ∧ Works m' g' P x' ⦄) ∧
    ∀ (held : Slice (Array U8 64#usize)) e, finish (names g.layout) x g.me.val (bytes b.val) = .ok e → Maker.finish m held b ⦃ r m' =>
      m' = { m with work := none } ∧ match e with
        | .error why => r = .Err why
        | .ok a => if digest "seed-engine/keyname" a.1 ∈ held.val.map (bytes ·.val) then r = .Err .Used
          else ∃ sh, r = .Ok sh ∧ Seals m g x a sh ⦄

end Refine.NunatakCores.Keygen
