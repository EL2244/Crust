import RobustTables.Proof.Chain.Over.Plan
import RobustTables.Proof.Batches.Over.Cover.Pass
import RobustTables.Proof.Batches.Over.Collect.Keeps

/-! # The true reply to round 1, on the streams of the functionality and on the vault -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
namespace Streams
variable {X : Rules F C C'} {ε : ℝ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}
  {s : Home Y} {u : E.Mem × E.Sim} {f : (F.setting C C').Func} {k : Copy Y E} {G : Y.firm.Front} {W : Y.firm.Held} {V : Vault p} {j : p.Party} {a : Name}

/-- The nonce of an attempt that a party holds is that of the streams under its name. -/
theorem nonce_streams (L : Rel X g key c υ ω (s, u, f) (k, G, W, V)) (h : .attempt a ∈ s.has j) : ∃ rid B i, f.records rid = some B ∧
    a = Y.name rid B.req.prog.preparers i ∧ nonceX (f.streams B.req.prog rid) i = (V.nonces a).x := by
  obtain ⟨-, -, -, -, n, hn, -⟩ := L.fronts.has j _ h
  obtain ⟨rid, o, i, B, d, z, rc, rec, fst, at', -⟩ := L.fronts.named _ n hn
  obtain rfl := Cover.at_attempt at'
  obtain ⟨kn, -, t, o', bx, rq, req⟩ := L.sound.request rid B rec
  obtain rfl : o = o' := Cover.recorded_one rc ⟨B, t, rec, bx, rq⟩
  have fs : B.first ≠ none := by rw [fst]; nofun
  obtain ⟨b, hc, -, hb, -⟩ := L.twin.link rid B rec
  have crew : B.req.prog.preparers = o.crew := by rw [req]; rfl
  obtain ⟨k₀, hk⟩ := L.noted.known kn
  have st : f.streams B.req.prog rid = pick (G := F.setting C C') (f.hid rid) (knownAt f B.req.prog rid) := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 kn
    simp only [Func.streams, knownAt, show f.known = _ from hv]; rfl
  have yl := (L.linked.streams rid _ _ b hc).2.2 (hb fs) i
  have back : Frame.withRounds (Frame.withRounds (knownAt f B.req.prog rid) 0) (υ rid B.req.prog.preparers) = knownAt f B.req.prog rid := by rw [hk]; rfl
  rw [back, crew] at yl
  replace yl := st ▸ yl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (L.stocked.recorded rid o rc)
  obtain ⟨-, v₁, -⟩ := (L.stocked.values rid o.crew v hv).2 B.req.prog i
  exact ⟨rid, B, i, rec, by rw [crew], by rw [show V.nonces _ = _ from v₁]; exact yl.1⟩
/-- The true reply, from the nonce, the key and the pieces of the mask. -/
theorem reply_eq (ok : F.Ok) (L : Rel X g key c υ ω (s, u, f) (k, G, W, V)) (h : .attempt a ∈ s.has j) :
    (fun i => (product (V.nonces a).x key.2 i : Short)) - ∑ U, update ((s.fixed.getD 0).1 a) C' (g.hidden a) U = (V.nonces a).reply := by
  obtain ⟨kn, hd, re, -⟩ := Cover.nonce_facts L h
  rw [re, kn, hd, sub_sub, ← Cover.sum_pieces ok fun v => v]
end Streams
open Streams

theorem replies : Replies := by
  rintro p F Y C C' E R _ _ X code N ε T g key c υ ω ⟨s, u, f⟩ ⟨k, G, W, V⟩ j b e L
  constructor
  · rintro ⟨rid, B, i, rec, ha, h, ne⟩
    obtain ⟨rid', B', i', rec', nm, x⟩ := nonce_streams L h
    obtain ⟨rfl, -, rfl⟩ := T.joined.names.names _ _ _ _ _ _ nm
    obtain rfl : B = B' := Option.some.inj (rec.symm.trans rec')
    refine ⟨_, ha, h, fun q => ne (q.trans ?_)⟩
    rw [show nonceX (f.streams B.req.prog rid) i = _ from x]
    exact (reply_eq T.joined.frame L h).symm
  · rintro ⟨a, ha, h, ne⟩
    obtain ⟨rid, B, i, rec, rfl, x⟩ := nonce_streams L h
    refine ⟨rid, B, i, rec, ha, h, fun q => ne (q.trans ?_)⟩
    rw [show nonceX (f.streams B.req.prog rid) i = _ from x]
    exact reply_eq T.joined.frame L h

end RobustTables.Chain.Onto
