import Refine.MoulinMajorityFull.Proof.LocalCode
import Refine.MoulinMajorityFull.Proof.PrepAppend
import Refine.MoulinMajorityFull.Proof.PrepSizes
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {I : prep.Running Self} {line : Self → Line} {p : Role G S}
  {Rel : Self → S → Prop} {ridOf : S → Bytes} {taskOf : S → MoulinMajority.Task G} {member : Bool}
  {Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
    Step → Prop}
  {Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop}
  {Shown : program.Program → S → Bytes → Prop}

theorem deal_ok (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown)
    (hw : System.Platform.numBits = 64) {x : Self} {s : S} (hx : Rel x s) (sz : dealt.Sizes)
    (pre : Prog.PreStart sz.signs.val (sizesDealt sz)) (more : alloc.vec.Vec wire.Field)
    (data : alloc.vec.Vec (alloc.vec.Vec U8)) {b : Message G} {echo : Finset (Party G)} {lists spread : Bool} {step : Step}
    {deals : dealt.Deals} {own : Option DealOwn} {dl : alloc.vec.Vec (alloc.vec.Vec U8)} {f : alloc.vec.Vec wire.Field}
    {n : Usize} (hd : DealOk I x s sz more data Flight Rel Out b echo lists spread step deals own dl f n) :
    Meets X.toTables line endKind (prep.deal I x sz more data) ((p.head b echo lists spread step).run s) (line x)
      fun t x' v => Rel x' v.2 ∧ ∃ fs' pts0 pts c ld y, fs'.val = f.val ++ more.val ∧ t = .Ok (pts, c, ld) ∧
        v.1 = .done y ∧ Out fs' ld v.2 y ∧
        prep.taking I x' deals own ld n = ok pts0 ∧ SizesMade sz pts0 c pts := by
  obtain ⟨a, ea, efa⟩ := hd.fields
  obtain ⟨f1, ef1, hf1⟩ := spec_imp_exists (Prog.Vec.extend_spec wire.Field.Insts.CoreCloneClone prep_field_clone f
    (alloc.vec.Vec.deref more) (by simpa [alloc.vec.Vec.deref] using hd.fits.1))
  obtain ⟨d1, ed1, hd1⟩ := spec_imp_exists (append_spec dl data (by have := hd.fits.2; omega))
  have hf1' : f1.val = f.val ++ more.val := by simpa [alloc.vec.Vec.deref] using hf1
  have hcar := hI.carry x s f1 d1 b echo lists spread step hx
    (hd.round f1 d1 hf1' (by simpa [alloc.vec.Vec.deref] using hd1))
  unfold prep.deal
  simp only [hd.sizes, ea, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, efa, ef1, hd.dealing, bind_tc_ok]
  simp only [Aeneas.Std.uncurry_apply_pair, ed1, bind_tc_ok]
  refine meets_post hcar ?_ ?_
  · rintro t x' ⟨v, s'⟩ ⟨hR, ld, y, rfl, hy, hout⟩
    obtain ⟨p0, ep0, hp0⟩ := spec_imp_exists (hd.taking f1 x' s' ld y hf1' hR hout)
    obtain ⟨⟨c', p2⟩, ec', hc'⟩ := spec_imp_exists (sizes_program_ok hw sz p0 pre hp0)
    exact ⟨.Ok (p2, c', ld), x', by simp [Aeneas.Std.uncurry_apply_pair, prep_branch_ok, hd.room, ep0, ec'], rfl, hR, f1, p0, p2, c', ld, y, hf1', rfl, hy,
      hout, ep0, hc'⟩
  · intro t x' h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    refine ⟨.Err e, x', by simp [Aeneas.Std.uncurry_apply_pair, prep_branch_err, prep_residual_err], rfl, ?_⟩
    cases e with
    | Failed z => cases z <;> exact hk
    | _ => exact hk
end Refine.MoulinMajorityFull
