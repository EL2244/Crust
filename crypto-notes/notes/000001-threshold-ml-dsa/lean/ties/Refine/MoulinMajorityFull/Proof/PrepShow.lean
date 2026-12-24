import Refine.MoulinMajorityFull.Proof.LocalCode
import Refine.MoulinMajorityFull.Proof.PrepAppend
import Refine.MoulinMajorityFull.Proof.PrepBase
import Refine.MoulinMajorityFull.Proof.Program
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
open Common Rust moulin_majority_full.prep
open moulin_majority_full.prep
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

theorem show_beside_ok (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown)
    {x : Self} {s : S} (hx : Rel x s) {c : program.Program} {m : Prog} (hc : Prog.Is c m) (hready : ∃ e, Shown c s e)
    (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8))
    (hfs : fs.val.length < Usize.max) (hdt : dt.val.length < Usize.max)
    {b : Message G} {echo : Finset (Party G)} {lists spread : Bool} {step : Step}
    (hF : ∀ e fs' dt', Shown c s (bytes e.val) → BesideFields m.waiting fs fs' → dt'.val = e :: dt.val →
      Flight fs' dt' s b echo lists spread step)
    (hv : ∀ fs' ld x' s' y, BesideFields m.waiting fs fs' → Rel x' s' → Out fs' ld s' y → SumsAt ld m.waiting y.r) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (reveal_beside I x c fs dt)
      ((p.head b echo lists spread step).run s) (line x)
      fun t z v => Rel z.1 v.2 ∧ ∃ fs' ld y, BesideFields m.waiting fs fs' ∧ t = .Ok ld ∧ v.1 = .done y ∧
        Out fs' ld v.2 y ∧ Prog.Is z.2 (m.land (landedSums m.waiting y.r)) ∧ Ext c z.2 := by
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (Prog.waiting_spec hc hc.shown)
  obtain ⟨f, ef, -⟩ := spec_imp_exists (field_shown_spec i)
  obtain ⟨af, eaf, haf⟩ := spec_imp_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.new wire.Field) f (by simp; scalar_tac))
  obtain ⟨af1, eaf1, haf1⟩ := spec_imp_exists (Prog.Vec.extend_spec wire.Field.Insts.CoreCloneClone prep_field_clone af
    (alloc.vec.Vec.deref fs) (by simp [haf, alloc.vec.Vec.deref]; omega))
  obtain ⟨e, ee, he⟩ := hI.shown x s c m hx hc hready
  obtain ⟨ad, ead, had⟩ := spec_imp_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.new (alloc.vec.Vec U8)) e (by simp; scalar_tac))
  obtain ⟨ad1, ead1, had1⟩ := spec_imp_exists (append_spec ad dt (by simp [had]; omega))
  have hbf : BesideFields m.waiting fs af1 := ⟨i, hi, f, ef, by simp [haf1, haf, alloc.vec.Vec.deref]⟩
  have hcar := hI.carry x s af1 ad1 b echo lists spread step hx
    (hF e af1 ad1 he hbf (by simp [had1, had, alloc.vec.Vec.deref]))
  unfold reveal_beside
  simp only [ei, ef, eaf, eaf1, ee, ead, ead1, bind_tc_ok]
  refine meets_post hcar ?_ ?_
  · rintro t x' ⟨v, s'⟩ ⟨hR, ld, y, rfl, hy, hout⟩
    obtain ⟨v1, ev1, hv1, hv1'⟩ := spec_imp_exists (hv af1 ld x' s' y hbf hR hout)
    have hd : (alloc.vec.Vec.deref v1).val = v1.val := by simp only [alloc.vec.Vec.deref, Slice.from_val]
    have hlen : v1.val.length = m.waiting := by simpa [landedSums] using congrArg List.length hv1'
    have hpre : m.PreLand ((alloc.vec.Vec.deref v1).val.map fpOf) := by
      have := hc.shown
      simp only [Prog.PreLand, hd, List.length_map, hlen, Prog.waiting]
      omega
    obtain ⟨c', ec', hc', hx'⟩ := spec_imp_exists (Prog.land_spec hc (alloc.vec.Vec.deref v1)
      (by rw [hd]; exact hv1) hpre)
    refine ⟨.Ok ld, (x', c'), by simp [prep_branch_ok, ev1, ec'], rfl, hR, af1, ld, y, hbf, rfl, hy, hout, ?_, hx'⟩
    rwa [hd, hv1'] at hc'
  · intro t x' h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    exact ⟨.Err e, (x', c), by simp [prep_branch_err, prep_residual_err], rfl, hk⟩

theorem show_ok (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown)
    {x : Self} {s : S} (hx : Rel x s) {c : program.Program} {m : Prog} (hc : Prog.Is c m) (hready : ∃ e, Shown c s e)
    {b : Message G} {echo : Finset (Party G)} {lists spread : Bool} {step : Step}
    (hF : ∀ e fs' dt', Shown c s (bytes e.val) → BesideFields m.waiting (alloc.vec.Vec.new wire.Field) fs' →
      dt'.val = [e] → Flight fs' dt' s b echo lists spread step)
    (hv : ∀ fs' ld x' s' y, BesideFields m.waiting (alloc.vec.Vec.new wire.Field) fs' → Rel x' s' → Out fs' ld s' y →
      SumsAt ld m.waiting y.r) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (prep.reveal I x c)
      ((p.head b echo lists spread step).run s) (line x)
      fun t z v => Rel z.1 v.2 ∧ ∃ fs' ld y, BesideFields m.waiting (alloc.vec.Vec.new wire.Field) fs' ∧ t = .Ok () ∧
        v.1 = .done y ∧ Out fs' ld v.2 y ∧ Prog.Is z.2 (m.land (landedSums m.waiting y.r)) ∧ Ext c z.2 := by
  have h := show_beside_ok hI hx hc hready (alloc.vec.Vec.new wire.Field) (alloc.vec.Vec.new (alloc.vec.Vec U8))
    (by simp; scalar_tac) (by simp; scalar_tac) (fun e fs' dt' he hb hd => hF e fs' dt' he hb (by simpa using hd)) hv
  unfold prep.reveal
  refine meets_post h ?_ ?_
  · rintro t ⟨x', c'⟩ a ⟨hR, fs', ld, y, hbf, rfl, hy, hout, hc', hx'⟩
    exact ⟨.Ok (), (x', c'), by simp [Aeneas.Std.uncurry_apply_pair, prep_branch_ok], rfl, hR, fs', ld, y, hbf, rfl, hy, hout,
      hc', hx'⟩
  · rintro t ⟨x', c'⟩ h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    refine ⟨.Err e, (x', c'), by simp [Aeneas.Std.uncurry_apply_pair, prep_branch_err, prep_residual_err], rfl, ?_⟩
    cases e with
    | Failed x => cases x <;> exact hk
    | _ => exact hk

end Refine.MoulinMajorityFull
