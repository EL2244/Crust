import Refine.MoulinMajorityFull.Proof.PrepDeal
import Refine.MoulinMajorityFull.Proof.PrepShow
open Common Rust
open moulin_majority_full.prep
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {I : prep.Running Self} {line : Self → Line} {p : Role G S}
  {Rel : Self → S → Prop} {ridOf : S → Bytes} {taskOf : S → MoulinMajority.Task G} {member : Bool}
  {Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
    Step → Prop}
  {Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop}
  {Shown : program.Program → S → Bytes → Prop}

theorem show_beside_meets (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown)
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
  exact show_beside_ok hI hx hc hready fs dt hfs hdt hF hv

theorem show_meets (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown)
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
  exact show_ok hI hx hc hready hF hv

theorem deal_meets (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown)
    (hw : System.Platform.numBits = 64) {x : Self} {s : S} (hx : Rel x s) (sz : dealt.Sizes)
    (pre : Prog.PreStart sz.signs.val (sizesDealt sz)) (more : alloc.vec.Vec wire.Field)
    (data : alloc.vec.Vec (alloc.vec.Vec U8)) {b : Message G} {echo : Finset (Party G)} {lists spread : Bool} {step : Step}
    {deals : dealt.Deals} {own : Option DealOwn} {dl : alloc.vec.Vec (alloc.vec.Vec U8)} {f : alloc.vec.Vec wire.Field}
    {n : Usize} (hd : DealOk I x s sz more data Flight Rel Out b echo lists spread step deals own dl f n) :
    Meets X.toTables line endKind (prep.deal I x sz more data) ((p.head b echo lists spread step).run s) (line x)
      fun t x' v => Rel x' v.2 ∧ ∃ fs' pts0 pts c ld y, fs'.val = f.val ++ more.val ∧ t = .Ok (pts, c, ld) ∧
        v.1 = .done y ∧ Out fs' ld v.2 y ∧
        prep.taking I x' deals own ld n = ok pts0 ∧ SizesMade sz pts0 c pts := by
  exact deal_ok hI hw hx sz pre more data hd
end Refine.MoulinMajorityFull
