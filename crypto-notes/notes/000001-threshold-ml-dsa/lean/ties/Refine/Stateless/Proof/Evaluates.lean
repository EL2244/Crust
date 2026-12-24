import Refine.Stateless.Proof.LinkDecode
import Refine.Stateless.Proof.Start
import Refine.Stateless.Proof.LateEight
import Refine.Stateless.Proof.LateNine
/-! # The evaluators' calls are the steps on bytes -/
noncomputable section
namespace Refine.Stateless
open Common Rust _root_.Stateless nunatak_stateless Late

theorem steps [nunatak_stateless.Ext] {O : Oracles} {K : Keys} {e : Party} {k : keys.Keys} (R : Runs O) (hm : K.Z.mac = O.mac)
    (hk : HoldsKeys K e k) : Steps O K e k :=
  have key {s g w1 dealt o t r} (f : K.Fits s e) (h : Ready s (setting O K s e g w1 dealt) o t r) :
      Keyed s (setting O K s e g w1 dealt) k :=
    keyed R hk g w1 dealt h.begun.2.1.session.2.1 (h.begun.2.1.role.imp And.right And.right) f h.begun.1
  { outside := fun s l h _ => outside_spec hk s l h
    invalid := invalid_spec
    lacking := lacking_spec hk
    start := fun s l l' w1 dealt he _ hl _ => start_spec R hm hk s l l' w1 dealt he hl
    roundings := fun s L r h g hb _ h0 hh => roundings_field s L r h g hb h0 hh
    prepare := fun _ _ _ _ r h told ha hb hd ht hh => prepare_spec hk r h told ha hb hd ht hh
    six := fun _ _ _ _ _ _ _ f h => six_spec (key f h) h.fixed
    seven := fun _ _ _ _ _ x f h => seven_spec (key f h) h x
    eight := fun _ _ _ _ _ x f h => eight_spec (key f h) h x
    nine := fun _ _ _ _ _ _ _ x f h7 h hs => nine_spec (key f h) h7 h hs x
    reported := fun r told he ht hl => reported_spec R hm hk r told he ht hl }

theorem evaluates_of (h : Words64 → Reads) : Evaluates := fun w => ⟨h w, fun _ _ _ _ R hm hk => ⟨steps R hm hk, deals R hk⟩⟩
theorem evaluates : Evaluates := evaluates_of reads

end Refine.Stateless
