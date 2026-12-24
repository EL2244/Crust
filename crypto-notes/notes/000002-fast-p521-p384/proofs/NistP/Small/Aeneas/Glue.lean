import NistP.Small.Aeneas.Glue.Secret
import NistP.Small.Aeneas.Glue.Prepare
import NistP.Small.Aeneas.Glue.Verify
/-! # curve.rs over a field that is good -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}

/-- What is checked on the dump by evaluation. -/
def checked (D : Dump) : Bool := fineComb D && finePick D && finePrepare D && fineSecret D

variable (g : K.Good) (f : Fine K) (h : checked K.D)
include g f h

theorem answers (m0 : K.D.method = 0) {c : curve.Curve L} (m : Made K c) : Answers K c := by
  simp only [checked, Bool.and_eq_true] at h
  obtain ⟨⟨⟨fc, fp⟩, fq⟩, fs⟩ := h
  exact ⟨public_key_spec g f fs m, ecdh_spec g f fs fc m0 m, sign_spec g f fs m, verify_spec g f fc fp m, fun _ => prepare_key_spec g f fc fq m.ready,
    fun _ => verify_prepared_spec g f fc fp m, fun _ => prepare_peer_spec g f fc fq m.ready, fun _ => ecdh_prepared_spec g f fs m⟩

theorem makes {cpu} {bits : Usize} (hL : L.val = 48 ∧ bits.val = 384 ∧ C = P384 ∨ L.val = 66 ∧ bits.val = 521 ∧ C = P521)
    (m0 : K.D.method = 0 ∧ K.layout = 0) (p : curve.Parameters.new bits cpu 0#usize ⦃ c => Params K c ⦄) : Makes K L cpu := by
  simp only [checked, Bool.and_eq_true] at h
  exact new_spec g f h.1.1.1 h.1.2 hL m0 p

end NistP.Small.Aeneas
