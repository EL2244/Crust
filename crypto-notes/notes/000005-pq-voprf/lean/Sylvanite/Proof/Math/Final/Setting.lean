import Sylvanite.Spec.Math.Final.Setting
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Proof.Math.Final.AverageRom
import Sylvanite.Proof.Math.Final.Via
import Sylvanite.Proof.Math.Protocol.WireTheorems
import Sylvanite.Proof.Math.Protocol.KeyUnique
import Sylvanite.Proof.Math.Protocol.Bytes.WirePrf
import Sylvanite.Proof.Math.Nizk.WireLink
/-! The facts about a suite on which the laws of `typed` rest, and the model in which it runs. -/
open ENNReal
namespace Sylvanite.Final
open Suite Seeding Bridge Consts Nizk
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

namespace Setting
variable (T : Setting C N)

/-- The typed answers of `H` are those read from its strings. -/
def Ok (H : ∀ q, TR C N q) : Prop := ∀ q, H (.inr q) = T.β.typedFn (fun b => H (.inl b)) q

/-- The function on strings and typed queries that `O` defines. -/
noncomputable def ext (O : Bytes → Block) : ∀ q, TR C N q
  | .inl b => O b
  | .inr q => T.β.typedFn O q

theorem ok_ext (O) : T.Ok (T.ext O) := fun _ => rfl

theorem eval_lower (O : Bytes → Block) (q) :
    (T.β.lower q).eval (R := RB Bytes Block) O = PMF.pure (T.ext O q) := by
  rcases q with b | q
  · rfl
  · exact Comp.eval_of_val (T.β.val_read O q)

/-- A lowered program computes under `O` what the program computes under `ext O`. -/
theorem eval_subst_lower (O : Bytes → Block) {α} (c : Comp (TQ C N) (TR C N) α) :
    (c.subst T.β.lower).eval (R := RB Bytes Block) O = c.eval (T.ext O) :=
  Comp.eval_subst_of _ _ _ (T.eval_lower O) c

/-- Any model over strings that is an average gives one over strings and typed queries. -/
theorem pointwise_via {M : Model Bytes (RB Bytes Block)} {ok} (p : M.Pointwise ok) :
    (M.via T.β.lower).Pointwise T.Ok :=
  (p.via T.β.lower fun O _ q => ⟨_, T.eval_lower O q⟩).mono (by
    rintro H ⟨O, -, h⟩
    have e : ∀ q, H q = T.ext O q := fun q => by
      have : H q ∈ (PMF.pure (T.ext O q)).support := by rw [← T.eval_lower, h]; simp
      simpa using this
    rw [show H = T.ext O from funext e]; exact T.ok_ext O)

theorem pointwise : T.model.Pointwise T.Ok := T.pointwise_via Model.Pointwise.rom

theorem W_ok : T.W.Ok := C.codec_ok ..
theorem pk_inj : Function.Injective T.W.pk := codec_pk_inj T.fits.q T.E.hw
theorem req_inj : Function.Injective T.W.req := codec_req_inj T.hwcl

end Setting
end Sylvanite.Final
