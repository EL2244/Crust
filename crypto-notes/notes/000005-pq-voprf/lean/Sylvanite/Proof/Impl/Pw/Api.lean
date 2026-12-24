import Sylvanite.Spec.Suite
import Sylvanite.Spec.Code.Pw.Api
import Sylvanite.Proof.Impl.Pw.Host
import Sylvanite.Proof.Impl.Final.Suites
import Sylvanite.Proof.Math.Final.Lengths
import Sylvanite.Proof.Math.Final.TransferLeak
import Sylvanite.Proof.Math.Passwords.Refine
/-!
The scheme `spec` of each suite is `Brief` for any oracle: `brief_spec` and `SuiteId.brief`, with `Brief.mapLeak` and
facts about digests.
-/
open Aeneas Aeneas.Std PMF

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final
variable {Leak Leak' : Type} {S S' : Scheme Bytes H Leak} {O : Bytes → Block}

theorem Brief.mapLeak (h : Brief S O) (f : Leak → Leak') : Brief (S.mapLeak f) O := by
  constructor <;> intros <;> rename_i o ho y hy <;>
    simp only [Comp.eval_map, mem_support_map_iff] at ho <;> obtain ⟨o, ho, rfl⟩ := ho
  exacts [h.eval _ _ _ o ho y hy, h.blind _ _ _ o ho y hy, h.finalize _ _ o ho y hy]

theorem card_digest : Fintype.card Digest = Fintype.card (List.Vector Byte num(digestBytes)) := by
  rw [card_bytes, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin,
    Nat.card_congr (BitVec.equivFin (m := 64)).toEquiv, Nat.card_fin, ← pow_mul]

theorem uniformDigest_eq : uniformDigest = bytes num(digestBytes) := by
  have := Sample.uniform_map_inj (β := List.Vector Byte num(digestBytes)) (f := fun d : Digest => ⟨encD d, length_encD d⟩)
    (fun a b e => encD_injective (congrArg Subtype.val e)) card_digest
  rw [bytes, ← this]
  exact (map_comp (fun d : Digest => (⟨encD d, length_encD d⟩ : List.Vector Byte num(digestBytes))) _ List.Vector.toList).symm

open Code Nizk Consts Seeding Suite in
theorem brief_spec {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (Good β O) :
    Brief (spec (C.wire c k) Good β) O where
  eval key t r o ho y hy := by
    simp only [spec, Final.scheme, Final.typed, attempts, liftR, Comp.subst_map, Comp.eval_map,
      mem_support_map_iff, wEvaluate] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    split at ho
    · simp only [Comp.subst_map, Comp.eval_map, mem_support_map_iff] at ho
      obtain ⟨o, -, rfl⟩ := ho
      obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hy
      have := s.main
      have e : ((a.hc.map fun d => encD d).getD []).length ≤ num(digestBytes) := by
        cases a.hc
        · exact Nat.zero_le _
        · exact (length_encD _).le
      refine decide_eq_true (show (_ ++ _ : Bytes).length < _ from ?_)
      rw [List.length_append, Params.length_encFs]
      erw [show (C.full c k).P.nMain = P.nMain from rfl]; omega
    · cases (mem_support_pure_iff _ _).1 ho; cases hy
  blind key t xs o ho y hy := by
    have hp : ∀ H st K w m r, (((proofs C.hashes c k).proveCl st K w m r).val H).isSome :=
      fun _ _ _ _ _ _ => det_isSome (det_prove ..) _
    rw [spec_blind hp] at ho
    obtain ⟨_, hd, rfl⟩ := (mem_support_map_iff _ _ _).1 ho
    obtain ⟨d, rfl⟩ := mem_uniformDigest.1 hd
    obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (val_wBlind (W := C.wire c k) (β := β) (O := O) hp key t xs d)
    erw [Code.body_eq e] at hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    unfold wBlind at e
    split at e
    · rw [Comp.val_map] at e
      obtain ⟨⟨n, o'⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨⟨req, st⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 hz
      exact decide_eq_true (cut_req h f s e').1
    · cases e; cases hz
  finalize st r o ho y hy := by
    cases st with
    | none => cases (mem_support_pure_iff _ _).1 ho; cases hy
    | some st =>
      simp only [spec, Final.scheme, Final.typed, Comp.subst_map, Comp.eval_map] at ho
      obtain ⟨o, -, rfl⟩ := (mem_support_map_iff _ _ _).1 ho
      obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hy
      refine List.all_eq_true.2 fun y hy => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      exact decide_eq_true ((length_encD _).trans_lt (by norm_num))

open Code Suites in
protected theorem _root_.Sylvanite.SuiteId.brief (s : SuiteId) (Good O) : Brief (spec s.codec Good s.bridge) O :=
  brief_spec s.fits s.proofFits s.small ..

end Sylvanite.Impl.Pw
