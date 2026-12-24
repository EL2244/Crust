import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.Kdf
import Sylvanite.Proof.Math.Quantum.ViaZero
import Sylvanite.Proof.Math.Final.Fresh
/-! The cores on seeds and fresh keys for Sylvanite, against quantum adversaries. -/
open ENNReal
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Privacy Quantum Bridge Hash Consts Nizk Scheme
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem kind_deriveIn (m l) : kindOf (deriveIn C m l) = 0x61 := by
  have e : 8 ≤ ("Sylvanite-v1-DeriveKey".toList.map (BitVec.ofNat 8 ·.toNat)).length := by
    decide +kernel
  have : wordAt (deriveIn C m l) 0 = wordAt
      ("Sylvanite-v1-DeriveKey".toList.map (BitVec.ofNat 8 ·.toNat)) 0 := by
    unfold deriveIn wordAt
    generalize List.map _ _ = p at e
    rw [List.append_assoc, List.append_assoc, List.append_assoc, mul_zero,
      List.drop_zero, List.drop_zero, List.take_append_of_le_length e]
  rw [kindOf, this]; decide +kernel

theorem deriveIn_encD_inj (m l m' l') (e : deriveIn C (encD m) l = deriveIn C (encD m') l') :
    m = m' ∧ l = l' := by
  have h : (encD m).length = (encD m').length := by simp
  unfold deriveIn at e
  generalize List.map _ _ = p at e
  rw [h, List.append_assoc, List.append_assoc _ (encD m')] at e
  obtain ⟨a, b⟩ := List.append_inj (List.append_cancel_left e) h
  exact ⟨encD_injective a, b⟩

theorem map_digest_unif : (PMF.uniformOfFintype Block).map digest = PMF.uniformOfFintype Digest := by
  have e : (digest : Block → Digest) = Prod.snd ∘
      ((Fin.appendEquiv num(digestWords) num(17 - digestWords)).symm.trans (Equiv.prodComm _ _) : Block ≃ (Fin num(17 - digestWords) → Word) × Digest) :=
    rfl
  rw [e, ← PMF.map_comp, uniform_map_equiv, uniform_map_snd]

theorem kdfErr_le (T u : ℕ) : kdfErr Digest T u u ≤ (8 * u * (T + u) : ℕ) / 2 ^ num(digestBits / 2) := by
  have c : rt (Fintype.card Digest : ℝ≥0∞)⁻¹ = (2 ^ num(digestBits / 2))⁻¹ := by
    rw [← rt_of_sq (2 ^ num(digestBits / 2))⁻¹, ← ENNReal.inv_pow, ← pow_mul, KeyCfg.card_digest]
  rw [kdfErr, rt_mul, rt_mul, c, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, ← add_mul]
  grw [rt_nat_le, rt_nat_le]
  gcongr
  norm_cast
  nlinarith

namespace Setting
variable (T : Setting C N)

/-- No string of a typed query has the kind byte `0x61`, which marks the inputs of the key derivation. -/
def Apart : Prop := ∀ x, kindOf (T.β.enc x) ≠ 0x61

variable {T} (h : T.Apart)
include h

theorem Apart.read (q) : (T.β.read q).Cost (wAt fun m l => deriveIn C (encD m) l) 0 := by
  refine Cost.map ?_ _
  induction (Finset.univ : Finset (T.β.I q)).toList with
  | nil => exact .pure _ _
  | cons i is ih =>
    refine Cost.bind (n := 0) (m := 0) ((Cost.ask (R := RB Bytes Block) _).mono (le_of_eq (if_neg ?_)))
      fun _ => ih.map _
    rintro ⟨m, l, e⟩
    exact h _ ((congrArg kindOf e).trans (kind_deriveIn ..))

theorem Apart.off {α} (c : (C.seeding N).M α) :
    Off T.β.lower (fun m l => deriveIn C (encD m) l) (liftR c) := by
  rw [Off, Seeding.liftR_lower]; exact Cost.subst h.read (Cost.zero c)

theorem Apart.quiet {Leak} (Y : Parties C N Leak) :
    (typed T.W Y T.Good).OffMaster T.β.lower fun m l => deriveIn C (encD m) l where
  hash
    | .inl b => (Cost.ask (R := RB Bytes Block) b).mono (by unfold wAt; split <;> simp)
    | .inr q => (h.read q).mono (by simp)
  keyGen s := by simp only [typed]; split; exacts [.pure _ _, h.off _]
  upkeep _ := (h.off _).map _
  blindEval _ _ _ := h.off _
  evaluate _ _ _ := (h.off _).map _
  verify _ _ _ _ := h.off _
  validate _ _ := (h.off _).map _
  blind _ _ _ := Off.bind (c := coin _) (Cost.coin _ 0) fun _ => (h.off _).map _
  finalize st r := by cases st; exacts [.pure _ _, (h.off _).map _]

/-- **Derived seeds**, for `T` hash queries and `u` keys. -/
theorem q_kdfCore {Leak} (Y : Parties C N Leak) (M : Reg Bytes) :
    (typed T.W Y T.Good).KdfCore (T.qmodel M) fun T u => kdfErr Digest T u u :=
  kdfCore_qrom (out := fun b => encD (digest b)) (enc := encD) (h.quiet Y) deriveIn_encD_inj rfl
    (by rw [show (typed T.W Y T.Good).seed = uniformDigest from rfl, uniformDigest, ← map_digest_unif,
      PMF.map_comp]; rfl) fun _ _ => rfl

theorem q_kdfCore_closed {Leak} (Y : Parties C N Leak) (M : Reg Bytes) :
    (typed T.W Y T.Good).KdfCore (T.qmodel M) fun T u => (8 * u * (T + u) : ℕ) / 2 ^ num(digestBits / 2) :=
  fun A qH u a b => (q_kdfCore h Y M A qH u a b).mono (kdfErr_le ..)

omit h in
theorem apart_of {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K}
    {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) {T : Setting C (proofs C.hashes c k)}
    (e : T.β = bridge h (proofBytes h f)) : T.Apart := by
  rw [Apart, e]
  rintro ⟨(q | q | q) | q, i⟩ e
  · have := kindOf_hEnc (w := (proofBytes h f).w) _ h ⟨q, i⟩
    rw [show kindOf (C.hEnc _ _ ⟨q, i⟩) = 0x61 from e] at this; simp at this
  · obtain ⟨j, n, hj, hn, e'⟩ := (C.clCodec c).toWire.enc_tag ⟨q, i⟩
    have := (kindOf_eq h.id (by omega) hn (e'.trans (C.tag_dom 0x40 j n))).symm.trans e
    omega
  · have := ((proofBytes h f).kpk ⟨q, i⟩).1.trans_eq e
    omega
  · have := kindOf_xEnc (w := (proofBytes h f).w) _ h ⟨q, i⟩
    rw [show kindOf (C.xEnc _ _ ⟨q, i⟩) = 0x61 from e] at this; simp at this

end Setting
end Sylvanite.Final

namespace Sylvanite.Suites
open Final Quantum Scheme

protected theorem _root_.Sylvanite.SuiteId.apart (s : SuiteId) : s.setting.Apart := Setting.apart_of s.fits s.proofFits rfl
protected theorem _root_.Sylvanite.SuiteId.q_kdfCore (s : SuiteId) (M : Reg Bytes) :
    (typed s.setting.W (attempts s.setting.W) s.setting.Good).KdfCore (s.setting.qmodel M)
      fun T u => (8 * u * (T + u) : ℕ) / 2 ^ num(digestBits / 2) := Setting.q_kdfCore_closed s.apart _ M
protected theorem _root_.Sylvanite.SuiteId.q_freshCore (s : SuiteId) (ht : s.tagged) (M : Reg Bytes) :
    (typed s.setting.W (attempts s.setting.W) s.setting.Good).FreshCore
      (s.setting.qmodel M) (1 / 2 ^ num(digestBits - 23)) := freshCore_qrom s.freshCore

end Sylvanite.Suites
