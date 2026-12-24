import Sylvanite.Spec.Math.Protocol.Bytes.Full
import Sylvanite.Spec.Instance
import Sylvanite.Spec.Lemmas.Math.Nizk.Wire
/-! The byte encodings of the two proof systems of a suite. -/
namespace Sylvanite.Consts
open Nizk Hash Params
variable {P : Params} (C : Consts P)

/-- The upper half of the INIT tag of system `sys`. -/
def dom (sys : ℕ) : ℕ := 0x5301 * 2 ^ 16 + C.id * 2 ^ 8 + sys

theorem tag_dom (sys k i : ℕ) : tag (C.dom sys + k) i = tg C.id (sys + k) i := by
  exact congrArg (BitVec.ofNat 64) (by rw [dom]; omega)

/-- The fields of the client's `h₀`, after the tag. -/
def stCl (st : ClSt C.hashes) : Option (List Byte) :=
  some ((frame 0 [encD st.kid, st.tag.1.1, encFs st.h, st.ct.enc]).drop 8)

/-- The words of the key's `h₀`, after the tag. -/
noncomputable def stPk (pk : PubKey C.hashes) : Option (List Byte) :=
  some (bytes (List.ofFn C.pd ++ C.bodyWords pk))

theorem frame_drop (t t' : Word) (f) : Fips202.bytesOfLane t ++ (frame t' f).drop 8 = frame t f := by
  rw [frame, frame, List.drop_left' (Fips202.length_bytesOfLane _)]

variable {C}
theorem stCl_inj (h : C.Fits) (a a' b) (e : C.stCl a = some b) (e' : C.stCl a' = some b) :
    a = a' := by
  obtain ⟨k, t, x, c⟩ := a; obtain ⟨k', t', x', c'⟩ := a'
  have e0 := congrArg (Fips202.bytesOfLane 0 ++ ·) (Option.some.inj (e.trans e'.symm))
  simp only [frame_drop] at e0
  have he := h.e
  have l : ∀ (k : Digest) (t : Tag P) (x : Fin P.e → P.F) (c : P.Ct),
      ∀ y ∈ [encD k, t.1.1, encFs x, c.enc], y.length < 2 ^ 64 := fun k t x c => by
    simp only [List.forall_mem_cons]
    exact ⟨by simp, short_lt _, by simp; omega, c.length_enc ▸ h.ct, nofun⟩
  have := (frame_inj (l _ _ _ _) (l _ _ _ _) e0).2
  simp only [List.cons.injEq, and_true] at this
  cases encD_injective this.1; cases Subtype.ext (Subtype.ext this.2.1)
  cases encFs_injective h.p this.2.2.1; cases Ct.enc_injective this.2.2.2; rfl

theorem stPk_inj (h : C.Fits) (a a' b) (e : C.stPk a = some b) (e' : C.stPk a' = some b) :
    a = a' :=
  C.bodyWords_injective h.q
    (digest_append_inj (bytes_injective (Option.some.inj (e.trans e'.symm)))).2

theorem countable_of_st {St : Type} {st : St → Option (List Byte)} (hs : ∀ a, (st a).isSome)
    (h : ∀ a a' b, st a = some b → st a' = some b → a = a') : Countable St :=
  Function.Injective.countable (f := st) fun a a' e => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hs a)
    exact h a a' b hb (e ▸ hb)

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] (c : ClientCfg P K) (k : KeyCfg P)

variable (C) in
noncomputable def clCodec := TailA.codec (m := c.nr) (d := c.k + c.l) (η := c.η) (J₀ := c.J₀)
  (J₁ := c.J₁) (C.dom 0x40) C.stCl c.basis c.bits c.μ c.l c.zb₀ c.zb₁

variable (C) in
noncomputable def pkCodec := TailB.codec (q := P.q) (m := k.nr) (d := k.k + k.l) (η := k.η)
  (J₀ := k.J) (J₁ := 0) (ρ := k.ρ) (nb := k.nb) (dq := k.dq) (C.dom 0x80) C.stPk k.bits k.l k.zb 0

/-- Sizes that the proof encodings need. -/
structure ProofFits : Prop where
  Bc : c.B ≠ 0
  Bk : k.B ≠ 0
  qc : P.q ≤ 2 ^ c.bits
  qk : P.q ≤ 2 ^ k.bits
  z0 : 1 ≤ c.zb₀ ∧ 2 ^ c.zb₀ < P.q
  z1 : 1 ≤ c.zb₁ ∧ 2 ^ c.zb₁ < P.q
  zk : 1 ≤ k.zb ∧ 2 ^ k.zb < P.q

variable {c k}
omit [Fintype K] in
theorem clCodec_ok (h : C.Fits) (f : ProofFits c k) : (C.clCodec c).Ok c.l :=
  TailA.codec_ok _ _ _ (by have := h.id; rw [dom]; omega) (stCl_inj h) f.qc (.inr f.z0) (.inr f.z1)

omit [Fintype K] in
theorem pkCodec_ok (h : C.Fits) (f : ProofFits c k) : (C.pkCodec k).Ok k.l :=
  TailB.codec_ok _ (by have := h.id; rw [dom]; omega) (stPk_inj h) f.qk (.inr f.zk) (.inl rfl)

noncomputable def proofBytes (h : C.Fits) (f : ProofFits c k) :
    ProofBytes (proofs C.hashes c k) :=
  haveI := countable_of_st (fun _ => rfl) (stCl_inj h)
  haveI := countable_of_st (fun _ => rfl) (stPk_inj h)
  haveI : NeZero c.B := ⟨f.Bc⟩
  haveI : NeZero k.B := ⟨f.Bk⟩
  { w := (C.pkCodec k).words
    hw := (pkCodec_ok h f).words_inj
    cl := Wire.bridge (clCodec_ok h f).inj c.B
    pk := Wire.bridge (pkCodec_ok h f).inj k.B
    kcl := fun x => by
      obtain ⟨j, i, hj, hi, e⟩ := (C.clCodec c).toWire.enc_tag x
      have := kindOf_eq h.id (by omega) hi (e.trans (C.tag_dom 0x40 j i))
      refine this ▸ ?_; omega
    kpk := fun x => by
      obtain ⟨j, i, hj, hi, e⟩ := (C.pkCodec k).toWire.enc_tag x
      have := kindOf_eq h.id (by omega) hi (e.trans (C.tag_dom 0x80 j i))
      refine this ▸ ?_; omega }

end Sylvanite.Consts
