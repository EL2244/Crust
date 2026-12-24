import Sylvanite.Spec.Math.Protocol.Bytes.Enc
import Sylvanite.Spec.Lemmas.Math.Oracle.Bridge
/-! All typed hash queries of a suite as groups of strings, and the function they define. -/
namespace Sylvanite

namespace Bridge
variable {Bq A Q : Type} {R : Q → Type} (β : Bridge Bq A Q R)

/-- The typed function that a function on strings defines. -/
def typedFn (O : Bq → A) (q : Q) : R q := (β.split q fun i => O (β.enc ⟨q, i⟩)).1

end Bridge

namespace Consts
variable {P : Params} {C : Consts P} (N : Proofs P C.hashes)

/-- The byte encodings of the proof systems' queries, which use their own tag kinds. -/
structure ProofBytes where
  w : N.pk.Proof → List Word
  hw : Function.Injective w
  cl : Bridge (List Byte) Block N.cl.Q N.cl.R
  pk : Bridge (List Byte) Block N.pk.Q N.pk.R
  kcl : ∀ x, 0x40 ≤ kindOf (cl.enc x) ∧ kindOf (cl.enc x) < 0x80 ∧ kindOf (cl.enc x) ≠ 0x47
  kpk : ∀ x, 0x80 ≤ kindOf (pk.enc x) ∧ kindOf (pk.enc x) ≠ 0x87

variable {N} (h : C.Fits) (E : ProofBytes N)

noncomputable def bridge : Bridge (List Byte) Block (C.seeding N).Q (C.seeding N).R :=
  ((hBridge N h E.hw).sum (E.cl.sum E.pk fun x y e => by
      have := E.kcl x; have := E.kpk y; rw [← e] at this; omega) (by
    rintro x ⟨q | q, i⟩ e <;> have := kindOf_hEnc (w := E.w) N h x
    · have h' := E.kcl ⟨q, i⟩
      rw [show C.hEnc N E.w x = E.cl.enc ⟨q, i⟩ from e] at this; simp at this; omega
    · have h' := E.kpk ⟨q, i⟩
      rw [show C.hEnc N E.w x = E.pk.enc ⟨q, i⟩ from e] at this; simp at this; omega)).sum
    (xBridge N h E.hw) (by
      rintro ⟨q | q | q, i⟩ y e <;> have := kindOf_xEnc (w := E.w) N h y
      · have h' := kindOf_hEnc (w := E.w) N h ⟨q, i⟩
        rw [show C.hEnc N E.w ⟨q, i⟩ = C.xEnc N E.w y from e] at h'; simp at this h'; omega
      · have h' := E.kcl ⟨q, i⟩
        rw [show E.cl.enc ⟨q, i⟩ = C.xEnc N E.w y from e] at h'; simp at this; omega
      · have h' := E.kpk ⟨q, i⟩
        rw [show E.pk.enc ⟨q, i⟩ = C.xEnc N E.w y from e] at h'; simp at this; omega)

/-- The typed hash functions computed from `O`; `Hs h E Hash.shakeBlock` is what the code uses. -/
noncomputable def Hs (O : List Byte → Block) : ∀ q, (C.seeding N).R q := (bridge h E).typedFn O

theorem hashEqs (O : List Byte → Block) : C.HashEqs N O E.w (Hs h E O) where
  expA _ := rfl
  h1 _ _ _ := rfl
  ht _ _ := rfl
  hc _ _ _ _ _ := rfl
  h2 _ _ _ _ := rfl
  kid0 _ _ := rfl
  kid1 _ := rfl
  kid2 _ := rfl
  kseed _ _ := rfl
  ktape σ := Prod.ext rfl (by funext j; rcases j with _ | _ | _ | _ <;> rfl)
  hedge _ _ _ _ := rfl
  bseed _ _ := rfl
  btape σ := by funext j; rcases j with _ | _ | _ | _ | _ | _ | _ <;> rfl

end Consts
end Sylvanite
