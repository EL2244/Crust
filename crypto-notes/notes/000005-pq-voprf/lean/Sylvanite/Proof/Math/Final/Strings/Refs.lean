import Sylvanite.Proof.Math.Final.Strings.Basic
import Sylvanite.Spec.Math.Final.LawsCost
import Sylvanite.Spec.Math.Final.LawsLast
import Sylvanite.Proof.Math.Final.World
import Sylvanite.Proof.Math.Final.LawsCost
import Sylvanite.Proof.Math.Final.LawsLast
import Sylvanite.Spec.Lemmas.Eqns.Spec.Encode
/-! A validated key has the reference that was asked for, and Blind takes `nOut` inputs. -/
namespace Sylvanite.Final
open Function Bridge
open _root_.Sylvanite.Comp hiding pure

structure Strings.RefLaws {Leak : Type} (S : Scheme Bytes Strings.RS Leak) (H : ∀ q, Strings.RS q) : Prop where
  pinned : ∀ pk r l ck, May H (S.validate pk (some r)) (l, some ck) → S.cref ck = r
  arity : ∀ ck t xs l o, May H (S.blind ck t xs) (l, some o) → xs.length = S.nOut

namespace Setting
open Strings
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

/-- The scheme over strings. -/
noncomputable abbrev S₁ := scheme T.W (attempts T.W) T.Good T.β

variable (O : Bytes → Block)

theorem may_lower {α} {c : Comp (TQ C N) (TR C N) α} {a}
    (h : May (R := RB Bytes Block) O (c.subst T.β.lower) a) : May (T.ext O) c a := by
  rwa [May, T.eval_subst_lower] at h

theorem len_kref (d : Digest) : (kref C d).length = num(digestBytes + 1) := by simp [kref]

theorem refLaws : RefLaws T.S₁ O where
  pinned pk r l ck h := by
    obtain ⟨o, -, e⟩ := may_map (T.may_lower O (c := T.S₀.validate pk (some r)) h)
    have := (Option.filter_eq_some_iff.1 (Prod.mk.inj e).2).2
    exact (of_decide_eq_true this).symm
  arity ck t xs l o h := by
    obtain ⟨rnd, -, h⟩ := may_bind (T.may_lower O (c := T.S₀.blind ck t xs) h)
    obtain ⟨⟨l', o'⟩, h, e⟩ := may_map h
    have h := may_liftR h
    dsimp only [attempts, Seeding.wBlind] at h
    split at h
    · rename_i e'
      rw [← (partialInv_some e' :)]; exact List.length_ofFn
    · cases may_pure h; cases e

end Setting
end Sylvanite.Final
