import Sylvanite.Proof.Math.Final.LawsCost
import Sylvanite.Proof.Math.Final.PoprfLocal
import Sylvanite.Proof.Math.Final.PoprfTwin
/-! Calls of H2 as strings and as typed queries. -/
namespace Sylvanite.Final.Setting
open Suite Seeding Bridge Consts Hash
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

include T in
theorem kindOf_h2In (k) : kindOf (h2In C k) = 2 :=
  kindOf_eq T.fits.id (by omega) (by omega : 0 < 2 ^ 32) (wordAt_zero ..)

theorem kindOf_enc (q : (C.seeding N).Q) (h : isH2 (.inr q) = false) (i) :
    kindOf (T.β.enc ⟨q, i⟩) ≠ 2 := by
  rcases q with (q | q | q) | q
  · have hx := C.hTag_mem N ⟨q, i⟩
    have := kindOf_eq T.fits.id (by have := hx.1; simp at this; omega) hx.2
      (C.wordAt_hEnc N T.E.w ⟨q, i⟩)
    refine fun e => ?_
    have e' : (C.hTag N ⟨q, i⟩).1 = 2 := this.symm.trans e
    rcases q with _ | _ | _ | _ | _ | _
    · cases e'
    · cases e'
    · cases e'
    · cases i <;> cases e'
    · cases e'
    · cases h
  · have := T.E.kcl ⟨q, i⟩
    exact fun e => by rw [show kindOf (T.E.cl.enc ⟨q, i⟩) = 2 from e] at this; omega
  · have := T.E.kpk ⟨q, i⟩
    exact fun e => by rw [show kindOf (T.E.pk.enc ⟨q, i⟩) = 2 from e] at this; omega
  · have := kindOf_xEnc (w := T.E.w) N T.fits ⟨q, i⟩
    exact fun e => by rw [show kindOf (C.xEnc N T.E.w ⟨q, i⟩) = 2 from e] at this; simp at this

theorem local_h2 [DecidableEq (TQ C N)] [∀ q, Fintype (TR C N q)] [∀ q, Nonempty (TR C N q)] :
    T.model.Local (fun q => (T.lst.parse q).isSome) isH2 := by
  refine local_lower T.β _ _ (fun _ => rfl) fun q h i => ?_
  show ((Function.partialInv (h2In C) _).map _).isSome = false
  cases e : Function.partialInv (h2In C) (T.β.enc ⟨q, i⟩) with
  | none => rfl
  | some k =>
    have : h2In C k = T.β.enc ⟨q, i⟩ := by
      unfold Function.partialInv at e
      split_ifs at e with c
      cases e; exact c.choose_spec
    exact absurd (this ▸ T.kindOf_h2In k) (T.kindOf_enc q h i)

theorem asString_gives (H) (h : T.Ok H) (q) : Gives H (asString T.W q) (H q) := by
  rcases q with _ | ((_ | _ | _ | _ | _ | _) | _) | _ <;> try rfl
  rename_i kid t x F
  exact congrArg PMF.pure (h (.inl (.inl (.h2 kid t x F)))).symm

theorem asString_qbound (q) : (asString T.W q).QBound 1 := by
  rcases q with _ | ((_ | _ | _ | _ | _ | _) | _) | _ <;> first | exact Cost.ask _ | exact (Cost.ask _).map _

theorem asString_avoids (q) : (asString T.W q).Cost (fun q => if isH2 q then 1 else 0) 0 := by
  rcases q with _ | ((_ | _ | _ | _ | _ | _) | _) | _ <;> first | exact Cost.ask _ | exact (Cost.ask _).map _

end Sylvanite.Final.Setting
