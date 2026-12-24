import Sylvanite.Witness.PaysForger
import Sylvanite.Witness.Misses
/-!
For an attacker that pays for its last queries, the assumption terms of the claimed bounds on the PRF and on password
guessing, for one key, are zero.
-/
open ENNReal
namespace Sylvanite.Witness
open Final Final.Model Final.Scheme Bridge
open Sylvanite.Comp hiding pure

section
variable {Q α : Type} {R : Q → Type} {M : Model Q R} {Leak : Type}

theorem misses_of_empty {ok n} {F : M.Adv Srv (Srv.Ans Leak) Forgery} (h : Always (·.2.2 = []) F) :
    Misses ok n F := (Tr.of_always h _).mono fun f g e => by rw [e]; simp

variable (S : Scheme Q R Leak) (parse : Q → Option (Bytes × Bytes × Bytes))

/-- `Paid` for a password adversary that does not call the victim's client. -/
def PaidPw (A : M.Adv Pw (Pw.Ans Leak) α) : Prop :=
  Pays S.nOut parse (fun _ => True) pwLegal (pwBook S) A

/-- Last queries and calls of the victim's client. -/
def loud : (M.E ⊕ Q) ⊕ Pw → ℕ
  | .inl (.inr q) => if (parse q).isSome then 1 else 0
  | .inr (.cli _) => 1
  | _ => 0

theorem paidPw_of_quiet {A : M.Adv Pw (Pw.Ans Leak) α} (h : A.Cost (loud parse) 0) :
    PaidPw S parse A := by
  unfold PaidPw Pays
  generalize (({}, 0) : Spent) = g
  induction A generalizing g with
  | pure a => trivial
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h.of_query
    refine ⟨?_, fun r g' _ => ih r ((h2 r).mono (by omega)) g'⟩
    rcases q with (e | q) | q
    · trivial
    · refine ⟨trivial, fun p m => ?_⟩
      simp [loud, show parse q = some p from m] at h1
    · cases q <;> trivial
  | sample p k ih => exact fun b _ => ih b (h.of_sample b) g
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N)
  [Nonempty (Fin (C.suite N).P.m)]

variable (hW : Function.Injective D.W.tag) (e : (C.suite N).η = Consts.cbdElt P)
include hW e

private theorem forger_zero {α ok} {A : (Rom.via D.β.lower).Adv Srv (Srv.Ans ℕ) α}
    (h : Pays P.nMain (lastT D.W D.Good).parse ok (fun _ => True)
      (noteB (typed D.W (attempts D.W) D.Good)) A) :
    assumed (against (setup₀ D) (manyKeys D.β.lower (typed D.W (attempts D.W) D.Good) D.base 1
      ((typed D.W (attempts D.W) D.Good).forger (lastT D.W D.Good) (clientSim D.W D.Good)
        (echo D.W D.Good) 1 A))) = 0 :=
  manyKeys_zero D hW e (misses_of_empty (Pays.forger _ _ _ _ h))

omit hW e [Nonempty (Fin (C.suite N).P.m)] in
private theorem lowered {α} {A : Rom.Adv Srv (Srv.Ans ℕ) α} (h : Paid D.spec D.last.parse A) :
    Pays P.nMain (lastT D.W D.Good).parse (·.isLeft) (fun _ => True)
      (noteB (typed D.W (attempts D.W) D.Good))
      (typedAdv D.β.lower (ownSpare (Model.seeing (Srv.relabel id) A))) :=
  Pays.typed _ (Pays.own (h.pays.seeing fun q r b b' e => by cases q <;> exact e))

theorem paid_prf_zero {α} {A : Rom.Adv Srv (Srv.Ans ℕ) α} (h : Paid D.spec D.last.parse A) :
    assumed (against (setup₀ D) ((red₀ D).prf 1 A)) = 0 := forger_zero D hW e (lowered D h)

theorem paid_pw_zero {g p} {A : Rom.Adv Pw (Pw.Ans ℕ) Bytes} (h : PaidPw D.spec D.last.parse A) :
    assumed (against (setup₀ D) ((red₀ D).pw 1 g p A)) = 0 :=
  forger_zero D hW e (Pays.rewrite (by rintro (b | q) e; exacts [rfl, nomatch e])
    (Pays.pwPrf _ _ g p (Pays.typed (parse := (lastT D.W D.Good).parse) _
      (Pays.own (Pays.seeing (fun q r b b' e => by
        rcases q with q | _ | _ | _ | _ | _ <;> first | exact e | (cases q <;> exact e)) h)))))

theorem quiet_pw_zero {g p} {A : Rom.Adv Pw (Pw.Ans ℕ) Bytes} (h : A.Cost (loud D.last.parse) 0) :
    assumed (against (setup₀ D) ((red₀ D).pw 1 g p A)) = 0 :=
  paid_pw_zero D hW e (paidPw_of_quiet _ _ h)

end Sylvanite.Witness
