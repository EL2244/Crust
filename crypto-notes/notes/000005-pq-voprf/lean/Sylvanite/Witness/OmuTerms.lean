import Sylvanite.Witness.OmuNoProof
import Sylvanite.Proof.Math.Protocol.Omu.Main
/-!
The reductions of Spec/Reductions.lean gain nothing by themselves: for a forger that never names one
more pair than it was answered, all three assumption terms are zero. Witness/Misses.lean applies
this to the reductions of the claims.
-/
open ENNReal
namespace Sylvanite.Witness
open Suite Privacy
open Sylvanite.Comp hiding pure
variable {S : Suite} (C : S.Setup)

theorem eq_pure_false {p : PMF Bool} (h : ∀ b ∈ p.support, b = false) : p true = 0 :=
  (PMF.apply_eq_zero_iff ..).2 fun e => nomatch h _ e

theorem adv_eq_zero {p p' : PMF Bool} (h : ∀ b ∈ p.support, b = false)
    (h' : ∀ b ∈ p'.support, b = false) : adv p p' = 0 := by
  simp [adv, eq_pure_false h, eq_pure_false h']

theorem hard_eq_zero [Nonempty (Fin S.P.m)]
    (h : ∀ k L, Always (fun o => ¬ S.OneMore o.2.cnt o.1)
      ((C.A k.pk k.π).sim (S.extOracle C.ext k) ⟨fun _ => 0, fun _ _ => none, L⟩)) (Ck) :
    C.hard Ck = 0 := by
  have any := fun {Q R α} (c : Comp Q R α) => Always.of_forall (P := fun _ => True) (fun _ => trivial) c
  have play : ∀ A mat, Always (· = false) (C.play A mat) := fun A mat => by
    refine (any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun _ _ =>
      (any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun ⟨o, _⟩ _ => ?_
    cases o; · exact rfl
    refine (any _).bind fun ⟨kid, L⟩ _ => (h ⟨_, _, kid, A⟩ L).bind fun ⟨fg, s⟩ ho => ?_
    dsimp only; rw [if_neg ho]; exact rfl
  have col : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
      (B : Matrix ι (Fin S.P.n) S.P.Rq → Matrix ι κ S.P.Rq → PMF Bool),
      (∀ A Y, ∀ b ∈ (B A Y).support, b = false) → mlweAdv S.P S.η ι (oneColumn S.P S.η B) = 0 :=
    fun B hB => adv_eq_zero
      (by simp only [oneColumn, PMF.mem_support_bind_iff]
          rintro b ⟨_, -, _, -, _, -, _, -, _, -, e⟩; exact hB _ _ b e)
      (by simp only [oneColumn, PMF.mem_support_bind_iff]
          rintro b ⟨_, -, _, -, _, -, _, -, e⟩; exact hB _ _ b e)
  have prf : Always (· = false) C.redPrf := (any _).bind fun _ _ => Always.subst
    ((any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun _ _ =>
      (any _).bind fun _ _ => play _ _) _
  rw [Setup.hard, col _ fun A Y b hb => ?_, col _ fun A Y b hb => ?_, prfAdv,
    adv_eq_zero (fun b hb => ?_) fun b hb => ?_]
  · simp
  all_goals obtain ⟨_, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
  exacts [prf.eval _ b hb, prf.eval _ b hb, (play _ _).eval _ b hb, (play _ _).eval _ b hb]

end Sylvanite.Witness
