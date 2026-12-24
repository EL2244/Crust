import Sylvanite.Proof.Math.Leak.QPrfCore
/-!
Lemmas for the search games of slim quantum adversaries when KeyGen leaks, after Proof/Math/Quantum/PrfPw*: equal
ideal worlds for matching schemes (`ideal_same`), hardness of `tsch` from that of `typK` (`hard_plain`), and the bound
`real_le_totalK` of the real game.
-/
open ENNReal
namespace Sylvanite.Final.QPrf
open Sylvanite.Comp hiding pure
open Quantum hiding hon
open Suite Suite.QPrf QPrfL Function Model Scheme Privacy Leak
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {kept : Kept C N} {d : (C.suite N).ServerKey} {u : ℕ} {α : Type} {E : α → Prop}

theorem ideal_same {Q Q' R R' Λ} {S S' : Scheme Q R Λ} {M : Model Q R} {M' : Model Q' R'}
    (a : S.nOut = S'.nOut) (b : S.out = S'.out) (c : S.reqId = S'.reqId) (Y : Simulator M M' Λ)
    (A : M.Adv Srv (Srv.Ans Λ) α) : S.ideal Y A = S'.ideal Y A := by
  have r : S.rand = S'.rand := by funext p f; simp only [Scheme.rand, b]
  have n : S.note = S'.note := by funext k q; cases q <;> funext o <;> simp only [note, c]
  have l : S.limited (Q' := Q') (R' := R') = S'.limited := by funext k p f; simp only [limited, r, a]
  have s : S.simStep Y = S'.simStep Y := by funext k q f; simp only [Scheme.simStep, l]
  have t : ∀ i t xs f, S.rands i t xs f = S'.rands i t xs f := fun i t xs => by
    induction xs with
    | nil => exact fun _ => rfl
    | cons x xs ih => intro f; simp only [rands, ih, r, funext ih]
  have e : S.idealStep Y = S'.idealStep Y := by
    funext q f
    rcases q with q | q
    · simp only [idealStep, s]
    · cases q <;> simp only [idealStep, idealCall, r, n, s, t, c]
  rw [Scheme.ideal, e]; rfl

theorem hard_plain {M : Reg (TQ C N)} {A : (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α} {p}
    (h : (typK L T).Hard A E p) : (tsch T).Hard A E p := fun M' Y =>
  (congrArg (Pr · E) (ideal_same (S := tsch T) (S' := typK L T) rfl rfl rfl Y A)).trans_le (h M' Y)

section
variable {M : Reg (Q₂ C N)} {q qE qV z : ℕ} {b φ' : ℝ≥0∞} (hm : Makes L T)
include hm

open Classical in
theorem real_le_totalK {B : Advs C N u M α} (hd : Decrypts d)
    (h0 : ∀ ks n t, Distinct u ks → ks.length = u → key? ks n.1 = none → Bare t →
      Pr (witLaw (keysOf (sks u d ks)) (symsOf (sks u d ks)) (B n ks) t) (E ·.1) ≤ b) :
    ∑ n, Ex (phaseK L T u) (fun o => if Distinct u o.1 then
        Pr (realLaw (sks u d o.1) (B n o.1) o.2) E else 0) ≤
      Ex (phaseK L T u) (winFam d B E).total + u * b := by
  rw [← ex_sum]
  refine ex_le_add _ fun o ho => ?_
  obtain ⟨h1, h2, h3⟩ := phaseK_support hm o ho
  rw [Family.total, show (u : ℝ≥0∞) * b = ∑ _ : Fin u, b by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  split_ifs with hD
  swap; · exact zero_le
  refine (real_le_wit _ (undec_zero hd h3 _) _ E).trans ?_
  cases hk : key? o.1 n.1 with
  | none => exact le_add_left (h0 _ _ _ hD h1 hk h2)
  | some k =>
    refine le_add_right (le_of_eq ?_)
    have : o.1[n.1]?.bind symsK = some (symK k.1.1.coins.k) := by
      simp only [key?] at hk
      obtain ⟨a, ha, hk⟩ := Option.bind_eq_some_iff.1 hk
      simp only [ha, symsK, hk, Option.bind_some]; rfl
    simp only [this, Option.elim, winFam, hD, h1, and_self]
    erw [witExp_pr]
    rw [Function.update_eq_self_iff.2]
    funext x
    simp only [symsOf, sks, hk, Option.elim]; rfl

end

end Sylvanite.Final.QPrf
