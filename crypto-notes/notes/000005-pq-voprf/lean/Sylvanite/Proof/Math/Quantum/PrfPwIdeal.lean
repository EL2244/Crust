import Sylvanite.Proof.Math.Quantum.PrfIdeal
import Sylvanite.Proof.Math.Quantum.PrfPwKey
import Sylvanite.Proof.Math.Final.Core
/-! A bound in the ideal world of every simulator bounds game R4 for all keys and symbols. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme
open Sylvanite.Comp hiding pure

/-- The event has probability at most `p` in the ideal world of every simulator. -/
def Scheme.Hard {Q R Leak α} (S : Scheme Q R Leak) {M : Model Q R} (A : M.Adv Srv (Srv.Ans Leak) α)
    (E : α → Prop) (p : ℝ≥0∞) : Prop :=
  ∀ {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]
    (M' : Model Q' R') (Y : Simulator M M' Leak), Pr (S.ideal Y A) E ≤ p

theorem Scheme.Hard.fix {Q R Leak α} {S : Scheme Q R Leak} {M : Model Q R}
    {A : M.Adv Srv (Srv.Ans Leak) α} {E p} (h : S.Hard A E p) {Q' : Type} {R' : Q' → Type}
    [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]
    (Y : Simulator M (rom Q' R') Leak) (H) :
    Pr ((S.idealO Y A).run (fixFn S H) []) (fun o => E o.1.1) ≤ p := by
  have := h ((rom Q' R').at H (τ := Unit) (fun e => e.elim) ()) ⟨Y.σ, Y.init, Y.step⟩
  rw [Scheme.ideal_eq] at this
  erw [PMF.pure_bind, Privacy.Pr_map] at this
  refine le_trans (le_of_eq ?_) this
  have e := run_map_state' (fun L : Table => ((), L)) (h := fixFn S H)
    (h' := S.lazyFn ((rom Q' R').at H (τ := Unit) (fun e => e.elim) ())) (by
      rintro ((e | q) | p) L
      · exact e.elim
      all_goals simp [fixFn, Scheme.lazyFn, prodH, Model.at, PMF.pure_map]) (S.idealO Y A) []
  have e' := congrArg (Pr · fun o => E o.1.1) e
  simp only [Privacy.Pr_map] at e'
  have r : ∀ i t xs, readsFn (M' := (rom Q' R').at H (τ := Unit) (fun e => e.elim) ()) i t xs =
      readsFn (M' := rom Q' R') i t xs := fun i t xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [readsFn, ih]; rfl
  have w : S.simStepO (M' := (rom Q' R').at H (τ := Unit) (fun e => e.elim) ())
      ⟨Y.σ, Y.init, Y.step⟩ = S.simStepO Y := by
    funext b q s
    unfold Scheme.simStepO wrap
    congr 2; funext x f; cases x <;> rfl
  have : S.idealO (M' := (rom Q' R').at H (τ := Unit) (fun e => e.elim) ()) ⟨Y.σ, Y.init, Y.step⟩ A =
      S.idealO Y A := by
    unfold Scheme.idealO
    congr 1; funext q s
    rcases q with q | q
    · simp only [Scheme.idealStepO, w]
    · cases q <;> simp only [Scheme.idealStepO, Scheme.idealCallO, r, w] <;> rfl
  rw [this]
  exact e'

namespace QPrf
open Quantum Suite Suite.QPrf Function
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {X : QExtractor C N u} {M : Reg (TQ C N)} {α : Type}
  {A₁ : List (List ℕ × Option (Bytes × Bytes)) → (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α}

open Classical in
theorem four_le (hX : X.Physical) {dl cm : ℕ → ℕ → ℝ≥0∞} {Rel} (hS : X.Sound Rel dl cm)
    (hA : ∀ m, Calls (A₁ m) Srv.wFat 0) {E p} (h : (tsch T).Hard (Scheme.newKeys u >>= A₁) E p)
    (d) {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F}
    (hPt : Pt.grp = fun p => (p.1, p.2.1)) {ks : List (Made C N)} (hl : ks.length = u) (G H) :
    Ex (PMF.uniformOfFintype _) (fun Z => Pt.idealVal (gateProg (keysOf (sks u d ks)) G Z H
      (advB T X d A₁ ks (secs u ks))) fun r =>
        @ite _ (X.ok r.2 ∧ E r.1) (propDecidable _) 1 0) ≤ p := by
  let V : Par C N u := ⟨d, Pt, fun _ => G, fun l => pure (ks.getD l.length (0, none))⟩
  have k : ∀ n ≤ u, keysV V n = pure (ks.take n) := fun n hn => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [keysV, ih (by omega)]
      simp only [V, pure_bind]
      congr 1
      rw [List.take_add_one, List.length_take, min_eq_left (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      rfl
  have a := ideal_at (T := T) (V := V) hX hS (fun p => congrFun hPt p) hA H E
  rw [k u le_rfl, List.take_of_length_le hl.le] at a
  erw [ex_pure] at a
  refine le_trans (ex_mono _ fun Z _ => ?_) (a.trans (le_trans (le_of_eq ?_)
    (h.fix (prfSim T X V M hX).simulator H)))
  · rw [ideal_eq_run4]
    refine ex_mono _ fun o _ => ?_
    split_ifs <;> simp_all
  · let c := ((tsch T).idealO (prfSim T X V M hX).simulator (Scheme.newKeys u >>= A₁)).subst
      (R' := fun _ : Triple => Bytes) fun
        | .inl (.inl e) => Empty.elim e
        | .inl (.inr q) => pure (H q)
        | .inr p => ask p
    have e : ∀ L, Pr (((tsch T).idealO (prfSim T X V M hX).simulator (Scheme.newKeys u >>= A₁)).run
        (fixFn (tsch T) H) L) (fun o => E o.1.1) =
        Pr (Sylvanite.out (fun _ => (tsch T).out) c L) fun o => E o.1 := fun L => by
      rw [Sylvanite.out, Privacy.Pr_map, run_subst]
      congr 2
      funext y L
      rcases y with (e | q) | p
      exacts [e.elim, rfl, (run_ask ..).symm]
    simp only [e]
    erw [out_tape (enc_inj T) encD c (Finset.nodup_toList Finset.univ), pr_bind_ex]
    rfl

end QPrf
end Sylvanite.Final
