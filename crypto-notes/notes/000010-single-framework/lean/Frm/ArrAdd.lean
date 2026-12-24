import Frm.ArrPick
import Frm.KeyJoin
import Frm.PubTop
namespace Frm.Arr
open Comp Lean.Grind
variable {K Pb In Sl X O HX HY A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O] {δ : Rat}
variable (a : Arr) (w : World a) (Γ : Prg (Fin a.N) Pb In Sl X O HX HY) (uY : List HY) (B : BoxPar (Fin a.N) X O)

/-- The variants with verified openings, on any MPC layer p. -/
noncomputable def formOn (p : Pack (BH (Fin a.N) (Lab Sl In) X O) (BB Pb O) (BN (Fin a.N) (Lab Sl In) X O ⊕ A) (BD (Fin a.N) (Lab Sl In) X O ⊕ C)) :
    Pack (SH (Fin a.N) In HX) (SB Pb HY) (IA (Fin a.N) In Sl HX A) (IC (Fin a.N) Pb In O HY C) := match a.form with
  | .late => ⟨_, _, Late.scheme Γ (pol a w) (late a w) uY p.R, Late.simOn Γ (pol a w) (late a w) B (p.σ.comp (Late.toQ _ _ X O A C))⟩
  | _ => ⟨_, _, scheme Γ (pol a w) uY p.R, ((p.σ.left HX HY).right _ _).comp (simRun Γ (pol a w) B A C)⟩
variable {a w Γ uY B}
omit [Mod K X] in
theorem formOn_ok {adm} (hv : a.valid = true) (hΓ : Fits a K adm Γ) (hc : B.cor = cor a w) (hB : B.Reads) {S : Src (Fin a.N) Pb X A C} {p}
    (h : p.Ok δ ((box B).on S)) : (formOn a w Γ uY B p).Ok δ (ideal Γ (pol a w) B.x0 uY S) := by
  have hm := (Arr.valid_spec hv).formN
  unfold formOn
  cases e : a.form with
  | late =>
    refine Late.late_engine Γ (pol a w) (late a w) B hc hB rfl (fun o => ?_) uY S h
    rw [e] at hm
    exact meets a w Γ _ _ (fun W V ok q => by cases q; exact ok) (by simpa [← hΓ.once, o] using (Bool.and_eq_true_iff.1 hm).1) o
  | _ => exact engine_ideal Γ (pol a w) B hc hB uY h

variable {E : Env a K X O} (hv : a.valid = true) (ho : Feat.opens ∈ a.form.needs)
include hv ho
omit [Mod K X] [Mod K O] in
theorem opens : a.Opens := by
  have s := (Arr.secure hv).2
  cases e : a.form <;> rw [e] at s ho <;> first | exact s | exact s.1 | exact absurd ho (by simp [Form.needs])
theorem opener_valid {L : Type} {S : Src (Fin a.N) Pb X A C} {Y : Src (Fin a.N) Pb (Fin a.N → X) A' C'} {τ}
    (hY : Realizes δ Y τ ((Lss.deal (sh a w E) (cor a w) 0).on S)) :
    (opener (L := L) a w E S Y τ).Ok (err a E δ) ((box (par a w K (Big a))).on S) :=
  opener_ok hY (Arr.secure hv).1 (opens hv ho)
theorem big_honest (W : List (Fin a.N)) (h : Big a W) : ∃ j ∈ W, cor a w j = false := by
  have lt : a.f < a.T := by have := (Arr.secure hv).1; rcases opens hv ho with h | h <;> omega
  have c := honest_count (p := cor a w) (l := w.bad) h.1 fun _ k => of_decide_eq_true k
  have := h.2; have := w.few
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (l := W.filter fun i => !cor a w i) (by omega)
  exact ⟨j, (List.mem_filter.1 hj).1, by simpa using (List.mem_filter.1 hj).2⟩
end Frm.Arr
