import TableFilling.Steps
/-! The extractor keeps the values that it has measured. -/
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

variable {F : Fmt} {A : Type} [Fintype A]
/-- The values v before challenge j extend values in S before challenge i. -/
def extends' (i j : ℕ) (S : F.View → Prop) (v : F.View) : Prop := ∃ τ : F.Tr, view j (it τ) = v ∧ S (view i (it τ))
namespace Run
variable (hF : F.Hyp) (u : Run F A) {V : Iop F} (out : A → F.Prf) {P : Par} {e : Fin F.r → ℝ} (hV : V.Hyp e)
  (hP : P.Ok F) (q0 : 0 ≤ P.q)
theorem on_inside {i j : ℕ} (h : i ≤ j) (S : F.View → Prop) {v x} (hx : x ∈ u.inside out V j v) :
    ‖on out (fun τ => S (view i (it τ))) x‖ ^ 2
      = if extends' i j S v then ‖x‖ ^ 2 else 0 := by
  have k := (u.inside_iff out).1 hx
  rw [ite_pj]
  exact le_antisymm (pj_mono x fun b ne s => ⟨_, (k b ne).2, s⟩)
    (pj_mono x fun b ne ⟨τ, a, s⟩ => (congrArg S (view_mono h ((k b ne).2.trans a.symm))).mpr s)
theorem on_split {κ : Type} [Fintype κ] (f : F.Tr → κ) (p : F.Tr → Prop) (y : Sp F A) :
    ∑ v, ‖on out p (on out (fun τ => f τ = v) y)‖ ^ 2 = ‖on out p y‖ ^ 2 :=
  fib (fun b => f (tr out b)) (fun _ b => p (tr out b)) y
include hF hP q0
theorem pre_kept (S : F.View → Prop) (φ : Sp F A) {i : ℕ} : ∀ j, i ≤ j → j ≤ F.r →
    (u.pre out P hV j).ex (fun _ x => ‖on out (fun τ => S (view i (it τ))) x‖ ^ 2) φ
      ≤ (u.pre out P hV i).ex (fun _ x => ‖on out (fun τ => S (view i (it τ))) x‖ ^ 2) φ := by
  intro j h
  induction j, h using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j h ih =>
    intro hj
    refine le_trans ?_ (ih (by omega))
    simp only [pre, Prog.ex_bind, Prog.ex_meas, on_split]
    refine Prog.ex_mono _ _ fun a => ?_
    have i1 := (u.pre_inv hF out hV hP q0 φ j (by omega) a).1
    obtain ⟨w, f1, -⟩ := u.fill_facts hF out hV hP q0 hj ((u.pre out P hV j).out a) ((u.pre out P hV j).K a φ)
    refine (Prog.ex_mono (g := fun _ y => if extends' i j S ((u.pre out P hV j).out a).2
      then ‖y‖ ^ 2 else 0) _ _ fun b => (u.on_inside out h S (f1 i1 b)).le).trans ?_
    rw [u.on_inside out h S i1]
    split_ifs
    exacts [w, (Prog.ex_zero _ _).le]
theorem kept (S : F.View → Prop) (φ : Sp F A) {i : ℕ} (hi : i ≤ F.r) :
    (u.extractor out P hV).pr (fun o => S (view i (it o.2))) φ ≤ (u.pre out P hV i).pr (fun s => S s.2) φ := by
  have a : ∀ x : Sp F A, ∑ τ, (if S (view i (it τ)) then ‖on out (· = τ) x‖ ^ 2 else 0)
      = ‖on out (fun τ => S (view i (it τ))) x‖ ^ 2 := fun x => by
    simp only [ite_pj]; exact fib (tr out) (fun τ _ => S (view i (it τ))) x
  simp only [extractor, Prog.pr, Prog.ex_bind, Prog.ex_meas, a]
  refine (u.pre_kept hF out hV hP q0 S φ _ hi le_rfl).trans (Prog.ex_mono _ _ fun k => ?_)
  rw [u.on_inside out le_rfl S (u.pre_inv hF out hV hP q0 φ i hi k).1]
  split_ifs with c d
  · exact le_rfl
  · obtain ⟨τ, x, y⟩ := c; exact absurd (x ▸ y) d
  · positivity
  · exact le_rfl
omit hF hP q0 in
theorem pre_zero (S : F.View → Prop) (φ : Sp F A) : (u.pre out P hV 0).pr (fun s => S s.2) φ
    = ‖on out (fun τ => S (view 0 (it τ))) (u.begin out P V φ)‖ ^ 2 := by
  simp only [pre, Prog.pr, Prog.ex_meas, ite_pj, comp_apply]
  exact fib (fun b => view 0 (it (tr out b))) (fun v _ => S v) _
end Run

end TableFilling
