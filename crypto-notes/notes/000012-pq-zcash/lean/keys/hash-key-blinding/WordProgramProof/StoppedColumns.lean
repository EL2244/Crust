import WordProgramProof.RowProofHiding
/-! A run that stops: every column, opened or not, is uniform beside that event. -/
open Finset Classical Polynomial
namespace TowerProofs.SlotPrograms
open PT
section
variable {K Cell α β X : Type}
/-- the last act is a message -/
inductive Ends : PT K Cell α → Prop
  | abort : Ends .abort
  | last {m a} : Ends (.send m (.ret a))
  | send {m k} : Ends k → Ends (.send m k)
  | coin {k} : (∀ y, Ends (k y)) → Ends (.coin k)
theorem Ends.bind {p : PT K Cell β} {f : β → PT K Cell α} (h : ∀ a, Ends (f a)) : Ends (p.bind f) := by
  induction p with
  | ret => exact h _
  | abort => exact .abort
  | send _ _ ih => exact .send ih
  | coin _ ih => exact .coin ih
theorem Ends.chal {π : Cell → Option X} {k : X → PT K Cell α} (h : ∀ c, Ends (k c)) : Ends (chal π k) := .send (.coin fun y => by cases π y; exacts [.abort, h _])
theorem Ends.check {c} {k : PT K Cell α} (h : Ends k) : Ends (check c k) := by unfold PT.check; split; exacts [h, .abort]
theorem Ends.congr {S S'} {p : PT K Cell α} (n : Ends p) {o} (s : ∀ h, h <+: o.1.dropLast → S h = S' h) : ∀ h, play S p h = some o → h <+: o.1.dropLast ∧ play S' p h = some o := by
  induction n with
  | abort => exact nofun
  | last => rintro h ⟨⟩; exact ⟨by simp, rfl⟩
  | send _ ih => exact fun h e => ⟨(List.prefix_append _ _).trans (ih _ e).1, (ih _ e).2⟩
  | coin _ ih => exact fun h e => ⟨(ih _ _ e).1, by rw [play, ← s h (ih _ _ e).1]; exact (ih _ _ e).2⟩
/-- the release less its last message -/
def cut (S : List (List K) → Cell) (p : PT K Cell α) := (play S p []).map fun o => (o.1.dropLast, o.2)
theorem Ends.fx {p : PT K Cell α} (n : Ends p) (S o) : cut S p = some o ↔ cut (fx fun n => S (o.1.take n)) p = some o := by
  simp only [cut, Option.map_eq_some_iff]
  refine ⟨fun ⟨y, e, z⟩ => ⟨y, (n.congr (fun h u => ?_) _ e).2, z⟩, fun ⟨y, e, z⟩ => ⟨y, (n.congr (fun h u => ?_) _ e).2, z⟩⟩ <;> simp only [PT.fx, ← z, ← List.prefix_iff_eq_take.mp u]
theorem pr_sum {A : Type} [Fintype A] (V : A → Option X) (E : A → Prop) {c : ℝ} (h : ∀ o, pr (fun a => V a = some o ∧ E a) = pr (V · = some o) * c) (u : pr E = c) : pr (fun a => V a = none ∧ E a) = pr (V · = none) * c := by
  have k : ∀ E : A → Prop, pr E = pr (fun a => V a = none ∧ E a) + ∑ o ∈ (univ.image V).erase none, pr fun a => V a = o ∧ E a := fun E => by
    unfold pr; rw [← sum_div, ← add_div]; congr 1; norm_cast
    rw [card_eq_sum_card_fiberwise (f := V) (t := insert none ((univ.image V).erase none)) fun a _ => by by_cases V a = none <;> simp [*], sum_insert (notMem_erase _ _)]
    simp only [filter_filter, and_comm]
  rcases isEmpty_or_nonempty A with e | e; · simp [pr]
  have a := k E; have b := k fun _ => True
  rw [sum_congr rfl fun o m => show _ = pr (V · = o) * c by cases o; exact absurd rfl (mem_erase.1 m).1; exact h _, ← sum_mul, u] at a
  rw [show pr (fun _ : A => True) = 1 by simp [pr]] at b; simp only [and_true] at b
  linear_combination c * b - a
end
variable {K Msg Cell Qq S : Type} [Field K]
namespace Fr
variable {F : Fr K Msg Cell} {C : PC K Qq Msg Cell S} {W : ℕ → K}
theorem ends (M : Ms C) : Ends (F.gp M) := .coin fun _ => .send (.chal fun _ => .bind fun _ => .bind fun _ => .send (.chal fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .check (.send (.chal fun _ => .check (.send (.chal fun _ => .last))))))
variable (h : F.HO C) [Fintype K] [CharP K 2] (r : F.P.Holds (wds fun j => bitT F.τ (W j)) F.u) (tn : C.t < C.n)
include h r tn
theorem cut_col (St o x0) (Z : (Fin (F.w + 1) → K) → Prop) : pr (fun ω : F.Om C => cut St (F.gp (F.hon C (F.mask W ω))) = some o ∧ Z fun i => (cmb C.B C.k (F.tb (F.mask W ω) i)).eval (C.pt x0)) =
    pr (fun τ : F.Tp C => cut St (F.gp (F.sim τ)) = some o) * pr Z := by
  simp only [(ends _).fx St o, ← pr_and]
  generalize (fun n => St (o.1.take n)) = cs
  rcases F.runs (C := C) cs with n | ⟨c, q, ln, e⟩
  · simp only [cut, n, Option.map_none, reduceCtorEq, false_and, pr_false fun _ => id]
  simp only [cut, e, put_hon h, Option.map_if, Option.ite_none_right_eq_some, Option.some.injEq]
  have k : ∀ {x1}, (∀ j, C.ps q j ≠ x1) → ∀ Y : F.Tp C × _ → Prop, (∀ ω, let d := F.mask W ω; Z (F.cU C d.D d.r d.lo x0) ↔ Y (F.tape W c (C.seed (cs 0)) q ω, F.cU C d.D d.r d.lo x1)) → pr (fun ω : F.Om C => (F.Gd c (F.w1 W c ω.1.1.1.1.1.1.2) ∧
      ((F.ser (F.hon C (F.mask W ω)) (C.seed (cs 0)) (cw c (F.w1 W c ω.1.1.1.1.1.1.2)) q).dropLast, q) = o) ∧ Z fun i => (cmb C.B C.k (F.tb (F.mask W ω) i)).eval (C.pt x0)) =
      pr fun z => (F.Gd c z.1.1 ∧ ((F.ser (F.sim z.1) (C.seed (cs 0)) (cw c z.1.1) q).dropLast, q) = o) ∧ Y z := fun hx Y y => by
    rw [← (uni h r ln (C.seed (cs 0)) q hx).pr fun x y => y.1.1]
    exact congrArg pr (funext fun ω => propext (and_congr (and_congr_right fun t => (congrArg (fun v => (List.dropLast v, q) = o) (same h r ln _ q ω t.2).1).to_iff)
      ((congrArg Z (funext fun i => by rw [tb_U _ (Nat.le_of_lt_succ i.2)]; rfl)).to_iff.trans (y ω))))
  by_cases hx : ∀ j, C.ps q j ≠ x0; exact k hx (Z ·.2) fun _ => .rfl
  obtain ⟨j, rfl⟩ : ∃ j, C.ps q j = x0 := by simpa using hx
  obtain ⟨x1, y⟩ : ∃ x, ∀ j, C.ps q j ≠ x := by simpa [Function.Surjective] using mt (Fintype.card_le_of_surjective (C.ps q)) (by simpa using tn)
  refine (k y (fun z => Z (z.1.2.2.2.2.1 j)) fun _ => .rfl).trans (.trans ?_ (pr_equiv (Function.Involutive.toPerm (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, Function.update z.1.2.2.2.2.1 j z.2, z.1.2.2.2.2.2), z.1.2.2.2.2.1 j)) fun z => by simp) _))
  simp only [ser, List.dropLast_concat]; rfl
theorem stop_col (St x0) (Z : (Fin (F.w + 1) → K) → Prop) : pr (fun ω : F.Om C => play St (F.gp (F.hon C (F.mask W ω))) [] = none ∧ Z fun i => (cmb C.B C.k (F.tb (F.mask W ω) i)).eval (C.pt x0)) =
    pr (fun ω : F.Om C => play St (F.gp (F.hon C (F.mask W ω))) [] = none) * pr Z := by
  have := pr_sum (fun ω : F.Om C => cut St (F.gp (F.hon C (F.mask W ω)))) _ (fun o => (cut_col h r tn St o x0 Z).trans (congrArg (· * _) (by
    have := cut_col h r tn St o x0 fun _ => True; rw [show pr (fun _ : Fin (F.w + 1) → K => True) = 1 by simp [pr], mul_one] at this; simpa only [and_true] using this.symm))) ((col_unif h _).pr Z)
  simpa only [cut, Option.map_eq_none_iff] using this
end Fr
attribute [local irreducible] instFintypeQ
theorem row_stop {π : FamilyFormats.Par} {s : Sh} {P : Prog} (p : P.ok = true) (o : s.ok P = true) (z : s.hz P = true) (d : 0 < s.d) (x : ℕ → W) {y : ℕ → W} (r : P.Holds y fun n => x (4 + n)) (St) (x0 : Fin (C0 π s x).n) (Z : (Fin (s.w + 1) → Q) → Prop) :
    let F := F0 π s P x; let C := C0 π s x
    pr (fun ω : F.Om C => play St (F.gp (F.hon C (F.mask (sym y) ω))) [] = none ∧ Z fun i => (cmb XP s.K0 (F.tb (F.mask (sym y) ω) i)).eval (om cbQ x0)) =
      pr (fun ω : F.Om C => play St (F.gp (F.hon C (F.mask (sym y) ω))) [] = none) * pr Z :=
  Fr.stop_col (ho p o z x) ((wds_sym y).symm ▸ r) ((Nat.lt_mul_iff_one_lt_right (Sh.el o).1.2.2.2.2.2.2.2.2.1).2 (Nat.one_lt_two_pow d.ne')) St x0 Z
#print axioms row_stop
end TowerProofs.SlotPrograms
