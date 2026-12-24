import Model.QM.PoolT
import Model.QM.Flat
import Model.PW.PoolTA
/-! The pool with tables, for calls in superposition. -/
namespace Skel.Q
open Skel Skel.Dist Skel.Prog
set_option linter.unusedSectionVars false
variable {J S C K X Y α : Type} [DecidableEq J] [DecidableEq S] [DecidableEq K] [DecidableEq X] {R : Reg X Y} (P : TPool J S C K X) {uY : List Y}

theorem val_le_val (hY : Full uY) (G G' : QP R X Y Bool) (h : ∀ O, pv O ind (G.born O R.v0) ≤ pv O ind (G'.born O R.v0)) :
    val uY [] G ≤ val uY [] G' := by
  obtain ⟨z1, -, -, -, c1⟩ := exists_cov hY G' []
  obtain ⟨zs, hn, hp, m, c⟩ := exists_cov hY G z1
  rw [val_eq hY hn hp G c, val_eq hY hn hp G' (c1.mono m)]
  exact E_mono _ fun O => by rw [ev_start, ev_start]; exact h _
theorem born_fst {Q A β : Type} (O : X → Y) (T : QP R Q A α) (f : α → β) (v : R.V) : (T.map f).born O v = (T.born O v).map f :=
  QP.born_bind_ofProg O T (fun r => Prog.ret (f r)) v
noncomputable def thinQ (c : J → C) (T : QP R (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) : QP R (X ⊕ PQ (J × S) K) (Y ⊕ PA K Y) α :=
  (T.via (P.thin c) (fun _ => []) []).map Prod.fst
theorem realT_born (T : QP R (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) (O : X → Y) (w : R.V) : (realT P T).born O w = P.realGame (T.born O w) :=
  congrArg (Prog.coin _) (funext fun κ => by rw [born_fst, QP.born_via])
theorem idealT_born (T : QP R (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) (O : X → Y) (w : R.V) :
    (idealT P uY T).born O w = P.idealGame uY (T.born O w) := by
  rw [idealT, born_fst, QP.born_via]; rfl
theorem thin_real (c : J → C) (T : QP R (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) (O : X → Y) (w : R.V) :
    (poolReal (P.fix c) (thinQ P c T)).born O w = (P.fix c).realGame (P.thinOf c (T.born O w)) :=
  congrArg (Prog.coin _) (funext fun κ => by rw [born_fst, QP.born_via, thinQ, born_fst, QP.born_via]; rfl)
theorem thin_run (c : J → C) (O : X → Y) (T : QP R (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) (G : (α × Table J C) × Pool.St (J × S) K X Y → Rat) :
    ∀ (m : Table J C) (v : Table (J × S) (List Y)) (w : R.V),
      pv O G (((T.via (P.thin c) (fun _ => []) m).via ((P.fix c).ideal uY) (·.ov) ⟨[], v, []⟩).born O w) =
      pv O G (((T.born O w).via (P.thin c) m).via ((P.fix c).ideal uY) ⟨[], v, []⟩) := by
  induction T with
  | ret x => intro m v w; rfl
  | ask q k ih =>
    intro m v w
    simp only [QP.born, Prog.via, QP.via, prog_via_bind, QP.via_bind, QP.via_ofProg, QP.born_ofProg_bind, pv_bind]
    rw [pv_under, pv_under, U.under_via, U.under_via]
    exact P.ideal_keeps uY O c m v _ q _ fun a v' => ih a.1 a.2 v' w
  | coin d k ih => intro m v w; exact E_congr _ fun b => ih b m v w
  | meas I k ih => intro m v w; exact E_congr _ fun o => ih o m v _
  | qry u k ih =>
    intro m v w
    simp only [QP.via, QP.born, List.append_nil]
    exact ih m v _
theorem thin_ideal (c : J → C) (T : QP R (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) (O : X → Y) (w : R.V) (g : α → Rat) :
    pv O g ((poolIdeal (P.fix c) uY (thinQ P c T)).born O w) = pv O g ((P.fix c).idealGame uY (P.thinOf c (T.born O w))) := by
  have a : (thinQ P c T).via ((P.fix c).ideal uY) (·.ov) {} =
      ((T.via (P.thin c) (fun _ => []) []).via ((P.fix c).ideal uY) (·.ov) ⟨[], [], []⟩).map fun r => (r.1.1, r.2) := QP.via_bind ..
  have b : (P.thinOf c (T.born O w)).via ((P.fix c).ideal uY) {} =
      (((T.born O w).via (P.thin c) []).via ((P.fix c).ideal uY) ⟨[], [], []⟩).map fun r => (r.1.1, r.2) := prog_via_bind ..
  rw [poolIdeal, Pool.idealGame, a, b, born_fst, born_fst]
  simp only [Prog.map, pv_bind]
  exact thin_run P c O T _ [] [] w
theorem ar_tab {f x l m : Rat} : f * (x + l) + (0 + m) = f * x + (f * l + m) := by grind
theorem ar_tab2 {r a x y f l m : Rat} (h1 : r ≤ a) (h2 : a ≤ f * x + (f * l + m)) (h3 : f * x ≤ f * y) : r ≤ f * (y + l) + m := by grind

theorem poolTQ (h : StmtPoolQ) : StmtPoolTQ := by
  intro J S C K X Y _ _ _ _ R P uY ε ε' m e hY ⟨_, hm, hG⟩ he T q a t b0 b1 b2
  have s1 := val_le_val hY (realT P T) (.coin P.tables fun c => poolReal (P.fix c) (thinQ P c T)) fun O => by
    rw [realT_born, pv_under]
    exact Rat.le_trans (P.up O hm _ ind ind_nonneg) (le_of_eq' (E_congr _ fun c =>
      (pv_under O ind _).symm.trans (congrArg (pv O ind) (thin_real P c T O R.v0).symm)))
  have s3 := val_le_val hY (.coin P.tables fun c => poolIdeal (P.fix c) uY (thinQ P c T)) (idealT P uY T) fun O => by
    rw [idealT_born, pv_under O ind (P.idealGame ..)]
    exact Rat.le_trans (le_of_eq' (E_congr _ fun c => by rw [thin_ideal, pv_under])) (P.down uY O hm _ ind ind_nonneg)
  rw [val_coin] at s1 s3
  have s2 := E_mono P.tables fun c => h _ _ _ _ R (P.fix c) uY ε ε' m e hY (hG c) he (thinQ P c T) q a t
    ((QP.Budget.via _ (fun _ _ => budget_zero _) b0 _).map _) ((QP.Budget.via _ (fun s x => (P.thin_bud c s x).1) b1 _).map _)
    ((QP.Budget.via _ (fun s x => (P.thin_bud c s x).2) b2 _).map _) []
  rw [show ((([] : Table X Y).length : Nat) : Rat) = 0 from rfl, Rat.zero_mul] at s2
  simp only [ar_tab] at s2
  rw [E_add, E_mul_left, E_const, show P.tables.mass = 1 from prodF_mass _ (fun _ => hm) _, Rat.one_mul] at s2
  exact ar_tab2 s1 s2 (Rat.mul_le_mul_of_nonneg_left s3 (Rat.pow_nonneg (Rat.add_nonneg zero_le_one' (Rat.le_of_lt he))))

end Skel.Q
