import Lang.RNames
import Lang.NamesProg
/-! The trees use only the names that the head, the tables and the called procedures give. -/
namespace Threshold.Lang.Rust

section
variable (nv na : Nat)
def inE : Expr → Bool
  | .lit _ => true
  | .var x => Nat.blt x nv
  | .len a => Nat.blt a na
  | .get a i => Nat.blt a na && inE i
  | .tab _ e | .low _ e | .fit _ e => inE e
  | .bin _ _ a b => inE a && inE b
  | .sel c a b => inE c && inE a && inE b
def inY (y : Slice) : Bool := Nat.blt y.a na && inE nv na y.off && inE nv na y.len
def inS : Stmt → Bool
  | .skip | .stop => true
  | .seq a b => inS a && inS b
  | .set x e | .reveal x e => Nat.blt x nv && inE nv na e
  | .put a i e => Nat.blt a na && inE nv na i && inE nv na e
  | .ite c a b => inE nv na c && inS a && inS b
  | .for i lo hi b => Nat.blt i nv && inE nv na lo && inE nv na hi && inS b
  | .call _ _ _ x args arrs => x.all (Nat.blt · nv) && args.all (inE nv na) && arrs.all (inY nv na)
  | .xof _ y ys => inY nv na y && ys.all (inY nv na)
  | .reveals y z | .reply y z => inY nv na y && inY nv na z
  | .commit y z b => inY nv na y && inY nv na z && Nat.blt b na
end

inductive Ok (h : Head) (T : List Table) (C : List Proc) : String × Key → Prop
  | var {x} : x < h.vars.length → Ok h T C (name (h.var x).name, .var x)
  | arr {a} : a < (h.params ++ h.locals).length → Ok h T C (name (h.arr a).name, .arr a)
  | tab {t} : t ∈ T → Ok h T C (tableName t, .tab (.of t.w) t.data)
  | fn {q} : q ∈ C → Ok h T C (name q.head.name, .fn (sig q.head q.body) (bodyOf q false) (result q.head q.res))
  | help {f} : f ∈ helpers → Ok h T C (f.name, .help f.ret (f.ps.map (·.2)) f.body)
variable {h : Head} {T : List Table} {C : List Proc}
def All (h : Head) (T : List Table) (C : List Proc) (l : Ids) : Prop := ∀ u ∈ l, Ok h T C u
theorem All.nil : All h T C [] := nofun
theorem all_cons {u : String × Key} {l : Ids} : All h T C (u :: l) ↔ Ok h T C u ∧ All h T C l := List.forall_mem_cons
theorem all_append {l m : Ids} : All h T C (l ++ m) ↔ All h T C l ∧ All h T C m := List.forall_mem_append
theorem widen_ids (v w : W) (e : E) : (widen v w e).ids = e.ids := by unfold widen; split <;> simp [E.ids]
theorem index_ids (i : Expr) (e : E) : (index i e).ids = e.ids := by unfold index; split <;> simp [E.ids]
theorem app_ids (f : Fn) (l : List E) : (f.app l).ids = (f.name, .help f.ret (f.ps.map (·.2)) f.body) :: E.idsAll l := by simp [Fn.app, E.ids]
theorem of_width {w : W} {f : Fn} (m : f ∈ [compare .lt w, compare .le w, compare .eq w, compare .ne w, select w, mulhi w, fit w]) : f ∈ helpers :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨w, by cases w <;> simp, m⟩))
theorem cmp_mem {o : Op} (w : W) (c : o.isCmp = true) : compare o w ∈ helpers := by
  cases o <;> first | exact Bool.noConfusion c | exact of_width (w := w) (by simp)

theorem toR_ids : ∀ (e : Expr) (w : W) (ty : Bool), inE h.vars.length (h.params ++ h.locals).length e = true → (∀ t ∈ e.tables, t ∈ T) → All h T C (toR h w ty e).ids := by
  intro e
  induction e with
  | lit n => intro w ty _ _; exact All.nil
  | var x => intro w ty i _; rw [toR, widen_ids]; exact all_cons.2 ⟨.var (Nat.blt_eq.mp i), All.nil⟩
  | len a =>
    intro w ty i _; rw [toR]; split
    · exact All.nil
    · exact all_cons.2 ⟨.arr (Nat.blt_eq.mp i), All.nil⟩
  | get a e ih =>
    intro w ty i t; simp only [inE, Bool.and_eq_true] at i
    rw [toR, widen_ids, E.ids, index_ids]; exact all_cons.2 ⟨.arr (Nat.blt_eq.mp i.1), ih _ _ i.2 t⟩
  | tab t' e ih =>
    intro w ty i t
    rw [toR, widen_ids, E.ids, index_ids]
    exact all_cons.2 ⟨.tab (t _ List.mem_cons_self), ih _ _ i fun x hx => t x (List.mem_cons_of_mem _ hx)⟩
  | sel c a b ihc iha ihb =>
    intro w ty i t; simp only [inE, Bool.and_eq_true] at i; simp only [Expr.tables, List.forall_mem_append] at t
    simp only [toR, app_ids, E.idsAll, all_cons, all_append]
    exact ⟨.help (of_width (w := w) (by simp)), ihc _ _ i.1.1 t.1.1, iha _ _ i.1.2 t.1.2, ihb _ _ i.2 t.2, All.nil⟩
  | low v e ih => intro w ty i t; rw [toR, widen_ids]; split <;> exact ih _ _ i t
  | fit v e ih =>
    intro w ty i t; rw [toR, widen_ids]; split
    · exact ih _ _ i t
    · simp only [app_ids, E.idsAll, all_cons, all_append]; exact ⟨.help (of_width (w := v) (by simp)), ih _ _ i t, All.nil⟩
  | bin op v a b iha ihb =>
    intro w ty i t; simp only [inE, Bool.and_eq_true] at i; simp only [Expr.tables, List.forall_mem_append] at t
    have A := fun w ty => iha w ty i.1 t.1
    have B := fun w ty => ihb w ty i.2 t.2
    rw [toR]; split
    · next c => simp only [widen_ids, app_ids, E.idsAll, all_cons, all_append]; exact ⟨.help (cmp_mem v c), A _ _, B _ _, All.nil⟩
    · rw [widen_ids]; split
      · simp only [app_ids, E.idsAll, all_cons, all_append]; exact ⟨.help (of_width (w := v) (by simp)), A _ _, B _ _, All.nil⟩
      · split
        · exact A _ _
        · split
          · exact B _ _
          · rw [E.ids, all_append]; refine ⟨A _ _, ?_⟩; split <;> exact B _ _
theorem truth_ids : ∀ (e : Expr) {x : E}, inE h.vars.length (h.params ++ h.locals).length e = true → (∀ t ∈ e.tables, t ∈ T) → truth h e = some x → All h T C x.ids := by
  intro e
  induction e with
  | bin op v a b iha ihb =>
    intro x i t e; simp only [inE, Bool.and_eq_true] at i; simp only [Expr.tables, List.forall_mem_append] at t
    rw [truth] at e; split at e
    · cases e; exact all_append.2 ⟨toR_ids _ _ _ i.1 t.1, toR_ids _ _ _ i.2 t.2⟩
    · split at e
      · next p q => split at e <;> cases e; exact all_append.2 ⟨iha i.1 t.1 p, ihb i.2 t.2 q⟩
      · next p _ => split at e <;> cases e; rw [E.ids]; exact iha i.1 t.1 p
      · cases e
  | _ => intro x _ _ e; cases e
theorem cond_ids {e : Expr} (i : inE h.vars.length (h.params ++ h.locals).length e = true) (t : ∀ t ∈ e.tables, t ∈ T) : All h T C (cond h e).ids := by
  unfold cond
  cases k : truth h e with
  | some x => exact truth_ids e i t k
  | none => exact all_append.2 ⟨toR_ids _ _ _ i t, All.nil⟩
theorem update_ids {e : Expr} (w : W) (s : Expr → Expr → Bool) (i : inE h.vars.length (h.params ++ h.locals).length e = true) (t : ∀ t ∈ e.tables, t ∈ T) :
    All h T C (update h w s e).2.ids := by
  unfold update; split
  · split
    · simp only [inE, Bool.and_eq_true] at i; simp only [Expr.tables, List.forall_mem_append] at t; exact toR_ids _ _ _ i.2 t.2
    · exact toR_ids _ _ _ i t
  · exact toR_ids _ _ _ i t
end Threshold.Lang.Rust
