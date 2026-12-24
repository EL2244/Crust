import RobustTables.Proof.Batches.Leaves.SplitBase

/-! # Leaves set late: Commits and leaves along the list of attempts -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores.Wire.Locks (Reads)
open RobustTools (Extra)
open Firm
open scoped ENNReal

section General
variable {I J β γ Q Z : Type} {R : Q → Type} {V : Z → Type}
/-- A family after a list of updates. -/
def fold (k : J → I) (rows : List (J × β)) (f : I → β) : I → β := rows.foldl (fun g x => update g (k x.1) x.2) f
theorem fold_cons (k : J → I) (x : J × β) (rows : List (J × β)) (f : I → β) : fold k (x :: rows) f = fold k rows (update f (k x.1) x.2) := rfl
theorem fold_off {k : J → I} {rows : List (J × β)} {i : I} (h : ∀ x ∈ rows, k x.1 ≠ i) (f : I → β) : fold k rows f i = f i := by
  induction rows generalizing f with
  | nil => rfl
  | cons y rows ih => rw [fold_cons, ih fun x m => h x (.tail _ m), update_of_ne (h y (.head _)).symm]
theorem fold_mem {k : J → I} (inj : Injective k) {rows : List (J × β)} (n : (rows.map (·.1)).Nodup) {x} (m : x ∈ rows) (f : I → β) :
    fold k rows f (k x.1) = x.2 := by
  induction rows generalizing f with
  | nil => cases m
  | cons y rows ih =>
    rw [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.1 m with rfl | m
    · rw [fold_cons, fold_off fun z hz e => n.1 (List.mem_map.2 ⟨z, hz, inj e⟩), update_self]
    · exact ih n.2 m _
theorem curry_fold [DecidableEq I] [DecidableEq J] (j : I) (rows : List (J × β)) (f : I × J → β) : (fun l a => fold (j, ·) rows f (l, a)) =
    update (fun l a => f (l, a)) j (rows.foldl (fun g x => update g x.1 x.2) fun a => f (j, a)) := by
  induction rows generalizing f with
  | nil => exact (update_eq_self j fun l a => f (l, a)).symm
  | cons x rows ih =>
    rw [fold_cons, ih, List.foldl_cons]
    funext l
    by_cases c : l = j
    · subst c
      rw [update_self, update_self]
      congr 1; funext a
      by_cases d : a = x.1
      · subst d; simp only [update_self]
      · simp [update_apply, d]
    · rw [update_of_ne c, update_of_ne c]
      exact funext fun a => by simp [update_apply, c]
theorem leaves_bind {P : β → Prop} {P' : γ → Prop} {x : Prog Q R β} {f : β → Prog Q R γ} (h : Leaves P x) (k : ∀ b, P b → Leaves P' (f b)) : Leaves P' (x >>= f) := by
  induction x with
  | ret a => exact k a h
  | draw l c ih => exact fun b => ih b (h b)
  | ask z c ih => exact fun v => ih v (h v)
theorem leaves_all (x : Prog Q R β) : Leaves (fun _ => True) x := by
  induction x with
  | ret a => trivial
  | draw l c ih => exact ih
  | ask z c ih => exact ih
theorem leaves_via {P : β → Prop} {x : Prog Q R β} (h : Leaves P x) (g : (c : Q) → Prog Z V (R c)) : Leaves P (x.via g) := by
  induction x with
  | ret a => exact h
  | draw l c ih => exact fun b => ih b (h b)
  | ask z c ih => exact leaves_bind (leaves_all (g z)) fun v _ => ih v (h v)
theorem reads_each' {S : Q → Prop} {n : ℕ} {f : Fin n → Prog Q R β} (h : ∀ i, Reads S (f i)) : Reads S (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
end General

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {Q α β γ : Type} {A : Q → Type}
  (H : (c : Q) → World E → PMF (A c × World E)) (key : Key) (m : Mine F) (j : p.Party)
theorem clear_forming (l : List Name) : Clear (Y := Y) (forming key m j l) := by
  unfold forming
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    refine Reads.bind ((clear_claims m a j).bind fun c => Reads.bind ?_ fun _ _ => trivial) fun _ => ih.bind fun _ => trivial
    refine (clear_early (by trivial)).bind fun _ => Reads.bind (reads_each' fun i => ?_) fun _ => trivial
    split_ifs
    exacts [clear_early (by trivial), trivial]
theorem leaves_forming (l : List Name) : Leaves (fun rows => rows.map (·.1) = l) (inner (Y := Y) (forming key m j l)) := by
  refine leaves_via ?_ _
  unfold forming
  induction l with
  | nil => exact rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    refine leaves_bind (P := fun x : Name × Salt × Sent => x.1 = a) (leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ _ => ?_) fun x e =>
      leaves_bind ih fun rows e' => show x.1 :: rows.map (·.1) = a :: l by rw [e, e']
    exact rfl
variable {key m j} {late : Bool}
/-- The host forms the Commits one by one. -/
theorem keeper_forms {c : Name → Ops Y Unit}
    (h : ∀ a e, (c a).serve (keeper Y late) e = e.form (code Y) (fun _ => sample (unif Salt)) (j, a) (key.1.2, m (some (.attempt a)))) (l : List Name) (e : Stock p) :
    (l.forM c).serve (keeper Y late) e = (fun rows => ((), { e with formed := fold (j, ·) rows e.formed })) <$> inner (forming key m j l) := by
  unfold forming inner
  induction l generalizing e with
  | nil => rfl
  | cons a l ih =>
    rw [List.forM, List.mapM_cons, serve_seq, h]
    simp only [Store.form, code, claims, via_bind, via_pure, via_sample, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind, map_pure, ih, fold_cons, bind_pure_comp,
      Functor.map_map, bind_map_left, via_map]
theorem keeper_idle {c : Name → Ops Y Unit} (h : ∀ a e, (c a).serve (keeper Y late) e = pure ((), e)) (l : List Name) (e : Stock p) :
    (l.forM c).serve (keeper Y late) e = pure ((), e) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.forM, serve_seq, h, pure_bind, ih]
variable (j)
/-- The late host draws the leaves. -/
theorem keeper_draws (l : List Name) (e : Stock p) : (l.mapM fun a => (op (.leaf (j, a)) : Ops Y Dig)).serve (keeper Y true) e =
    (fun d : List (Name × Dig) => (d.map (·.2), { e with leaf := fold (j, ·) d e.leaf })) <$> l.mapM fun a => (a, ·) <$> sample (unif Dig) := by
  induction l generalizing e with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, serve_seq, keeper_op]
    simp only [host, if_true, serve_seq, serve_pure, serve_map, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind, map_pure, ih, fold_cons, bind_pure_comp, Functor.map_map,
      bind_map_left, List.map_cons]
theorem absorb_draws (l : List Name) (u) : (l.mapM fun a => (a, ·) <$> sample (unif Dig) : Code Y Q A _).serve (absorb H) u =
    (·, u) <$> l.mapM fun a => (a, ·) <$> sample (unif Dig) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    simp only [serve_seq, serve_pure, serve_map, serve_sample, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind, map_pure, ih, bind_pure_comp, Functor.map_map, bind_map_left]
variable (Y) in
/-- Reads of the table for leaves. -/
def looks : List ((p.Party × Name) × Salt × Sent) → Points p → Flat Y (List Dig × Points p)
  | [], T => pure ([], T)
  | z :: l, T => do let r ← sample (ro (fun _ => unif Dig) z T); (fun u => (r.1 :: u.1, u.2)) <$> looks l r.2
theorem absorb_leaves (rows : List (Name × Salt × Sent)) (w T) :
    (party (rows.mapM fun x => early (.leaf x.1 j x.2.1 x.2.2)) : Code Y Q A (List Dig)).serve (absorb H) (w, T) =
      (fun r => (r.1, w, r.2)) <$> looks Y (rows.map fun x => ((j, x.1), x.2)) T := by
  unfold party
  induction rows generalizing T with
  | nil => rfl
  | cons x rows ih =>
    rw [List.mapM_cons, List.map_cons, looks, via_bind, serve_seq, _root_.map_bind]
    refine congrArg (Prog.draw _) (funext fun r => ?_)
    show Prog.serve _ (Prog.via _ (_ >>= fun l => pure (r.1 :: l))) (w, r.2) = _ <$> _ <$> _
    simp only [via_map, serve_map, ih, Functor.map_map, bind_pure_comp]
theorem keeper_looks (l : List Name) (e : Stock p) : (l.mapM fun a => (op (.leaf (j, a)) : Ops Y Dig)).serve (keeper Y false) e =
    (fun r => (r.1, { e with table := r.2 })) <$> looks Y (l.map fun a => ((j, a), e.formed (j, a))) e.table := by
  induction l generalizing e with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.map_cons, looks, serve_seq, keeper_op, _root_.map_bind]
    refine congrArg (Prog.draw _) (funext fun r => ?_)
    show Prog.serve _ (_ >>= fun l => pure (r.1 :: l)) { e with table := r.2 } = _ <$> _ <$> _
    simp only [serve_map, ih, Functor.map_map, bind_pure_comp]

end RobustTables.Batch.Leaves
