import Oracle.Under
import Oracle.RouteDef
import Oracle.GenBase
/-! Points that are fixed in advance, points under other names, and lists of points on fresh and on known tables. -/
namespace Threshold.Orc
open Skel Skel.Prog Skel.Dist
open Vecs (askAll)
variable {X X' A Q B G α β τ : Type}

theorem tr_inl {f : X → A ⊕ X'} {x : X} {y : A} (h : f x = .inl y) (k : A → Prog X A α) : tr f (.ask x k) = tr f (k y) := by
  simp only [tr, LazyTools.subst, pass, h, Sum.elim_inl, Prog.bind]
theorem tr_inr {f : X → A ⊕ X'} {x : X} {x' : X'} (h : f x = .inr x') (k : A → Prog X A α) :
    tr f (.ask x k) = .ask x' fun y => tr f (k y) := by simp only [tr, LazyTools.subst, pass, h, Sum.elim_inr, Prog.bind]
theorem tr_askAll_inl {f : X → A ⊕ X'} {F : X → A} (l : List X) (h : ∀ x ∈ l, f x = .inl (F x)) :
    tr f (askAll l) = .ret (l.map F) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [askAll, tr_inl (h a (by simp)), tr, LazyTools.subst_map]
    have := ih fun x hx => h x (by simp [hx])
    rw [tr] at this; rw [this]; rfl
theorem under_tr (O : X' → A) (f : X → A ⊕ X') (T : Prog X A α) (g : α → Rat) :
    (under O (tr f T)).E g = (under (fun x => (f x).elim id O) T).E g := by
  exact LazyTools.under_subst (fun x => by unfold pass; cases f x <;> rfl) T g
theorem gives_tr {O : X' → A} {f : X → A ⊕ X'} {T : Prog X A α} {a : α} :
    Gives O (tr f T) a ↔ Gives (fun x => (f x).elim id O) T a := by
  exact LazyTools.gives_subst fun x => by unfold pass; cases f x <;> rfl
theorem budget_tr {c : X → Nat} {c' : X' → Nat} {f : X → A ⊕ X'} (h : ∀ x x', f x = .inr x' → c' x' ≤ c x) {T : Prog X A α}
    {n : Nat} (hT : Budget c T n) : Budget c' (tr f T) n := by
  refine LazyTools.budget_subst (fun x => ?_) hT
  unfold pass
  cases e : f x with
  | inl y => trivial
  | inr x' => exact ⟨h x x' e, fun _ => trivial⟩

variable [DecidableEq X] [DecidableEq X'] {uY : List A}
/-- Entries of the first table are answered by f; the other points have distinct new names. -/
theorem run_tr (f : X → A ⊕ X') (hi : ∀ x x' z, f x = .inr z → f x' = .inr z → x = x') (T : Prog X A α) (τ : Table X A)
    (τ' : Table X' A) (h : ∀ x, look τ x = (f x).elim some (look τ')) (g : α → Rat) :
    (T.run (lazy uY) τ).E (fun r => g r.1) = ((tr f T).run (lazy uY) τ').E fun r => g r.1 := by
  induction T generalizing τ τ' with
  | ret a => simp [tr, LazyTools.subst, run]
  | coin d k ih => simp only [tr, LazyTools.subst, run, E_bind]; exact E_congr _ fun b => ih b τ τ' h
  | ask x k ih =>
    have hx := h x
    cases e : f x with
    | inl y =>
      rw [e] at hx
      rw [tr_inl e, ← ih y τ τ' h]
      simp only [run, E_bind]; rw [E_lazy_some hx]
    | inr x' =>
      rw [e] at hx
      rw [tr_inr e]
      simp only [run, E_bind]
      cases e' : look τ' x' with
      | some y => rw [E_lazy_some (hx.trans e'), E_lazy_some e']; exact ih y τ τ' h
      | none =>
        rw [E_lazy_none (hx.trans e'), E_lazy_none e']
        refine E_congr _ fun y => ih y _ _ fun z => ?_
        by_cases c : x = z
        · subst c; simp [look, e]
        · have := h z
          cases ez : f z with
          | inl w => rw [ez] at this; simp only [look, c, if_false, Sum.elim_inl]; exact this
          | inr w =>
            rw [ez] at this
            have : x' ≠ w := fun a => c (hi x z w (a ▸ e) ez)
            simp only [look, c, this, if_false, Sum.elim_inr]; assumption
theorem askAll_fresh (l : List X) (hn : l.Nodup) (τ : Table X A) (h : ∀ x ∈ l, look τ x = none) (g : List A × Table X A → Rat) :
    ((askAll l).run (lazy uY) τ).E g = (iid (unif uY) l.length).E fun ys => g (ys, (l.zip ys).reverse ++ τ) := by
  induction l generalizing τ g with
  | nil => simp [askAll, run, iid]
  | cons a l ih =>
    have hn' := List.nodup_cons.1 hn
    simp only [askAll, run, E_bind, E_run_map, List.length_cons, iid, E_map]
    rw [E_lazy_none (h a (by simp))]
    refine E_congr _ fun y => ?_
    rw [ih hn'.2 _ fun x hx => by
      have : a ≠ x := fun e => hn'.1 (e ▸ hx)
      simp only [look, this, if_false]; exact h x (by simp [hx])]
    simp
theorem askAll_known (l : List X) (ys : List A) (τ : Table X A) (h : l.map (look τ) = ys.map some) (g : List A × Table X A → Rat) :
    ((askAll l).run (lazy uY) τ).E g = g (ys, τ) := by
  induction l generalizing ys g with
  | nil => cases ys with
    | nil => simp [askAll, run]
    | cons y ys => cases h
  | cons a l ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [askAll, run, E_bind, E_run_map]
      rw [E_lazy_some h.1]; exact ih ys h.2 _
theorem look_zip_of_not_mem {l : List X} {x : X} (h : x ∉ l) (ys : List A) (τ : Table X A) :
    look (l.zip ys ++ τ) x = look τ x ∧ look ((l.zip ys).reverse ++ τ) x = look τ x := by
  have key : ∀ u : Table X A, (∀ e ∈ u, e ∈ l.zip ys) → look (u ++ τ) x = look τ x := fun u hu => by
    rw [look_append]
    cases e : look u x with
    | none => rfl
    | some y =>
      obtain ⟨p, hp, rfl⟩ := look_ne_none (τ := u) (x := x) (by rw [e]; simp)
      exact absurd (List.of_mem_zip (hu p hp)).1 h
  exact ⟨key _ fun _ h => h, key _ fun _ h => List.mem_reverse.1 h⟩
theorem look_zip (l : List X) (hn : l.Nodup) (ys : List A) (hl : ys.length = l.length) (τ : Table X A) :
    l.map (look (l.zip ys ++ τ)) = ys.map some ∧ l.map (look ((l.zip ys).reverse ++ τ)) = ys.map some := by
  induction l generalizing ys τ with
  | nil => cases ys with
    | nil => exact ⟨rfl, rfl⟩
    | cons y ys => cases hl
  | cons a l ih =>
    cases ys with
    | nil => cases hl
    | cons y ys =>
      have hn' := List.nodup_cons.1 hn
      have hl' : ys.length = l.length := by simpa using hl
      simp only [List.zip_cons_cons, List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc, List.nil_append,
        List.cons.injEq]
      refine ⟨⟨by simp [look], ?_⟩, ?_, (ih hn'.2 ys hl' _).2⟩
      · rw [← (ih hn'.2 ys hl' τ).1]
        exact List.map_congr_left fun x hx => by
          have : a ≠ x := fun e => hn'.1 (e ▸ hx)
          simp only [look, this, if_false]
      · rw [(look_zip_of_not_mem hn'.1 ys _).2]; simp [look]
/-- Fresh points can be drawn before the run. -/
theorem fill_fresh (hY : uY ≠ []) (l : List X) (hn : l.Nodup) (T : Prog X A α) (τ : Table X A) (h : ∀ x ∈ l, look τ x = none)
    (g : α → Rat) : (T.run (lazy uY) τ).E (fun r => g r.1) =
      (iid (unif uY) l.length).E fun ys => (T.run (lazy uY) (l.zip ys ++ τ)).E fun r => g r.1 := by
  induction l generalizing τ with
  | nil => simp [iid]
  | cons a l ih =>
    have hn' := List.nodup_cons.1 hn
    rw [run_lazy_presample hY T τ a, E_lazy_none (h a (by simp))]
    simp only [List.length_cons, iid, E_bind, E_map]
    refine E_congr _ fun y => ?_
    rw [ih hn'.2 _ fun x hx => by
      have : a ≠ x := fun e => hn'.1 (e ▸ hx)
      simp only [look, this, if_false]; exact h x (by simp [hx])]
    refine E_congr _ fun ys => run_lazy_congr _ _ _ _ (fun z => ?_) _
    simp only [List.zip_cons_cons, List.cons_append, look]
    split
    · next e => subst e; rw [(look_zip_of_not_mem hn'.1 ys _).1]; simp [look]
    · next e => rw [look_append, look_append]; simp only [look, e, if_false]
/-- The same for groups of points. -/
theorem fill_groups [DecidableEq G] (hY : uY ≠ []) (P : G → List X) (gs : List G) (hg : gs.Nodup) (hn : (gs.flatMap P).Nodup)
    (T : Prog X A α) (τ : Table X A) (h : ∀ x ∈ gs.flatMap P, look τ x = none) (g : α → Rat) :
    (T.run (lazy uY) τ).E (fun r => g r.1) = (prodF (fun c => iid (unif uY) (P c).length) (fun _ => []) gs).E fun F =>
      (T.run (lazy uY) (gs.flatMap (fun c => (P c).zip (F c)) ++ τ)).E fun r => g r.1 := by
  induction gs generalizing τ with
  | nil => simp [prodF]
  | cons c gs ih =>
    have hg' := List.nodup_cons.1 hg
    rw [List.flatMap_cons] at hn h
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hn
    rw [fill_fresh hY (P c) n1 T τ fun x hx => h x (List.mem_append_left _ hx)]
    simp only [prodF, E_bind, E_map]
    refine E_congr _ fun ys => ?_
    rw [ih hg'.2 n2 _ fun x hx => by
      rw [(look_zip_of_not_mem (fun a => n3 x a x hx rfl) ys τ).1]; exact h x (List.mem_append_right _ hx)]
    refine E_congr _ fun F => run_lazy_congr _ _ _ _ (fun z => ?_) _
    have e : gs.flatMap (fun d => (P d).zip (setAt F c ys d)) = gs.flatMap fun d => (P d).zip (F d) := by
      rw [List.flatMap_def, List.flatMap_def]
      exact congrArg _ (List.map_congr_left fun d hd => by rw [setAt_ne (j := c) (j' := d) _ _ fun a => hg'.1 (a ▸ hd)])
    rw [List.flatMap_cons, setAt_self, e, List.append_assoc]
    by_cases hz : z ∈ P c
    · have : look (gs.flatMap fun d => (P d).zip (F d)) z = none := by
        refine Classical.byContradiction fun a => ?_
        obtain ⟨p, hp, rfl⟩ := look_ne_none a
        obtain ⟨d, hd, hp⟩ := List.mem_flatMap.1 hp
        exact n3 _ hz _ (List.mem_flatMap.2 ⟨d, hd, (List.of_mem_zip hp).1⟩) rfl
      simp only [look_append, this, Option.none_or]
    · rw [(look_zip_of_not_mem hz ys _).1, look_append, (look_zip_of_not_mem hz ys _).1, look_append]
end Threshold.Orc
