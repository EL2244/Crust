import Model.PW.PoolT
/-! The pool with tables, from the pool under a table that is drawn first. -/
namespace Skel
open Classical Dist Prog U
namespace TPool
set_option linter.unusedSectionVars false
variable {J S C K X Y α : Type} [DecidableEq J] [DecidableEq S] [DecidableEq K] [DecidableEq X] (P : TPool J S C K X) (uY : List Y) (O : X → Y)

theorem again {d : Dist C} (hd : d.mass = 1) (c0 : C) {u : List J} {i : J} (hi : i ∈ u) (G : (J → C) → Rat) :
    (prodF (fun _ => d) (fun _ => c0) u).E G = d.E fun x => (prodF (fun _ => d) (fun _ => c0) u).E fun κ => G (setAt κ i x) := by
  induction u generalizing G with
  | nil => cases hi
  | cons j u ih =>
    simp only [prodF, E_bind, E_map]
    by_cases e : j = i
    · subst e; simp only [setAt_setAt, E_const, hd, Rat.one_mul]
    · have hu : i ∈ u := (List.mem_cons.1 hi).resolve_left fun h => e h.symm
      rw [E_congr d fun x => ih hu fun κ => G (setAt κ j x), E_comm]
      exact E_congr _ fun y => E_congr _ fun x => E_congr _ fun κ => by rw [setAt_comm _ e]
theorem under_list (l : List X) (g : List Y → Rat) : (under O (askList l)).E g = g (l.map O) := by
  induction l generalizing g with
  | nil => exact under_ret ..
  | cons x l ih => rw [askList, under_ask, under_map, ih]; rfl

def back : Y ⊕ PA K Y → Y ⊕ TA C Y
  | .inl y => .inl y
  | .inr (.vals l) => .inr (.vals l)
  | .inr (.key _ l) => .inr (.vals l)
  | .inr (.bit b) => .inr (.bit b)
/-- Tables are read from c, once each. -/
noncomputable def thin (c : J → C) (m : Table J C) : X ⊕ TQ J S K → Prog (X ⊕ PQ (J × S) K) (Y ⊕ PA K Y) ((Y ⊕ TA C Y) × Table J C)
  | .inl x => .ask (.inl x) fun a => .ret (back a, m)
  | .inr (.read j) => if j ∉ P.ix ∨ look m j ≠ none then Prog.fail else .ret (.inr (.tab (c j)), (j, c j) :: m)
  | .inr (.encResp j s) => .ask (.inr (.encResp (j, s))) fun a => .ret (back a, m)
  | .inr (.test j s x) => .ask (.inr (.test (j, s) x)) fun a => .ret (back a, m)
noncomputable def thinOf (c : J → C) (T : Prog (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) : Prog (X ⊕ PQ (J × S) K) (Y ⊕ PA K Y) α :=
  (T.via (P.thin c) []).map Prod.fst
def tables : Dist (J → C) := prodF (fun _ => P.tl) (fun _ => P.c0) P.ix
def filled (m : Table J C) (c : J → C) (j : J) : C := (look m j).getD (c j)
theorem filled_set {m : Table J C} {j : J} (h : look m j = none) (c : J → C) (x : C) : filled m (setAt c j x) = filled ((j, x) :: m) c :=
  funext fun z => by
    by_cases e : z = j
    · subst e; simp only [filled, h, look, if_true, Option.getD_none, Option.getD_some, setAt_self]
    · have e' : ¬ j = z := fun w => e w.symm
      simp only [filled, look, e', if_false, setAt_ne _ _ e]
theorem filled_new (m : Table J C) (j : J) (c : J → C) (x : C) : filled ((j, x) :: m) c j = x := by
  simp only [filled, look, if_true, Option.getD_some]
theorem thin_bud (c : J → C) (m : Table J C) (q) : Budget isOracle (P.thin (Y := Y) c m q) (isAsk q) ∧ Budget isTest (P.thin (Y := Y) c m q) (isTry q) := by
  rcases q with x | j | ⟨j, s⟩ | ⟨j, s, x⟩
  · exact ⟨⟨Nat.le_refl _, fun _ => trivial⟩, Nat.le_refl _, fun _ => trivial⟩
  · simp only [thin]; split
    · exact ⟨budget_fail _ _, budget_fail _ _⟩
    · exact ⟨trivial, trivial⟩
  · exact ⟨⟨Nat.le_refl _, fun _ => trivial⟩, Nat.le_refl _, fun _ => trivial⟩
  · exact ⟨⟨Nat.le_refl _, fun _ => trivial⟩, Nat.le_refl _, fun _ => trivial⟩
theorem mem_fix (c : J → C) {j : J} {s : S} (hj : j ∈ P.ix) (hs : s ∈ P.sx) : (j, s) ∈ (P.fix c).ix :=
  List.mem_flatMap.2 ⟨j, hj, List.mem_map.2 ⟨s, hs, rfl⟩⟩
theorem thin_read {σ : Type} (st : Step σ (X ⊕ PQ (J × S) K) (Y ⊕ PA K Y)) (t : σ) (c : J → C) (m : Table J C) (j : J) (G) :
    ((P.thin c m (.inr (.read j))).run st t).E G =
      if j ∉ P.ix ∨ look m j ≠ none then 0 else G ((.inr (.tab (c j)), (j, c j) :: m), t) := by
  simp only [thin]; split
  · exact E_run_fail ..
  · exact E_pure ..

noncomputable def stR (c : J → C) : Step (J × S → K) (X ⊕ PQ (J × S) K) (Y ⊕ PA K Y) := fun κ q => under O ((P.fix c).real κ q)
section
variable (c : J → C) (m : Table J C) (κ : J × S → K) (G : ((Y ⊕ TA C Y) × Table J C) × (J × S → K) → Rat)
theorem real_ask (x : X) : ((P.thin c m (.inl x)).run (P.stR O c) κ).E G = G ((.inl (O x), m), κ) := by
  simp only [thin, run, E_bind, E_pure, stR, Pool.real, under_ask, under_ret, back]
theorem real_encResp {j s} (h : (j, s) ∈ (P.fix c).ix) : ((P.thin c m (.inr (.encResp j s))).run (P.stR O c) κ).E G =
    G ((.inr (.vals ((P.pts (c j) s (κ (j, s))).map O)), m), κ) := by
  simp only [thin, run, E_bind, E_pure, stR, Pool.real, PQ.at, h, not_true_eq_false, if_false, under_map, under_list, back]; rfl
theorem real_test {j s} (x : K) (h : (j, s) ∈ (P.fix c).ix) : ((P.thin c m (.inr (.test j s x))).run (P.stR O c) κ).E G =
    G ((.inr (.bit (decide (x = κ (j, s)))), m), κ) := by
  simp only [thin, run, E_bind, E_pure, stR, Pool.real, PQ.at, h, not_true_eq_false, if_false, under_ret, back]
end
theorem up_run (hm : P.tl.mass = 1) (κ : J × S → K) (g : α → Rat) (hg : ∀ x, 0 ≤ g x) (T : Prog (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) :
    ∀ m : Table J C, (∀ j, look m j ≠ none → j ∈ P.ix) → (under O (T.via (P.real κ) m)).E (fun r => g r.1) ≤
      P.tables.E fun c => ((T.via (P.thin (filled m c)) m).run (P.stR O (filled m c)) κ).E fun r => g r.1.1 := by
  induction T with
  | ret a =>
    intro m _
    simp only [via, under_ret, run, E_pure]
    rw [E_const, show P.tables.mass = 1 from prodF_mass _ (fun _ => hm) _, Rat.one_mul]; exact Rat.le_refl
  | coin d k ih => intro m h; simp only [via, under_coin, run, E_bind]; rw [E_comm P.tables]; exact E_mono _ fun b => ih b m h
  | ask q k ih =>
    intro m h
    have z : 0 ≤ P.tables.E fun c => (((Prog.ask q k).via (P.thin (filled m c)) m).run (P.stR O (filled m c)) κ).E fun r => g r.1.1 :=
      E_nonneg _ fun _ => E_nonneg _ fun _ => hg _
    simp only [via, under_bind, E_run_bind] at z ⊢
    rcases q with x | j | ⟨j, s⟩ | ⟨j, s, x⟩
    · simp only [real_ask, real, under_ask, under_ret]; exact ih _ m h
    · simp only [real]; split
      · rw [under_fail]; exact z
      · next c =>
        have c1 : j ∈ P.ix := byContradiction fun w => c (.inl w)
        have c2 : look m j = none := byContradiction fun w => c (.inr w)
        rw [tables, again hm _ c1, under_coin]
        refine E_mono _ fun x => ?_
        rw [under_ret]
        refine Rat.le_trans (ih _ ((j, x) :: m) fun i hi => ?_) (le_of_eq' (E_congr _ fun e => ?_))
        · simp only [look] at hi; split at hi
          · next w => exact w ▸ c1
          · exact h i hi
        · rw [filled_set c2, thin_read, if_neg c, filled_new]
    · simp only [real]; split
      · next t e =>
        split
        · rw [under_fail]; exact z
        · next c =>
          have w := fun c' => P.mem_fix c' (h j (by rw [e]; exact nofun)) (byContradiction c : s ∈ P.sx)
          rw [under_map, under_list]
          refine Rat.le_trans (ih _ m h) (le_of_eq' (E_congr _ fun c' => ?_))
          rw [real_encResp _ _ _ _ _ _ (w _), show filled m c' j = t by simp only [filled, e, Option.getD_some]]
      · rw [under_fail]; exact z
    · simp only [real]; split
      · rw [under_fail]; exact z
      · next c =>
        have w := fun c' => P.mem_fix c' (h j fun e => c (.inl e)) (byContradiction fun e => c (.inr e) : s ∈ P.sx)
        rw [under_ret]
        exact Rat.le_trans (ih _ m h) (le_of_eq' (E_congr _ fun c' => by rw [real_test _ _ _ _ _ _ _ (w _)]))
theorem up (hm : P.tl.mass = 1) (T : Prog (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) (g : α → Rat) (hg : ∀ x, 0 ≤ g x) :
    (under O (P.realGame T)).E g ≤ P.tables.E fun c => (under O ((P.fix c).realGame (P.thinOf c T))).E g := by
  have e : ∀ c, (under O ((P.fix c).realGame (P.thinOf c T))).E g =
      P.keys.E fun κ => ((T.via (P.thin c) []).run (P.stR O c) κ).E fun r => g r.1.1 := fun c => by
    rw [Pool.realGame, under_coin]
    exact E_congr _ fun κ => by rw [under_map, under_via, thinOf, E_run_map]; rfl
  rw [E_congr _ e, E_comm P.tables, realGame, under_coin]
  exact E_mono _ fun κ => by rw [under_map]; exact P.up_run O hm κ g hg T [] fun _ h => absurd rfl h

noncomputable def stI (c : J → C) : Step (Pool.St (J × S) K X Y) (X ⊕ PQ (J × S) K) (Y ⊕ PA K Y) :=
  fun s q => under O ((P.fix c).ideal uY s q)
section
variable (c : J → C) (m : Table J C) (v : Table (J × S) (List Y)) (G : ((Y ⊕ TA C Y) × Table J C) × Pool.St (J × S) K X Y → Rat)
theorem ideal_ask (x : X) : ((P.thin c m (.inl x)).run (P.stI uY O c) ⟨[], v, []⟩).E G = G ((.inl (O x), m), ⟨[], v, []⟩) := by
  simp only [thin, run, E_bind, E_pure, stI, Pool.ideal, look, under_ask, under_ret, back]
theorem ideal_encResp (j s) : ((P.thin c m (.inr (.encResp j s))).run (P.stI uY O c) ⟨[], v, []⟩).E G = if (j, s) ∈ (P.fix fun _ => P.c0).ix then
    (under O (P.ideal uY v (.inr (.encResp j s)))).E fun r => G ((r.1, m), ⟨[], r.2, []⟩) else 0 := by
  split
  · next h =>
    have h : (j, s) ∈ (P.fix c).ix := h
    simp only [thin, run, E_bind, E_pure, stI, Pool.ideal, PQ.at, h, not_true_eq_false, if_false, under_coin, under_ret, back, ideal, Pool.valsAt]
    cases look v (j, s) with
    | some l => simp only [E_pure, under_ret]
    | none => simp only [E_map, under_coin, under_ret]; rfl
  · next h =>
    have h : (j, s) ∉ (P.fix c).ix := h
    simp only [thin, run, E_bind, stI, Pool.ideal, PQ.at, h, not_false_eq_true, if_true, under_fail]
theorem ideal_test (j s x) : ((P.thin c m (.inr (.test j s x))).run (P.stI uY O c) ⟨[], v, []⟩).E G =
    if (j, s) ∈ (P.fix fun _ => P.c0).ix then G ((.inr (.bit false), m), ⟨[], v, []⟩) else 0 := by
  split
  · next h =>
    have h : (j, s) ∈ (P.fix c).ix := h
    simp only [thin, run, E_bind, E_pure, stI, Pool.ideal, PQ.at, h, not_true_eq_false, if_false, under_ret, back, look, reduceCtorEq,
      decide_false]
  · next h =>
    have h : (j, s) ∉ (P.fix c).ix := h
    simp only [thin, run, E_bind, stI, Pool.ideal, PQ.at, h, not_false_eq_true, if_true, under_fail]
/-- No point is written and no key opens. -/
theorem ideal_keeps (q) (G') (h : ∀ a v', G (a, ⟨[], v', []⟩) = G' (a, ⟨[], v', []⟩)) :
    ((P.thin c m q).run (P.stI uY O c) ⟨[], v, []⟩).E G = ((P.thin c m q).run (P.stI uY O c) ⟨[], v, []⟩).E G' := by
  rcases q with x | j | ⟨j, s⟩ | ⟨j, s, x⟩ <;> simp only [ideal_ask, thin_read, ideal_encResp, ideal_test, h]
end
theorem down_run (hm : P.tl.mass = 1) (g : α → Rat) (hg : ∀ x, 0 ≤ g x) (T : Prog (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) :
    ∀ (m : Table J C) (v : Table (J × S) (List Y)),
      P.tables.E (fun c => ((T.via (P.thin (filled m c)) m).run (P.stI uY O (filled m c)) ⟨[], v, []⟩).E fun r => g r.1.1) ≤
      (under O (T.via (P.ideal uY) v)).E fun r => g r.1 := by
  induction T with
  | ret a => intro m v; simp only [via, under_ret, run, E_pure]; exact E_le_const _ (hg a) fun _ _ => Rat.le_refl
  | coin d k ih => intro m v; simp only [via, under_coin, run, E_bind]; rw [E_comm P.tables]; exact E_mono _ fun b => ih b m v
  | ask q k ih =>
    intro m v
    have z : 0 ≤ (under O ((Prog.ask q k).via (P.ideal uY) v)).E fun r => g r.1 := E_nonneg _ fun _ => hg _
    simp only [via, under_bind, E_run_bind] at z ⊢
    rcases q with x | j | ⟨j, s⟩ | ⟨j, s, x⟩
    · simp only [ideal_ask, ideal, under_ask, under_ret]; exact ih _ m v
    · by_cases c : j ∉ P.ix ∨ look m j ≠ none
      · exact E_le_const _ z fun _ _ => by rw [thin_read, if_pos c]; exact z
      · have c1 : j ∈ P.ix := byContradiction fun w => c (.inl w)
        have c2 : look m j = none := byContradiction fun w => c (.inr w)
        rw [tables, again hm _ c1]
        simp only [ideal, under_coin, under_ret]
        refine E_mono _ fun x => Rat.le_trans (le_of_eq' (E_congr _ fun e => ?_)) (ih (.inr (.tab x)) ((j, x) :: m) v)
        rw [filled_set c2, thin_read, if_neg c, filled_new]
    · by_cases c : (j, s) ∈ (P.fix fun _ => P.c0).ix
      · simp only [ideal_encResp, if_pos c]
        rw [E_comm P.tables]
        exact E_mono _ fun r => ih r.1 m r.2
      · exact E_le_const _ z fun _ _ => by rw [ideal_encResp, if_neg c]; exact z
    · by_cases c : (j, s) ∈ (P.fix fun _ => P.c0).ix
      · simp only [ideal_test, if_pos c, ideal, under_ret]; exact ih _ m v
      · exact E_le_const _ z fun _ _ => by rw [ideal_test, if_neg c]; exact z
theorem down (hm : P.tl.mass = 1) (T : Prog (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) (g : α → Rat) (hg : ∀ x, 0 ≤ g x) :
    P.tables.E (fun c => (under O ((P.fix c).idealGame uY (P.thinOf c T))).E g) ≤ (under O (P.idealGame uY T)).E g := by
  have e : ∀ c, (under O ((P.fix c).idealGame uY (P.thinOf c T))).E g =
      ((T.via (P.thin c) []).run (P.stI uY O c) ⟨[], [], []⟩).E fun r => g r.1.1 := fun c => by
    rw [Pool.idealGame, under_map, under_via, thinOf, E_run_map]; rfl
  rw [E_congr _ e, idealGame, under_map]
  exact P.down_run uY O hm g hg T [] []
end TPool

theorem poolT (h : StmtPool) : StmtPoolT := by
  intro J S C K X Y α _ _ _ _ P uY e e' m hn ha hX hY ⟨_, hm, hG⟩ T a t b1 b2 g hg
  have ne : uY ≠ [] := hY.elim fun y => List.ne_nil_of_mem (ha y)
  have s1 := lazy_le_of_under ne (P.realGame T) (.coin P.tables fun c => (P.fix c).realGame (P.thinOf c T)) [] g g fun O _ => by
    rw [under_coin]; exact P.up O hm T g fun x => (hg x).1
  have s3 := lazy_le_of_under ne (.coin P.tables fun c => (P.fix c).idealGame uY (P.thinOf c T)) (P.idealGame uY T) [] g g fun O _ => by
    rw [under_coin]; exact P.down uY O hm T g fun x => (hg x).1
  simp only [run, E_bind] at s1 s3
  have s2 := E_mono P.tables fun c => h _ _ _ _ _ (P.fix c) uY e e' m hn ha hX hY (hG c) (P.thinOf c T) a t
    ((Budget.via (fun s q => (P.thin_bud c s q).1) b1 _).bind (m := 0) fun _ => trivial)
    ((Budget.via (fun s q => (P.thin_bud c s q).2) b2 _).bind (m := 0) fun _ => trivial) [] g hg
  rw [E_add, E_const, show P.tables.mass = 1 from prodF_mass _ (fun _ => hm) _, Rat.one_mul] at s2
  exact Rat.le_trans s1 (Rat.le_trans s2 (Rat.add_le_add_right.2 s3))

end Skel
