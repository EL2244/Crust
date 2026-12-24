import Model.QM.PoolA
namespace Skel.Q.Pl
open Skel Skel.Dist Skel.Prog Classical
set_option linter.unusedSectionVars false
variable {I K X Y α : Type} [DecidableEq I] [DecidableEq K] [DecidableEq X] {P : Pool I K X} {uY : List Y} {R : Reg X Y}

theorem fm_congr {A B : Type} {l : List A} {f g : A → List B} (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
theorem resample_list (hY : Full uY) (y0 : Y) {zs : List X} (hn : zs.Nodup) (l : List X) (hl : ∀ x ∈ l, x ∈ zs) (F : (X → Y) → Rat) :
    (tabs uY y0 zs).E F = (tabs uY y0 zs).E fun h => (iid (unif uY) l.length).E fun ys => F (over (l.zip ys) h) := by
  induction l generalizing F with
  | nil => simp only [List.length_nil, iid, E_pure]; rfl
  | cons x l ih =>
    rw [tabs_resample hY y0 hn (hl x List.mem_cons_self), ih fun z hz => hl z (List.mem_cons_of_mem _ hz)]
    refine E_congr _ fun h => ?_
    simp only [List.length_cons, iid, E_bind, E_map, List.zip_cons_cons, over_cons]
    exact E_comm _ _ _
theorem resample_all (hY : Full uY) (y0 : Y) {zs : List X} (hn : zs.Nodup) (κ : I → K) (hlen : ∀ i k, (P.pts i k).length = P.len i)
    (u : List I) (hu : u.Nodup) (hl : ∀ i ∈ u, ∀ x ∈ P.pts i (κ i), x ∈ zs) (F : (X → Y) → Rat) :
    (tabs uY y0 zs).E F = (tabs uY y0 zs).E fun h => (prodF (fun i => iid (unif uY) (P.len i)) (fun _ => []) u).E fun ys =>
      F (over (u.flatMap fun i => (P.pts i (κ i)).zip (ys i)) h) := by
  induction u generalizing F with
  | nil => simp only [prodF, E_pure]; rfl
  | cons j u ih =>
    have hj := List.nodup_cons.1 hu
    rw [resample_list hY y0 hn (P.pts j (κ j)) (hl j List.mem_cons_self), hlen,
      ih hj.2 (fun i hi => hl i (List.mem_cons_of_mem _ hi)) fun h => (iid (unif uY) (P.len j)).E fun ys => F (over ((P.pts j (κ j)).zip ys) h)]
    refine E_congr _ fun h => ?_
    simp only [prodF, E_bind, E_map, List.flatMap_cons, over_append, setAt_self]
    rw [E_comm]
    refine E_congr _ fun x => E_congr _ fun e => ?_
    rw [fm_congr (l := u) (f := fun i => (P.pts i (κ i)).zip (setAt e j x i)) (g := fun i => (P.pts i (κ i)).zip (e i))
      fun i hi => by rw [setAt_ne e x (fun (c : i = j) => hj.1 (c ▸ hi))]]

/-- A table with one value for each of its points. -/
def Fn (Z : Table X Y) : Prop := ∀ x y y', (x, y) ∈ Z → (x, y') ∈ Z → y = y'
theorem look_mem {L : Table X Y} {x : X} {y : Y} (h : look L x = some y) : (x, y) ∈ L := by
  induction L with
  | nil => cases h
  | cons e L ih =>
    obtain ⟨x', y'⟩ := e
    simp only [look] at h
    split at h
    · rename_i c; subst c; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem look_some_of_mem {L : Table X Y} {x : X} {y : Y} (h : (x, y) ∈ L) : ∃ y', look L x = some y' := by
  induction L with
  | nil => cases h
  | cons e L ih =>
    obtain ⟨x', y'⟩ := e
    simp only [look]
    split
    · exact ⟨_, rfl⟩
    · rename_i c
      rcases List.mem_cons.1 h with a | a
      · cases a; exact absurd rfl c
      · exact ih a
theorem look_of_mem {Z : Table X Y} (f : Fn Z) {x : X} {y : Y} (h : (x, y) ∈ Z) : look Z x = some y := by
  obtain ⟨y', e⟩ := look_some_of_mem h
  rw [e, f x y' y (look_mem e) h]
theorem look_same {L Z : Table X Y} (f : Fn Z) (h : ∀ e, e ∈ L ↔ e ∈ Z) (x : X) : look L x = look Z x := by
  cases e : look L x with
  | some y => exact (look_of_mem f ((h _).1 (look_mem e))).symm
  | none =>
    cases e' : look Z x with
    | none => rfl
    | some y => obtain ⟨y', a⟩ := look_some_of_mem ((h _).2 (look_mem e')); rw [e] at a; cases a
theorem zip_fn {l : List X} (hn : l.Nodup) (ys : List Y) : Fn (l.zip ys) := by
  induction l generalizing ys with
  | nil => intro x y y' h; cases h
  | cons a l ih =>
    cases ys with
    | nil => intro x y y' h; cases h
    | cons b ys =>
      have ha := List.nodup_cons.1 hn
      intro x y y' h h'
      rw [List.zip_cons_cons] at h h'
      rcases List.mem_cons.1 h with c | c <;> rcases List.mem_cons.1 h' with c' | c'
      · cases c; cases c'; rfl
      · cases c; exact absurd (List.of_mem_zip c').1 ha.1
      · cases c'; exact absurd (List.of_mem_zip c).1 ha.1
      · exact ih ha.2 ys x y y' c c'
theorem map_zip (g : X → Y) (l : List X) (ys : List Y) (hl : ys.length = l.length) (h : ∀ x y, (x, y) ∈ l.zip ys → g x = y) : l.map g = ys := by
  induction l generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons _ _ => cases hl
  | cons a l ih => cases ys with
    | nil => cases hl
    | cons b ys =>
      rw [List.map_cons, h a b List.mem_cons_self, ih ys (Nat.succ.inj hl) fun x y m => h x y (List.mem_cons_of_mem _ m)]
theorem pv_askList {β : Type} (g : X → Y) (l : List X) (f : List Y → β) (G : β → Rat) :
    pv g G ((askList l : Prog X Y (List Y)).map f) = G (f (l.map g)) := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    show pv g G (((askList l : Prog X Y (List Y)).bind _).bind _) = _
    rw [prog_bind_assoc]
    exact ih fun t => f (g x :: t)
theorem pv_fail {β : Type} (g : X → Y) (G : β → Rat) : pv g G (Prog.fail : Prog X Y β) = 0 := E_zero_dist _
theorem pv_askH {β : Type} (g : X → Y) (G : β → Rat) (t : Table X Y) (x : X) (k : Y → Prog X Y β) :
    pv g G (Pubs.askH t x k) = pv g G (k (over t g x)) := by
  unfold Pubs.askH over
  cases look t x <;> rfl

/-- Two wrappers on two tables that answer alike in related states give one value. -/
theorem ev_link {Q A σ σ' : Type} {g g' : X → Y} {i : σ → Q → Prog X Y (A × σ)} {i' : σ' → Q → Prog X Y (A × σ')}
    {o : σ → Table X Y} {o' : σ' → Table X Y} (J : σ → σ' → Prop) (ho : ∀ s s', J s s' → over (o s) g = over (o' s') g')
    (hs : ∀ s s' q (G : A × σ → Rat) (G' : A × σ' → Rat), J s s' → (∀ a t t', J t t' → G (a, t) = G' (a, t')) →
      pv g G (i s q) = pv g' G' (i' s' q))
    (f : α → Rat) (T : QP R Q A α) (s : σ) (s' : σ') (v : R.V) (h : J s s') :
    ev g (fun r => f r.1) (T.via i o s) v = ev g' (fun r => f r.1) (T.via i' o' s') v := by
  induction T generalizing s s' v with
  | ret x => rfl
  | ask q k ih =>
    simp only [QP.via, ev_ofProg_bind]
    exact hs s s' q _ _ h fun a t t' j => ih a t t' v j
  | coin d k ih => exact E_congr _ fun b => ih b s s' v h
  | meas M k ih => exact lsum_congr fun b _ => ih b s s' _ h
  | qry u k ih =>
    simp only [QP.via, ev, over_append, ho s s' h]
    exact ih s s' _ h

theorem ideal_eq (g : X → Y) (f : α → Rat) (T : QP R (X ⊕ PQ I K) (Y ⊕ PA K Y) α) (v : R.V) :
    ev g (fun r => f r.1) (T.via (hider P uY).implI (hider P uY).ov {}) v = ev g (fun r => f r.1) (T.via (P.ideal uY) (·.ov) {}) v := by
  refine ev_link (fun s s' => s = s') (fun s s' e => by subst e; rfl) (fun s s' q G G' e hG => ?_) f T _ _ v rfl
  subst e
  have e : G = G' := funext fun r => hG r.1 r.2 r.2 rfl
  subst e
  cases q with
  | inl x =>
    simp only [Hider.implI, Pool.ideal, Pubs.askH, hider]
    cases look s.ov x <;> rfl
  | inr q =>
    simp only [Hider.implI, Pool.ideal, hider, sI, pv]
    split
    · rw [pv_fail, E_zero_dist]
    · cases q with
      | encResp i =>
        simp only [pv, E_map, Pool.valsAt, valsD, setV]
        cases look s.vals i <;> simp only [E_pure, E_map]
      | opn i =>
        simp only [pv, E_map, E_bind, Pool.valsAt, valsD, keyD, setK, setV_opened]
        cases e1 : look s.opened i <;> cases e2 : look s.vals i <;> simp only [E_pure, E_map, pv, setV, e2]
      | test i x => simp only [pv, E_pure]

theorem real_eq {u : I → K × List Y} {κ : I → K} (hk : ∀ i ∈ P.ix, (u i).1 = κ i) (hl : ∀ i ∈ P.ix, (u i).2.length = (P.pts i (κ i)).length)
    (fn : Fn (P.ix.flatMap (ent P u))) (g : X → Y) (f : α → Rat) (T : QP R (X ⊕ PQ I K) (Y ⊕ PA K Y) α) (v : R.V) :
    ev (over (P.ix.flatMap (ent P u)) g) (fun r => f r.1) (T.via P.real (fun _ => []) κ) v =
      ev g (fun r => f r.1) (T.via ((hider P uY).implR u) (fun s => (hider P uY).W s u ++ (hider P uY).ov s) {}) v := by
  have same : ∀ s : St I K X Y, (∀ e, e ∈ W P s u ++ s.ov ↔ e ∈ P.ix.flatMap (ent P u)) →
      over (P.ix.flatMap (ent P u)) g = over (W P s u ++ s.ov) g := fun s h => funext fun x => by
    unfold over; rw [look_same fn h]
  have rd : ∀ i ∈ P.ix, (P.pts i (κ i)).map (over (P.ix.flatMap (ent P u)) g) = (u i).2 := fun i hi =>
    map_zip _ _ _ (hl i hi) fun x y m => Br.over_some (look_of_mem fn (List.mem_flatMap.2 ⟨i, hi, by unfold ent; rw [hk i hi]; exact m⟩)) _
  refine ev_link (g := over (P.ix.flatMap (ent P u)) g) (g' := g) (i := P.real) (i' := (hider P uY).implR u) (o := fun _ => [])
    (o' := fun s => (hider P uY).W s u ++ (hider P uY).ov s) (fun t (s : St I K X Y) => t = κ ∧ ∀ e, e ∈ W P s u ++ s.ov ↔ e ∈ P.ix.flatMap (ent P u))
    (fun _ s h => same s h.2) (fun t s q G G' h hG => ?_) f T _ _ v ⟨rfl, fun e => ?_⟩
  · obtain ⟨rfl, h⟩ := h
    cases q with
    | inl x =>
      simp only [Hider.implR, Pool.real, pv_askH, pv, hider]
      rw [← same s h]
      exact hG _ _ _ ⟨rfl, h⟩
    | inr q =>
      simp only [Hider.implR, Pool.real, hider, sR, pv]
      split
      · rw [pv_fail, E_zero_dist]
      · rename_i hi
        have hi : q.at ∈ P.ix := Classical.not_not.1 hi
        have hV : ∀ i l e, e ∈ W P (setV s i l) u ++ (setV s i l).ov ↔ e ∈ P.ix.flatMap (ent P u) := fun i l e => by
          unfold W; rw [setV_opened, setV_ov]; exact h e
        cases q with
        | encResp i =>
          simp only [pv_askList, E_pure, rd i hi]
          exact hG _ _ _ ⟨rfl, hV _ _⟩
        | opn i =>
          simp only [pv_askList, E_pure, rd i hi, hk i hi]
          refine hG _ _ _ ⟨rfl, fun e => ?_⟩
          rw [← hV i (u i).2 e]
          generalize setV s i (u i).2 = s1
          unfold setK
          split
          · exact Iff.rfl
          · rename_i c
            have hi' : i ∈ P.ix := hi
            have z : (P.pts i (t i)).zip (u i).2 = ent P u i := by unfold ent; rw [hk i hi']
            simp only [W, List.mem_append, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, z]
            constructor
            · rintro (⟨j, ⟨hj, cj⟩, m⟩ | m | m)
              · refine Or.inl ⟨j, ⟨hj, ?_⟩, m⟩
                by_cases d : j = i
                · subst d; exact c
                · rwa [look_cons_ne _ _ d] at cj
              · exact Or.inl ⟨i, ⟨hi', c⟩, m⟩
              · exact Or.inr m
            · rintro (⟨j, ⟨hj, cj⟩, m⟩ | m)
              · by_cases d : j = i
                · subst d; exact Or.inr (Or.inl m)
                · exact Or.inl ⟨j, ⟨hj, by rwa [look_cons_ne _ _ d]⟩, m⟩
              · exact Or.inr (Or.inr m)
        | test i x =>
          simp only [pv, E_pure, hk i hi]
          exact hG _ _ _ ⟨rfl, h⟩
  · show e ∈ W P {} u ++ [] ↔ _
    simp [W, look]

end Skel.Q.Pl
