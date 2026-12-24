import Graupel.Keygen.Joins.Proof.Many.Tied
import Graupel.Keygen.Joins.Proof.Many.SplitMany
/-! # One key generation among many: the two games stay tied until another session stores first -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Common.Channels (Cp)
open Program (every everyChance)
open scoped ENNReal
namespace Many
open _root_.Graupel.Keygen.Links.Many
open Joins.Split (owner)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α} {Q g : ℕ}

theorem run_until {X β σ τ : Type} {R : X → Type} {h : (x : X) → σ → PMF (R x × σ)} {h' : (x : X) → τ → PMF (R x × τ)} {Bad : σ → Prop}
    {I : σ → τ → Prop} (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (step : ∀ x s t, I s t → Cp (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ I r.2 r'.2) (h x s) (h' x t)) (p : Prog X R β) {s t} (i : I s t) :
    Cp (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ I r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, i⟩)
  | draw p f ih => exact Channels.Cp.same p fun b => ih b i
  | ask x f ih =>
    refine (step x s t i).bind fun a b e => e.elim (fun e => Links.Split.cp_left _ fun r hr _ => .inl (lawWith_inv stays _ e r hr)) fun e => ?_
    exact e.1 ▸ ih a.1 e.2

/-! ## The names of the sessions, and the session whose stores count -/
variable (Λ F) in
abbrev All := (Λ.Name × Option Λ.Name × F.S) × List (Λ.Name × Sitting Λ)
variable (Q) in
/-- A move adds one new name at most, and it names the session whose stores count once. -/
def Grown (u u' : All Λ F) : Prop :=
  (u'.2.map (·.1) = u.2.map (·.1) ∨ ∃ m ∉ u.2.map (·.1), u.2.length < Q ∧ u'.2.map (·.1) = u.2.map (·.1) ++ [m]) ∧
    (u'.1.2.1 = u.1.2.1 ∨ u.1.2.1 = none ∧ ∃ n ∈ u.2.map (·.1), u'.1.2.1 = some n)
theorem within_eq (s x) (u : All Λ F) : (many Λ T N C loads F Q).answer (.within s x) u = (u.2.lookup s).elim (pure (none, u)) fun y =>
    if x.Fits s then (fun r => (some r.1, (u.1.1, owner s u.1.2 r.2), u.2.map fun z => if z.1 = s then (s, r.2.1) else z)) <$>
      sit Λ T N C loads F x y u.1.2.2 else pure (none, u) := Split.many_within s x u
theorem grown (x) (u : All Λ F) : Only (fun _ => True) (fun r => Grown Q u r.2) (every (many Λ T N C loads F Q) N C x u) := by
  have same : Grown Q u u := ⟨.inl rfl, .inl rfl⟩
  rcases x with (z | n | ⟨n, x⟩ | x) | σ
  · exact ⟨trivial, fun _ => same⟩
  · exact same
  · show Only _ _ ((many Λ T N C loads F Q).answer (.within n x) u)
    rw [within_eq]
    rcases e : u.2.lookup n with _ | y
    · exact same
    refine Only.ite (fun _ => Only.map (asks_all _) fun r _ => ⟨.inl (names_map ..), ?_⟩) fun _ => same
    simp only [owner]
    split_ifs with c
    swap; · exact .inl rfl
    rcases o : u.1.2.1 with _ | m
    exacts [.inr ⟨rfl, n, List.mem_map_of_mem (lookup_mem e), rfl⟩, .inl (congrArg some (c.1 m o).symm)]
  · exact Only.map (asks_all _) fun _ _ => same
  · intro d
    show Grown Q u (if _ then _ else _)
    split_ifs with c
    exacts [⟨.inr ⟨_, lookup_none c.2, c.1, List.map_append⟩, .inl rfl⟩, same]
theorem only_support {X β σ : Type} {R : X → Type} {h : (x : X) → σ → PMF (R x × σ)} {P : β → Prop} {p : Prog X R β}
    (hp : Only (fun _ => True) P p) (s : σ) : ∀ r ∈ (lawWith h p s).support, P r.1 := by
  refine lawWith_leaves ?_ s
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp.2 r)
variable (g) in
/-- The stores of another session than number g count. -/
def Lost (u : All Λ F) : Prop := ∃ n ∈ u.2.map (·.1), u.1.2.1 = some n ∧ (u.2.map (·.1))[g]? ≠ some n
theorem Lost.grown {u u' : All Λ F} (h : Lost g u) (e : Grown Q u u') : Lost g u' := by
  obtain ⟨n, m, o, ne⟩ := h
  have o' : u'.1.2.1 = some n := e.2.elim (·.trans o) fun c => nomatch o.symm.trans c.1
  rcases e.1 with e | ⟨k, new, -, e⟩
  · exact ⟨n, e ▸ m, o', e ▸ ne⟩
  · refine ⟨n, e ▸ List.mem_append_left _ m, o', e ▸ fun c => ?_⟩
    rw [List.getElem?_append] at c
    split_ifs at c
    · exact ne c
    · exact new (List.mem_singleton.1 (List.mem_of_getElem? c) ▸ m)
variable (Q) in
def Small (u : All Λ F) : Prop := u.2.length ≤ Q ∧ ∀ n ∈ u.1.2.1, n ∈ u.2.map (·.1)
theorem Small.grown {u u' : All Λ F} (h : Small Q u) (e : Grown Q u u') : Small Q u' := by
  have sub (n) (m : n ∈ u.2.map (·.1)) : n ∈ u'.2.map (·.1) := e.1.elim (· ▸ m) fun ⟨_, _, _, c⟩ => c ▸ List.mem_append_left _ m
  refine ⟨?_, fun n o => sub n (e.2.elim (fun c => h.2 n (c ▸ o)) fun ⟨_, k, m, c⟩ => Option.some.inj (c.symm.trans o) ▸ m)⟩
  rcases e.1 with e | ⟨k, -, l, e⟩ <;> have := congrArg List.length e <;> have := h.1 <;>
    simp only [List.length_map, List.length_append, List.length_singleton] at * <;> omega

/-! ## The two games -/
def part (y : St Λ T N C loads F) : Sitting Λ := ((y.1.1, y.1.2.1), y.2)
variable (Λ F) in
abbrev Left := All Λ F × Whole Λ
variable (Λ T N C loads F) in
abbrev Right := (Λ.Name × List (Λ.Name × Option (Sitting Λ))) × Own Λ × (Bool × St Λ T N C loads F) × Whole Λ
variable (g) in
/-- The game with one session holds session number g and the later game, and the reduction holds the other sessions. -/
structure Tied (a : Left Λ F) (b : Right Λ T N C loads F) : Prop where
  name : a.1.1.1 = b.1.1
  list : a.1.2 = b.1.2.map fun z => (z.1, z.2.getD (part b.2.2.1.2))
  which : ∀ z ∈ b.1.2, z.2 = none ↔ (b.1.2.map (·.1))[g]? = some z.1
  flag : (b.1.2.map (·.1))[g]? = none → b.2.2.1.1 = false ∧ part b.2.2.1.2 = .first Λ
  seats : ∀ z ∈ a.1.2, Seated z.1 z.2
  state : a.1.1.2.2 = b.2.2.1.2.1.2.2
  owns : ∀ n ∈ a.1.1.2.1, (b.1.2.map (·.1))[g]? = some n ∧ Done (part b.2.2.1.2)
  tabs : Tabs (b.1.2.map (·.1))[g]? (b.1.2.map (·.1)) a.2 b.2.1 b.2.2.2
variable (g) in
def Kept {β : Type} (r : (β × All Λ F) × Whole Λ)
    (r' : (β × Λ.Name × List (Λ.Name × Option (Sitting Λ))) × Own Λ × (Bool × St Λ T N C loads F) × Whole Λ) : Prop :=
  Lost g r.1.2 ∨ r.1.1 = r'.1.1 ∧ Tied g (r.1.2, r.2) (r'.1.2, r'.2)
variable (Q g) in
/-- One move in both games. -/
def Step (x : Among Λ F ⊕ Names) (a : Left Λ F) (b : Right Λ T N C loads F) : Prop := Coupled (Kept g) 1 0
    (lawWith (ro laws) (every (many Λ T N C loads F Q) N C x a.1) a.2)
    (lawWith (single T N C loads F) (guessing Λ T N C loads F Q g x b.1) b.2)
variable {a : Left Λ F} {b : Right Λ T N C loads F}

theorem coupled_of {β γ : Type} {I : β → γ → Prop} {p q : PMF β} {p' q' : PMF γ} (e : p = q) (e' : p' = q') (c : Coupled I 1 0 q q') :
    Coupled I 1 0 p p' := e ▸ e' ▸ c
theorem step_pub (z) (h : Tied g a b) : Step Q g (.inl (.pub z)) a b := by
  obtain ⟨u', s, ⟨b, y⟩, t'⟩ := b
  unfold Step guessing; rw [lawWith_map, single_left, PMF.map_comp]
  exact coupled_map (h.tabs.left z) fun _ _ r => .inr ⟨r.1, { h with tabs := r.2.2 }⟩
theorem step_name (n) (h : Tied g a b) : Step Q g (.inl (.name n)) a b := Coupled.pure (.inr ⟨rfl, { h with name := rfl }⟩)
theorem public_run {β : Type} (p : Prog Oracle Oracle.Ans β) {o D} {t t' : Whole Λ} {s} (h : Tabs o D t s t') :
    Match (fun _ => True) (Tabs o D · s ·) (lawWith (ro laws) (p.via fun z => .ask (.inl (.inl (.inl z))) .ret) t)
      (lawWith (ro laws) (p.via fun z => .ask (.inl (.inl (.inl z))) .ret) t') := by
  have : Links.Many.Asks (·.isLeft) (p.via fun z => (.ask (.inl (.inl (.inl z))) .ret : Base Λ _)) :=
    (asks_all _).via fun _ _ => ⟨rfl, fun _ => trivial⟩
  refine this.run (h := ro laws) (h' := ro laws) (I := (Tabs o D · s ·)) (fun z _ _ l h => ?_) h
  rcases z with z | z; exacts [h.left z, nomatch l]
theorem oracles_below {β : Type} (p : Prog Oracle Oracle.Ans β) (w : Ring Λ) : (onOracles Λ p).serve (below Λ N C) w =
    (·, w) <$> p.via fun z => (.ask (.inl (.inl (.inl z))) .ret : Base Λ _) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask _) (funext ih)
theorem step_later (x) (h : Tied g a b) : Step Q g (.inl (.later x)) a b := by
  obtain ⟨⟨⟨m, o, k⟩, l⟩, t⟩ := a; obtain ⟨u', s, ⟨b, ⟨p, f, k'⟩, w⟩, t'⟩ := b
  obtain rfl : k = k' := h.state
  have e : (wire Λ T N C loads F).answer (.inl x) ((p, f, k), w) = (fun r => (r.1, (p, f, r.2), w)) <$>
      (F.answer x k).via fun z => .ask (.inl (.inl (.inl z))) .ret := by
    show _ <$> ((_ <$> onOracles Λ (F.answer x k)).serve (below Λ N C) w) = _
    rw [serve_map, oracles_below, Functor.map_map, Functor.map_map]; rfl
  refine coupled_of (lawWith_map ..) (q' := (lawWith (ro laws) ((F.answer x k).via fun z => .ask (.inl (.inl (.inl z))) .ret) t').map
    fun r => ((r.1.1, u'), s, (b, (p, f, r.1.2), w), r.2)) ?_ <| coupled_map (public_run _ h.tabs) fun r r' ⟨u, _, v⟩ =>
      .inr ⟨congrArg (·.1) u, { h with state := congrArg (·.2) u, tabs := v }⟩
  refine (congrArg (PMF.map _) (single_pass ..)).trans ((PMF.map_comp ..).trans ?_)
  exact (congrArg (PMF.map _) ((congrArg (lawWith _ · t') e).trans (lawWith_map ..))).trans (PMF.map_comp ..)
theorem seated_map {l : List (Λ.Name × Sitting Λ)} (h : ∀ z ∈ l, Seated z.1 z.2) {n y} (e : Seated n y) :
    ∀ z ∈ l.map fun z => if z.1 = n then (n, y) else z, Seated z.1 z.2 := by
  simp only [List.forall_mem_map]; intro z m; split_ifs; exacts [e, h z m]
theorem step_within (n x) (h : Tied g a b) : Step Q g (.inl (.within n x)) a b := by
  obtain ⟨⟨⟨m, o, k⟩, l⟩, t⟩ := a; obtain ⟨⟨m', l'⟩, s, ⟨b, y⟩, t'⟩ := b
  have ⟨e, e', which, flag, seats, state, owns, tabs⟩ := h
  dsimp only at e e' which flag seats state owns tabs; subst e e' state
  have look := lookup_map (·.getD (part y)) l' n
  have left : every (many Λ T N C loads F Q) N C (.inl (.within n x)) ((m, o, y.1.2.2), l'.map fun z => (z.1, z.2.getD (part y))) = _ :=
    within_eq ..
  unfold Step
  rw [left]
  by_cases f : x.Fits n <;> rcases e : l'.lookup n with _ | _ | y' <;> simp only [guessing, look, e, f, Option.map_some,
    Option.map_none, Option.getD_some, Option.getD_none, not_true, not_false_eq_true, if_true, if_false, Option.elim]
  rotate_left 3; iterate 4 exact Coupled.pure (.inr ⟨rfl, h⟩)
  all_goals
    have mem := lookup_mem e; have named : n ∈ l'.map (·.1) := List.mem_map_of_mem mem
    have run := under_visit (T := T) (N := N) (C := C) (loads := loads) x _ f (seats _ (List.mem_map_of_mem mem))
    rw [sit_visit f, Functor.map_map]
  · have is := (which _ mem).1 rfl
    refine coupled_of (lawWith_map ..) ((congrArg (PMF.map _) ((single_pass ..).trans (congrArg _
      ((congrArg (lawWith _ · _) (answer_visit f (part y) y.1.2.2)).trans (lawWith_map ..))))).trans
      ((congrArg _ (PMF.map_comp ..)).trans (PMF.map_comp ..))) <|
      coupled_map (run.run (Tabs.both is named) tabs) fun r r' ⟨u, ⟨v, stores, stays⟩, w⟩ => .inr ⟨congrArg (fun r => some r.1) u, rfl, ?_, which,
      fun c => (by cases is.symm.trans c), seated_map seats v, ?_, ?_, w⟩ <;> dsimp only [comp] <;> rw [← u]
    · rw [List.map_map]; refine List.map_congr_left fun ⟨k, z⟩ c => ?_
      have := which _ c; dsimp only [comp] at this ⊢; rw [is] at this
      by_cases q : k = n
      · rw [if_pos q, this.2 (congrArg some q.symm), q]; rfl
      · rw [if_neg q]
        cases z; exacts [(q (Option.some.inj (this.1 rfl)).symm).elim, rfl]
    · unfold owner; split_ifs with c
      · rfl
      · rcases q : r.1.2.2 with _ | p
        · rfl
        · exact (c ⟨fun k m => Option.some.inj ((owns k m).1.symm.trans is), stores (by rw [q]; rfl)⟩).elim
    · unfold owner; split_ifs with c
      exacts [fun k m => ⟨Option.some.inj m ▸ is, c.2⟩, fun k m => ⟨(owns k m).1, stays (owns k m).2⟩]
  · have ne : (l'.map (·.1))[g]? ≠ some n := fun c => by simpa using (which _ mem).2 c
    rw [sit_visit f, via_map, Functor.map_map]
    refine coupled_of (lawWith_map ..) ((lawWith_map ..).trans (congrArg _ (lawWith_via ..))) <|
      coupled_map (run.run (tabs_apart ne named (b, y)) ⟨rfl, tabs⟩) fun r r' ⟨u, v, w, w'⟩ => ?_
    have names : ((l'.map fun z => (z.1, z.2.getD (part y))).map fun z => if z.1 = n then (n, r.1.2.1) else z).map (·.1) = l'.map (·.1) :=
      (names_map ..).trans (List.map_map ..)
    by_cases c : (∀ k ∈ o, k = n) ∧ ∃ i, (r.1.2.1.1.1 i).round = 32
    · exact .inl ⟨n, names.symm ▸ named, congrArg Prod.fst (show owner n (o, y.1.2.2) (r.1.2.1, handOn r.1.2.2 y.1.2.2) =
        (some n, handOn r.1.2.2 y.1.2.2) from if_pos c), names.symm ▸ ne⟩
    have same : owner n (o, y.1.2.2) (r.1.2.1, handOn r.1.2.2 y.1.2.2) = (o, y.1.2.2) := if_neg c
    refine .inr ⟨congrArg (fun r => some r.1) u, rfl, ?_, ?_, ?_, seated_map seats v.1, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [List.map_map, List.map_map, w, u]; refine List.map_congr_left fun z _ => ?_
      dsimp only [comp]; split_ifs <;> rfl
    · rw [names_map]; simp only [List.forall_mem_map]; intro z c; split_ifs; exacts [by simpa using ne, which z c]
    · rwa [names_map, w]
    · rw [same, w]
    · rwa [same, names_map, w]
    · rwa [names_map]
theorem single_enter (σ) (s : Own Λ) (t) (y : St Λ T N C loads F) (e : part y = .first Λ) : single T N C loads F (.inl (.inr σ)) (s, (false, y), t) =
    Whole.Drawn.law.map fun d => ((), s, (true, join ((Sitting.first Λ).enter (handed N C σ d.whole)) y.1.2.2), t) := by
  have a : (wire Λ T N C loads F).ideal N C (.inr σ) (false, y) =
      (fun d => ((), true, join ((part y).enter (handed N C σ d.whole)) y.1.2.2)) <$> sample Whole.Drawn.law := rfl
  rw [← e]
  refine (keeps_left ..).trans ((PMF.map_comp ..).trans ((congrArg (PMF.map _) ((congrArg (lawWith _ · t) a).trans ((lawWith_map ..).trans
    ((congrArg (PMF.map _) (lawWith_sample ..)).trans (PMF.map_comp ..))))).trans (PMF.map_comp ..)))
theorem step_enter (σ) (h : Tied g a b) : Step Q g (.inr σ) a b := by
  obtain ⟨⟨⟨m, o, k⟩, l⟩, t⟩ := a; obtain ⟨⟨m', l'⟩, s, ⟨b, y⟩, t'⟩ := b
  have ⟨e, e', which, flag, seats, state, owns, tabs⟩ := h
  dsimp only at e e' which flag seats state owns tabs; subst e e' state
  let entered (d : Whole.Drawn) := (Sitting.first Λ).enter (handed N C σ d.whole)
  have same : ((l'.map fun z => (z.1, z.2.getD (part y))).length < Q ∧ (l'.map fun z => (z.1, z.2.getD (part y))).lookup m = none) ↔
      (l'.length < Q ∧ l'.lookup m = none) := by rw [lookup_map (·.getD (part y)) l' m, List.length_map, Option.map_eq_none_iff]
  by_cases c : l'.length < Q ∧ l'.lookup m = none
  swap
  · simp only [Step, every, guessing, if_neg (mt same.1 c), if_pos c]
    exact coupled_of (PMF.bind_const ..) rfl (Coupled.pure (.inr ⟨rfl, h⟩))
  have new := lookup_none c.2
  have seats' (d) : ∀ z ∈ (l'.map fun z => (z.1, z.2.getD (part y))) ++ [(m, entered d)], Seated z.1 z.2 :=
    List.forall_mem_append.2 ⟨seats, List.forall_mem_singleton.2 fun _ => ⟨fun l : 23 ≤ 22 => absurd l (by decide), fun l : 24 ≤ 22 => absurd l (by decide)⟩⟩
  simp only [Step, every, guessing, if_pos (same.2 c), if_neg (not_not_intro c)]
  split_ifs with e
  · have no : (l'.map (·.1))[g]? = none := by simp [e]
    have is : ((l' ++ [(m, none)]).map Prod.fst)[g]? = some m := by simp [← e]
    obtain ⟨rfl, first⟩ := flag no; rw [no] at which tabs owns
    refine coupled_of (q := Whole.Drawn.law.map fun d => (((), (m, o, y.1.2.2), _ ++ [(m, entered d)]), t)) rfl
      ((congrArg (PMF.map _) (single_enter _ _ _ _ first)).trans (PMF.map_comp ..)) <| coupled_map (Coupled.refl _) fun d _ u => u ▸
      .inr ⟨rfl, rfl, ?_, ?_, fun c => (by cases is.symm.trans c), seats' d, rfl, fun k u => (nomatch (owns k u).1), ?_⟩ <;> dsimp only [comp]
    · rw [List.map_append]; refine congrArg (· ++ _) (List.map_congr_left fun ⟨k, z⟩ u => ?_)
      cases z; exacts [(nomatch (which _ u).1 rfl), rfl]
    · rw [is]; refine List.forall_mem_append.2 ⟨fun z u => iff_of_false (by simpa using (which z u).1) fun v => ?_, by simp⟩
      exact new (Option.some.inj v ▸ List.mem_map_of_mem u)
    · rw [is]
      refine ⟨tabs.pub, fun z u => ?_, fun z _ => tabs.own z nofun, fun z u => tabs.new z fun v => u (by simp [v])⟩
      have := tabs.new z (Option.some.inj u ▸ new); rw [tabs.own z nofun, this.1, this.2]
  · have keep (z) : ((l' ++ [(m, z)]).map Prod.fst)[g]? = (l'.map (·.1))[g]? := by
      rw [List.map_append]; rcases Nat.lt_or_gt_of_ne e with u | u
      · rw [List.getElem?_eq_none (by simpa using u), List.getElem?_eq_none (by simpa using u.le)]
      · exact List.getElem?_append_left (by simpa using u)
    refine coupled_of (q := Whole.Drawn.law.map fun d => (((), (m, o, y.1.2.2), _ ++ [(m, entered d)]), t)) rfl
      (q' := Whole.Drawn.law.map fun d => (((), m, l' ++ [(m, some (entered d))]), s, (b, y), t')) rfl <|
      coupled_map (Coupled.refl _) fun d _ u => u ▸ .inr ⟨rfl, rfl, by simp, ?_, fun c => flag (keep _ ▸ c), seats' d, rfl,
        ?_, ?_⟩ <;> dsimp only <;> rw [keep]
    · exact List.forall_mem_append.2 ⟨which, List.forall_mem_singleton.2 (iff_of_false nofun fun v => new (List.mem_of_getElem? v))⟩
    · exact owns
    · exact { tabs with new := fun z u => tabs.new z fun v => u (by simp [v]) }

/-! ## The whole run -/
variable (A : (many Λ T N C loads F Q).Adversary)
def runLeft := lawWith (under (ro laws) (every (many Λ T N C loads F Q) N C)) (A ()) (((default, none, F.init), []), fun _ => none)
variable (g) in
def runRight := lawWith (under (single T N C loads F) (guessing Λ T N C loads F Q g)) (A ())
  ((default, []), fun _ => none, (false, join (.first Λ) F.init), fun _ => none)
theorem left_grown (x) (u : Left Λ F) : ∀ r ∈ (under (ro laws) (every (many Λ T N C loads F Q) N C) x u).support, Grown Q u.1 r.2.1 :=
  fun _ hr => let ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 hr; e ▸ only_support (grown x u.1) _ y hy
variable (g) in
theorem run_tied : Cp (fun r r' => Lost g r.2.1 ∨ r.1 = r'.1 ∧ Tied g r.2 r'.2) (runLeft A) (runRight g A) := by
  refine run_until (Bad := fun u : Left Λ F => Lost g u.1) (fun x u h r hr => h.grown (left_grown x u r hr))
    (fun x a b h => Coupled.map ?_) _ ⟨rfl, rfl, nofun, fun _ => ⟨rfl, rfl⟩, nofun, rfl, nofun,
      fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  rcases x with (z | n | ⟨n, x⟩ | x) | σ
  exacts [step_pub z h, step_name n h, step_within n x h, step_later x h, step_enter σ h]
theorem run_small : ∀ r ∈ (runLeft A).support, Small Q r.2.1 :=
  lawWith_inv (Inv := fun u : Left Λ F => Small Q u.1) (fun x u h r hr => h.grown (left_grown x u r hr)) _ ⟨Nat.zero_le _, nofun⟩
theorem left_eq : everyChance (many Λ T N C loads F Q) N C A =
    (mean (runLeft A) fun r => worth laws ((many Λ T N C loads F Q).last r.1 r.2.1) r.2.2).toReal :=
  (Env.pr_eq_mean ..).trans (congrArg _ ((mean_pure ..).trans ((mean_lawWith_seq ..).trans ((mean_pure ..).trans
    ((mean_lawWith_seq ..).trans (mean_lawWith_serve ..))))))
theorem right_eq : (wire Λ T N C loads F).chance N C (atRun g A) =
    (mean (runRight g A) fun r => worth laws ((wire Λ T N C loads F).last r.1 r.2.2.2.1.2) r.2.2.2.2).toReal :=
  (Env.pr_eq_mean ..).trans (congrArg _ ((mean_pure ..).trans ((mean_lawWith_seq ..).trans ((mean_pure ..).trans
    ((mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans
    ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))))))))))
variable (g) in
/-- The stores of session number g count. -/
def Mine (u : All Λ F) : Prop := ∃ n, u.1.2.1 = some n ∧ (u.2.map (·.1))[g]? = some n
/-- The last step of the later game, once a session has stored. -/
def firstLast (f : α) (u : All Λ F) : Base Λ Prop := (u.1.2.1.isSome ∧ ·) <$> (F.last f u.1.2.2).via fun z => .ask (.inl (.inl (.inl z))) .ret
theorem last_le (h : Tied g a b) (f) : worth laws (firstLast f a.1) a.2 ≤
    worth laws ((wire Λ T N C loads F).last f b.2.2.1.2) b.2.2.2 := by
  refine (mean_lawWith_map ..).trans_le (le_trans ?_ (mean_lawWith_map ..).ge)
  rw [← h.state]
  have done (c : a.1.1.2.1.isSome) : Done (part b.2.2.1.2) := let ⟨n, e⟩ := Option.isSome_iff_exists.1 c; (h.owns n e).2
  exact (public_run (F.last f a.1.1.2.2) h.tabs (fun r => ind (a.1.1.2.1.isSome ∧ r.1)) (fun r => ind (Done (part b.2.2.1.2) ∧ r.1))
    (fun _ => ind_le_one _) fun r r' u => ind_mono fun w => ⟨done w.1, u.1 ▸ w.2⟩).trans_eq (by rw [one_mul, add_zero]; rfl)
theorem first_le : mean (runLeft A) (fun r => worth laws (firstLast r.1 r.2.1) r.2.2) ≤
    ∑ g ∈ range Q, mean (runRight g A) fun r => worth laws ((wire Λ T N C loads F).last r.1 r.2.2.2.1.2) r.2.2.2.2 := by
  have le_one (p t) : worth (laws (Λ := Λ)) p t ≤ 1 := mean_ind_le_one ..
  refine (mean_mono _ (g' := fun r => ∑ g ∈ range Q, if Mine g r.2.1 then
    worth laws (firstLast r.1 r.2.1) r.2.2 else 0) fun r hr => ?_).trans ?_
  · obtain ⟨size, named⟩ := run_small A r hr
    obtain o | ⟨n, o⟩ := (Option.eq_none_or_eq_some r.2.1.1.2.1)
    · refine le_trans (le_of_eq ((mean_lawWith_map ..).trans ((mean_congr _ fun _ _ => ind_neg fun c => ?_).trans (mean_const _ 0)))) zero_le
      have := c.1; rw [o] at this; cases this
    · obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 (named n o)
      have l : g < Q := ((List.getElem?_eq_some_iff.1 hg).1.trans_eq (List.length_map _)).trans_le size
      exact (if_pos (show Mine g r.2.1 from ⟨n, o, hg⟩)).ge.trans (single_le_sum (f := fun g => if Mine g r.2.1 then
        worth laws (firstLast r.1 r.2.1) r.2.2 else 0) (fun _ _ => zero_le) (mem_range.2 l))
  rw [mean_sum]
  refine sum_le_sum fun g _ => ?_
  refine (run_tied g A _ _ (fun r => by split_ifs; exacts [le_one .., zero_le]) fun r r' u => ?_).trans_eq (by rw [one_mul, add_zero])
  split_ifs with c
  swap; · exact zero_le
  obtain ⟨n, o, e⟩ := c
  rcases u with ⟨k, -, o', ne⟩ | u
  · exact (ne (Option.some.inj (o.symm.trans o') ▸ e)).elim
  · exact u.1 ▸ last_le u.2 r.1
end Many
end Graupel.Keygen.Links.Joins
