import Graupel.Keygen.Links.Proof.ManyTied
/-! # One key generation among many: each move keeps the two games tied, and the chances add up -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Program (every everyChance)
open scoped ENNReal
namespace Many
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {Q g : ℕ}

def first : St Λ T N C loads F := ((Seat.blank, ⟨⟨View.start.table, C.toList.map .corrupt⟩,
  fun i => ⟨⟨i, T, N, View.start.table, 0, 0, 0⟩, fun _ => .idle, fun _ => none⟩, ()⟩, []), ⟨default, 0, fun _ => none⟩)
/-- The state of a session that has just got its rows. -/
def entered (σ : Names) (d : Whole.Drawn) : St Λ T N C loads F := let s : St Λ T N C loads F := first
  ((fun i => { s.1.1 i with held := handed N C σ d.whole i, round := 22 }, s.1.2), s.2)
variable (Λ T N C loads F) in
abbrev Left := (Λ.Name × List (Λ.Name × St Λ T N C loads F)) × Whole Λ
variable (Λ T N C loads F) in
abbrev Right := (Λ.Name × List (Λ.Name × Option (St Λ T N C loads F))) × Own Λ × (Bool × St Λ T N C loads F) × Whole Λ
variable (Q g) in
/-- The game with one session holds session number g, and the reduction holds the others. -/
structure Tied (a : Left Λ T N C loads F) (b : Right Λ T N C loads F) : Prop where
  name : a.1.1 = b.1.1
  list : a.1.2 = b.1.2.map fun z => (z.1, z.2.getD b.2.2.1.2)
  which : ∀ z ∈ b.1.2, z.2 = none ↔ (b.1.2.map (·.1))[g]? = some z.1
  flag : (b.1.2.map (·.1))[g]? = none → b.2.2.1 = (false, first)
  seats : ∀ z ∈ a.1.2, Seated z.1 z.2
  size : b.1.2.length ≤ Q
  tabs : Tabs (b.1.2.map (·.1))[g]? (b.1.2.map (·.1)) a.2 b.2.1 b.2.2.2
def Kept {α σ τ σ' τ' : Type} (I : σ × τ → σ' × τ' → Prop) (r : (α × σ) × τ) (r' : (α × σ') × τ') : Prop :=
  r.1.1 = r'.1.1 ∧ True ∧ I (r.1.2, r.2) (r'.1.2, r'.2)
variable (Q g) in
/-- One move in both games. -/
def Step (x : Among Λ T N F ⊕ Names) (a : Left Λ T N C loads F) (b : Right Λ T N C loads F) : Prop := Coupled (Kept (Tied Q g)) 1 0
    (lawWith (ro laws) (every (many Λ T N C loads F Q) N C x a.1) a.2)
    (lawWith (single T N C loads F) (guessing Λ T N C loads F Q g x b.1) b.2)
variable {a : Left Λ T N C loads F} {b : Right Λ T N C loads F}

theorem coupled_of {α β : Type} {I : α → β → Prop} {p q : PMF α} {p' q' : PMF β} (e : p = q) (e' : p' = q') (c : Coupled I 1 0 q q') :
    Coupled I 1 0 p p' := e ▸ e' ▸ c
theorem step_pub (z) (h : Tied Q g a b) : Step Q g (.inl (.pub z)) a b := by
  obtain ⟨u', s, ⟨b, y⟩, t'⟩ := b
  unfold Step guessing; rw [lawWith_map, single_left, PMF.map_comp]
  exact coupled_map (h.tabs.left z) fun _ _ r => ⟨r.1, trivial, { h with tabs := r.2.2 }⟩
theorem step_name (n) (h : Tied Q g a b) : Step Q g (.inl (.name n)) a b := Coupled.pure ⟨rfl, trivial, { h with name := rfl }⟩
theorem seated_map {l : List (Λ.Name × St Λ T N C loads F)} (h : ∀ z ∈ l, Seated z.1 z.2) {n y} (e : Seated n y) :
    ∀ z ∈ l.map fun z => if z.1 = n then (n, y) else z, Seated z.1 z.2 := by
  simp only [List.forall_mem_map]; intro z m; split_ifs; exacts [e, h z m]
theorem step_within (n x) (h : Tied Q g a b) : Step Q g (.inl (.within n x)) a b := by
  obtain ⟨⟨m, l⟩, t⟩ := a; obtain ⟨⟨m', l'⟩, s, ⟨b, y⟩, t'⟩ := b
  have ⟨e, e', which, flag, seats, size, tabs⟩ := h
  dsimp only at e e' which flag seats size tabs; subst e e'
  have look := lookup_map (·.getD y) l' n
  by_cases f : x.Fits n <;> rcases e : l'.lookup n with _ | _ | y' <;> simp only [Step, every, guessing, look, e, f, Option.map_some,
    Option.map_none, Option.getD_some, Option.getD_none, not_true, not_false_eq_true, if_true, if_false]
  rotate_left 3; iterate 4 exact Coupled.pure ⟨rfl, trivial, h⟩
  all_goals
    have mem := lookup_mem e; have named : n ∈ l'.map (·.1) := List.mem_map_of_mem mem
    have run := under_answer x _ f (seats _ (List.mem_map_of_mem mem))
  · have o := (which _ mem).1 rfl
    refine coupled_of (lawWith_map ..) ((congrArg (PMF.map _) (single_pass ..)).trans (PMF.map_comp ..)) <|
      coupled_map (run.run (Tabs.both o named) tabs) fun r r' ⟨u, v, w⟩ => ⟨congrArg (fun r => some r.1) u, trivial, rfl, ?_, which,
      fun c => (by cases o.symm.trans c), seated_map seats v, size, w⟩
    dsimp only; rw [List.map_map, u]; refine List.map_congr_left fun ⟨k, z⟩ c => ?_
    have := which _ c; dsimp only [comp] at this ⊢; rw [o] at this
    cases z <;> simp_all [eq_comm]
  · have o : (l'.map (·.1))[g]? ≠ some n := fun c => by simpa using (which _ mem).2 c
    refine coupled_of (lawWith_map ..) ((lawWith_map ..).trans (congrArg _ (lawWith_via ..))) <|
      coupled_map (run.run (Tabs.apart o named (b, y)) ⟨rfl, tabs⟩) fun r r' ⟨u, v, w, w'⟩ =>
      ⟨congrArg (fun r => some r.1) u, trivial, rfl, ?_, ?_, ?_, seated_map seats v, by simpa using size, ?_⟩ <;> dsimp only
    · rw [List.map_map, List.map_map, w, u]; refine List.map_congr_left fun z _ => ?_
      dsimp only [comp]; split_ifs <;> rfl
    · rw [names_map]; simp only [List.forall_mem_map]; intro z c; split_ifs; exacts [by simpa using o, which z c]
    · rwa [names_map, w]
    · rwa [names_map]
theorem single_enter (σ) (s : Own Λ) (t) : single T N C loads F (.inl (.inr σ)) (s, (false, first), t) =
    Whole.Drawn.law.map fun d => ((), s, (true, entered σ d), t) :=
  (keeps_left ..).trans ((PMF.map_comp ..).trans (PMF.map_comp (fun d => (((), true, entered σ d), t)) ..))
theorem step_enter (σ) (h : Tied Q g a b) : Step Q g (.inr σ) a b := by
  obtain ⟨⟨m, l⟩, t⟩ := a; obtain ⟨⟨m', l'⟩, s, ⟨b, y⟩, t'⟩ := b
  have ⟨e, e', which, flag, seats, size, tabs⟩ := h
  dsimp only at e e' which flag seats size tabs; subst e e'
  have same : ((l'.map fun z => (z.1, z.2.getD y)).length < Q ∧ (l'.map fun z => (z.1, z.2.getD y)).lookup m = none) ↔
      (l'.length < Q ∧ l'.lookup m = none) := by rw [lookup_map (·.getD y) l' m, List.length_map, Option.map_eq_none_iff]
  by_cases c : l'.length < Q ∧ l'.lookup m = none
  swap
  · simp only [Step, every, guessing, if_neg (mt same.1 c), if_pos c]
    exact coupled_of (PMF.bind_const ..) rfl (Coupled.pure ⟨rfl, trivial, h⟩)
  have new := lookup_none c.2
  have seats' (d) : ∀ z ∈ (l'.map fun z => (z.1, z.2.getD y)) ++ [(m, entered σ d)], Seated z.1 z.2 :=
    List.forall_mem_append.2 ⟨seats, List.forall_mem_singleton.2 fun _ => ⟨fun l : 23 ≤ 22 => absurd l (by decide), fun l : 24 ≤ 22 => absurd l (by decide)⟩⟩
  have size' (z) : (l' ++ [z]).length ≤ Q := by rw [List.length_append]; exact c.1
  simp only [Step, every, guessing, if_pos (same.2 c), if_neg (not_not_intro c)]
  split_ifs with e
  · have o : (l'.map (·.1))[g]? = none := by simp [e]
    have o' : ((l' ++ [(m, none)]).map Prod.fst)[g]? = some m := by simp [← e]
    cases flag o; rw [o] at which tabs
    refine coupled_of (q := Whole.Drawn.law.map fun d => (((), m, _ ++ [(m, entered σ d)]), t)) rfl
      ((congrArg (PMF.map _) (single_enter ..)).trans (PMF.map_comp ..)) <| coupled_map (Coupled.refl _) fun d _ u => u ▸
      ⟨rfl, trivial, rfl, ?_, ?_, fun c => (by cases o'.symm.trans c), seats' d, size' _, ?_⟩ <;> dsimp only [comp]
    · rw [List.map_append]; refine congrArg (· ++ _) (List.map_congr_left fun ⟨k, z⟩ u => ?_)
      cases z; exacts [(nomatch (which _ u).1 rfl), rfl]
    · rw [o']; refine List.forall_mem_append.2 ⟨fun z u => iff_of_false (by simpa using (which z u).1) fun v => ?_, by simp⟩
      exact new (Option.some.inj v ▸ List.mem_map_of_mem u)
    · rw [o']
      refine ⟨tabs.pub, fun z u => ?_, fun z _ => tabs.own z nofun, fun z u => tabs.new z fun v => u (by simp [v])⟩
      have := tabs.new z (Option.some.inj u ▸ new); rw [tabs.own z nofun, this.1, this.2]
  · have o (z) : ((l' ++ [(m, z)]).map Prod.fst)[g]? = (l'.map (·.1))[g]? := by
      rw [List.map_append]; rcases Nat.lt_or_gt_of_ne e with u | u
      · rw [List.getElem?_eq_none (by simpa using u), List.getElem?_eq_none (by simpa using u.le)]
      · exact List.getElem?_append_left (by simpa using u)
    refine coupled_of (q := Whole.Drawn.law.map fun d => (((), m, _ ++ [(m, entered σ d)]), t)) rfl
      (q' := Whole.Drawn.law.map fun d => (((), m, l' ++ [(m, some (entered σ d))]), s, (b, y), t')) rfl <|
      coupled_map (Coupled.refl _) fun d _ u => u ▸ ⟨rfl, trivial, rfl, by simp, ?_, fun c => flag (o _ ▸ c), seats' d,
        size' _, ?_⟩ <;> dsimp only <;> rw [o]
    · exact List.forall_mem_append.2 ⟨which, List.forall_mem_singleton.2 (iff_of_false nofun fun v => new (List.mem_of_getElem? v))⟩
    · exact { tabs with new := fun z u => tabs.new z fun v => u (by simp [v]) }

/-! ## The whole run -/
variable (A : (many Λ T N C loads F Q).Adversary)
def runLeft := lawWith (under (ro laws) (every (many Λ T N C loads F Q) N C)) (A ()) ((default, []), fun _ => none)
variable (g) in
def runRight := lawWith (under (single T N C loads F) (guessing Λ T N C loads F Q g)) (A ())
  ((default, []), fun _ => none, (false, first), fun _ => none)
variable (g) in
theorem run_tied : Match (fun _ => True) (Tied Q g) (runLeft A) (runRight g A) := by
  refine (asks_all _).run (fun x a b _ h => Coupled.map ?_) ⟨rfl, rfl, nofun, fun _ => rfl, nofun, Nat.zero_le _,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  rcases x with (z | n | ⟨n, x⟩) | σ
  exacts [step_pub z h, step_name n h, step_within n x h, step_enter σ h]
theorem left_eq : everyChance (many Λ T N C loads F Q) N C A =
    (mean (runLeft A) fun r => worth laws ((many Λ T N C loads F Q).last r.1 r.2.1) r.2.2).toReal :=
  (Env.pr_eq_mean ..).trans (congrArg _ ((mean_pure ..).trans ((mean_lawWith_seq ..).trans ((mean_pure ..).trans
    ((mean_lawWith_seq ..).trans (mean_lawWith_serve ..))))))
theorem right_eq : (wire Λ T N C loads F).chance N C (atRun g A) =
    (mean (runRight g A) fun r => worth laws ((wire Λ T N C loads F).last r.1 r.2.2.2.1.2) r.2.2.2.2).toReal :=
  (Env.pr_eq_mean ..).trans (congrArg _ ((mean_pure ..).trans ((mean_lawWith_seq ..).trans ((mean_pure ..).trans
    ((mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans
    ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))))))))))
theorem last_le (h : Tied Q g a b) (f) : (a.1.2[g]?.elim 0 fun y => worth laws ((wire Λ T N C loads F).last f y.2) a.2) ≤
    worth laws ((wire Λ T N C loads F).last f b.2.2.1.2) b.2.2.2 := by
  rw [h.list, List.getElem?_map]
  rcases e : b.1.2[g]? with _ | z
  · exact zero_le
  have u := (h.which z (List.mem_of_getElem? e)).2 (by rw [List.getElem?_map, e]; rfl)
  simp only [Option.map_some, Option.elim, u, Option.getD_none]
  refine (((public_last f b.2.2.1.2).run (h := ro laws) (h' := ro laws) (I := (Tabs _ _ · b.2.1 ·)) (fun z _ _ l h => ?_)
    h.tabs).mean_fst_le (fun _ _ r => r.1) ind_le_one).trans (by rw [one_mul, add_zero])
  rcases z with z | z; exacts [h.left z, nomatch l]
end Many
open Many in
theorem guess : Guess := fun Λ T N C loads E F Q A => by
  have le_one (p t) : worth (laws (Λ := Λ)) p t ≤ 1 := mean_ind_le_one ..
  have fin (g : ℕ) := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one (runRight g A)
    fun r => le_one ((wire Λ T N C loads F).last r.1 r.2.2.2.1.2) r.2.2.2.2)
  simp only [left_eq, right_eq]
  rw [← ENNReal.toReal_sum fun g _ => fin g]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun g _ => fin g) ?_
  have long : mean (runLeft A) (fun r => ind (Q < r.2.1.2.length)) ≤ 0 := by
    simpa using run_tied 0 A _ (fun _ => 0) (fun _ => ind_le_one _) fun _ _ r =>
      (ind_neg (by rw [r.2.2.list, List.length_map]; exact r.2.2.size.not_gt)).le
  refine (mean_mono _ (g' := fun r => (∑ g ∈ range Q, r.2.1.2[g]?.elim 0 fun y =>
    worth laws ((wire Λ T N C loads F).last r.1 y.2) r.2.2) + ind (Q < r.2.1.2.length)) fun r _ => ?_).trans ?_
  · by_cases l : Q < r.2.1.2.length
    · rw [ind_pos l]; exact (le_one ..).trans le_add_self
    · exact (worth_any _ _ _ _ (not_lt.1 l)).trans le_self_add
  rw [mean_add, mean_sum, nonpos_iff_eq_zero.1 long, add_zero]
  refine sum_le_sum fun g _ => ?_
  simpa only [one_mul, add_zero] using run_tied g A _ _ (fun r => by cases r.2.1.2[g]?; exacts [zero_le, le_one ..])
    fun r r' u => u.1 ▸ last_le u.2.2 r.1
end Graupel.Keygen.Links
