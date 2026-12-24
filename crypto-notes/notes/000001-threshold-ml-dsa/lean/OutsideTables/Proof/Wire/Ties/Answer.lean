import OutsideTables.Proof.Wire.Ties.AnswerForms
import OutsideTables.Proof.Wire.Ties.AnswerLaws
import OutsideTables.Proof.Wire.Ties.MovesLate

/-! # The last message of an Answer -/
set_option synthInstance.maxSize 4096
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_maps coupled_binds)
open MoulinTables (Name Item Fp)
open MoulinTables.Wire.Locks (each_held)
open Screens (Done Next Sums restOf rest_eq next_note)
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (j : p.Holder) (l : Listing p) (i : ℕ) (π : Pick) (v : Fp)
  (e : R.L × R.K) (B' : Board R) (K : Coarse R) (S : Side R) (F : Cells R) (y y' : p.Helper → Vec 5 Fq × Wrap R × (Bool → Word))
  (κ : p.Helper → R.Tok × (Bool → R.K)) (ρ : Fin 3 → p.Helper → Rows R)

/-- The secrets of the attempt and the rows of the position are drawn. -/
structure Scene : Prop where
  given : Given C Cs
  rel : Rel C Cs cap (strip B') K B' S F
  good : ¬ Bad S.log F
  last : Last C Cs cap B' j (.answer l i π v e)
  drawn : Drawn (strip B') K F (l.at i).attempt y y' κ
  rows : ∀ K', Grows K K' → left (rowsAt l i) K' = .pure (ρ, K')
  rows' : ∀ F', Grows F F' → right (up (rowsAt l i)) F' = .pure (ρ, F')
/-- The keepers, their tokens, and the true points of `G`. -/
abbrev who (t : p.Place) : p.Helper := p.keeper (.attempt (l.at i).attempt) t
def full (a : p.Helper) : R.Tok × (Bool → R.K) := κ a + (B'.desk.naming (l.at i).attempt.unpair.1).token (l.at i).attempt a
abbrev wz (t : p.Place) : Oracle R := .wrap (l.at i).attempt (who l i t) (full l i B' κ (who l i t)).1
abbrev cz (t : p.Place) : Oracle R := .cover (l.at i).attempt (who l i t) (full l i B' κ (who l i t)).1 ((full l i B' κ (who l i t)).2 true)
abbrev sz (b : Bool) (t : p.Place) : Oracle R := .show (l.at i).attempt (who l i t) b ((full l i B' κ (who l i t)).2 b)
/-- Values at the places of honest keepers. -/
def atHonest (G : Type) [Fintype G] [AddCommGroup G] : PMF (p.Place → G) :=
  each (p.h + 1) fun t => @ite _ (who l i t ∉ C) (propDecidable _) (unif G) (pure 0)
/-- The table holds the values `w` at the points `z` of honest keepers, and else what it held. -/
def Holding {Z G : Type} {V : Z → Type} (z : p.Place → Z) (put : (t : p.Place) → G → V (z t)) (T T' : Tab V) (w : p.Place → G) : Prop :=
  (∀ t, who l i t ∉ C → T' (z t) = some (put t (w t))) ∧ ∀ c, (∀ t, who l i t ∉ C → z t ≠ c) → T' c = T c
/-- What the step must leave. -/
def Leaving (r : (Sums R × Board R) × Coarse R) (r' : (Sums R × Board R × Side R) × Cells R) : Prop :=
  r.1.1 = r'.1.1 ∧ r'.1.2.2.log = S.log ∧ Rel C Cs cap r.1.2 r.2 r'.1.2.1 r'.1.2.2 r'.2

variable {C Cs cap j l i π v e B' K S F y y' κ ρ}
theorem Holding.grows {Z G : Type} {V : Z → Type} {z : p.Place → Z} {put : (t : p.Place) → G → V (z t)} {T T' : Tab V} {w}
    (h : Holding C l i z put T T' w) (new : ∀ t, who l i t ∉ C → T (z t) = none) : Grows T T' := fun c x k =>
  (h.2 c fun t ht e => by subst e; rw [new t ht] at k; cases k).trans k
theorem Holding.moved {Z G : Type} {V : Z → Type} {z : p.Place → Z} {put : (t : p.Place) → G → V (z t)} {T T' : Tab V} {w}
    (h : Holding C l i z put T T' w) {c} (k : T' c ≠ T c) : ∃ t, who l i t ∉ C ∧ c = z t := by
  by_contra! n; exact k (h.2 c fun t ht e => n t ht e.symm)
theorem right_seq {α β : Type} (q : Code R α) (f : α → Code R β) : right (q >>= f) F = (right q F).bind fun r => right (f r.1) r.2 := lawWith_seq ..
theorem right_map {α β : Type} (q : Code R α) (f : α → β) : right (f <$> q) F = (right q F).map fun r => (f r.1, r.2) := lawWith_map ..
theorem right_pure {α : Type} (a : α) : right (up (pure a)) F = .pure (a, F) := rfl
theorem left_seq {α β : Type} (q : Work R α) (f : α → Work R β) : left (q >>= f) K = (left q K).bind fun r => left (f r.1) r.2 := lawWith_seq ..
theorem left_map {α β : Type} (q : Work R α) (f : α → β) : left (f <$> q) K = (left q K).map fun r => (f r.1, r.2) := lawWith_map ..
theorem up_mapM {ι β : Type} (f : ι → Work R β) (L : List ι) : up (L.mapM f) = L.mapM fun t => up (f t) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.mapM_cons, up_bind, ih, up_pure]
namespace Scene
variable (s : Scene C Cs cap j l i π v e B' K S F y y' κ ρ)
include s
theorem last' : Last C Cs cap (strip B') j (.answer l i π v e) := (last_strip ..).2 s.last
theorem tok (a) : F (.inl (.tok (l.at i).attempt a)) = some (full l i B' κ a).1 := (s.drawn.2.2.2.2 a).2.2.1
theorem two (a b) : F (.inl (.two (l.at i).attempt a b)) = some ((full l i B' κ a).2 b) := ((s.drawn.2.2.2.2 a).2.2.2 b).1
theorem shut {c} (h : ∃ a, c = .tok (l.at i).attempt a ∨ ∃ b, c = .two (l.at i).attempt a b) : c ∉ S.opened := fun o => by
  have := (s.rel.opened c o).2
  obtain ⟨a, rfl | ⟨b, rfl⟩⟩ := h <;> exact (s.rel.tidy.answer_last s.last').2.1 this
theorem apart {t t'} (h : who l i t = who l i t') : t = t' := s.given.ok.keepers.1 _ h
theorem fresh {z : Oracle R} (r : Real F z) (o : (guess z).1 ∉ S.opened) (g : F (.inl (guess z).1) = some (guess z).2) :
    F (.inr (gc z)) = none ∧ B'.set z = none :=
  ⟨by_contra fun x => (s.rel.asked z x).elim (fun m => s.good ⟨_, m, g⟩) o, by_contra fun x => o (s.rel.set z x).2⟩
theorem wrap_new (t) : Real F (wz l i B' κ t) ∧ K (gc (wz l i B' κ t)) = none ∧ F (.inr (gc (wz l i B' κ t))) = none ∧ B'.set (wz l i B' κ t) = none :=
  have o := s.shut (c := (guess (wz l i B' κ t)).1) ⟨_, .inl rfl⟩
  have r : Real F (wz l i B' κ t) := s.tok _
  ⟨r, by_contra fun x => (s.rel.tidy.answer_last s.last').2.1 (s.rel.hidden _ r o x), s.fresh r o (s.tok _)⟩
theorem cover_new (t) : Real F (cz l i B' κ t) ∧ K (gc (cz l i B' κ t)) = none ∧ F (.inr (gc (cz l i B' κ t))) = none ∧ B'.set (cz l i B' κ t) = none :=
  have o := s.shut (c := (guess (cz l i B' κ t)).1) ⟨_, .inr ⟨_, rfl⟩⟩
  have r : Real F (cz l i B' κ t) := ⟨s.tok _, s.two ..⟩
  ⟨r, by_contra fun x => (s.rel.tidy.answer_last s.last').2.2 (s.rel.hidden _ r o x), s.fresh r o (s.two ..)⟩
theorem ahead_new : F (.inr (.inr (.ahead (l.at i).attempt))) = none := by_contra fun x =>
  (s.rel.ahead _ x).elim (fun ⟨a, o⟩ => s.shut ⟨a, .inr ⟨_, rfl⟩⟩ o) (s.rel.tidy.answer_last s.last').2.2
theorem tokens {K'} (g : Grows K K') : left ((strip B').tokens (l.at i).attempt) K' = .pure (full l i B' κ, K') := by
  rw [Board.tokens, left, lawWith_map]; exact (congrArg (PMF.map _) (left_drawn (g _ _ s.drawn.2.2.1))).trans (PMF.pure_map ..)

/-! ## The first board -/
/-- The streams for the wraps, from the values of `G`. -/
def lessened (C : Finset p.Helper) (l : Listing p) (i : ℕ) (y : p.Helper → Vec 5 Fq × Wrap R × (Bool → Word)) (w : p.Place → Wrap R) : p.Place → Wrap R :=
  fun t => w t - if who l i t ∈ C then 0 else (y (who l i t)).2.1
theorem wraps : ∃ fin : (p.Place → Wrap R) → Coarse R, left ((strip B').wraps C (l.at i).attempt) K =
    (atHonest C l i (Wrap R)).map (fun w => (lessened C l i y w, fin w)) ∧ ∀ w, Holding C l i (fun t => gc (wz l i B' κ t)) (fun _ => id) K (fin w) w := by
  obtain ⟨fin, law, ends⟩ := each_fresh (ν := Cell.law R) (S := fun t => who l i t ∉ C) (z := fun t => gc (wz l i B' κ t)) (put := fun _ => id)
    (μ := fun _ => unif (Wrap R)) (f := fun t => (if who l i t ∈ C then pure 0 else mine (.oracle (wz l i B' κ t)) : Work R (Wrap R))) (d := 0)
    (fun t h => by simp only [if_neg h]; exact fills_call _) (fun t h => if_pos (not_not.1 h)) (fun a b _ _ h => s.apart (by simpa using (by simpa using h : _ ∧ _).1))
    fun t _ => (s.wrap_new t).2.1
  refine ⟨fin, ?_, ends⟩
  refine (left_skip (s.tokens (.refl _)) _).trans ((left_skip (q := mine (.gifts _)) (left_drawn s.drawn.2.1) _).trans ?_)
  refine Eq.trans (congrArg (left · K) (Eq.trans (congrArg _ (funext fun t => ?_)) (each_maps (fun t (w : Wrap R) => w - if who l i t ∈ C then 0 else (y (who l i t)).2.1)
    fun t => (if who l i t ∈ C then pure 0 else mine (.oracle (wz l i B' κ t)) : Work R (Wrap R))))) ?_
  · dsimp only; split_ifs
    exacts [by rw [map_pure, sub_zero], rfl]
  · rw [left, lawWith_map, law, PMF.map_comp]; rfl
theorem first_law : ∃ fin : (p.Place → Wrap R) → Coarse R, (∀ w, Holding C l i (fun t => gc (wz l i B' κ t)) (fun _ => id) K (fin w) w) ∧
    left (before C l i (strip B') >>= fun x => rowsAt l i >>= behind C Cs cap j l i π v e (strip B') x) K =
      (atHonest C l i (Wrap R)).bind fun w => (unif (Sums R)).bind fun u => (left (after C Cs cap (strip B') (.send j (.answer l i π v e))) (fin w)).map fun r =>
        (noted Cs j l i π v e (strip B') (total C l i π v e B' κ u (lessened C l i y w) (told C Cs l i π v B' ρ) - restOf C B'.desk (.answer l i π v e) ρ), r.2) := by
  obtain ⟨fin, law, ends⟩ := s.wraps
  refine ⟨fin, ends, Eq.trans ?_ (PMF.bind_comm ..)⟩
  simp only [before, bind_assoc, pure_bind, left_sample]
  refine congrArg _ (funext fun u => ?_)
  refine (left_skip (q := hidden (.tokens _)) (left_drawn s.drawn.2.2.1) _).trans ((lawWith_seq ..).trans ?_)
  refine (congrArg (PMF.bind · _) law).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun w => ?_)))
  have g := (ends w).grows fun t _ => (s.wrap_new t).2.1
  refine (left_skip (s.rows _ g) _).trans ((left_skip (s.rows _ g) _).trans ?_)
  rw [left, lawWith_seq]; rfl
theorem told_left {K'} (g : Grows K K') : left (opened C Cs (strip B') l i π v) K' = .pure (told C Cs l i π v B' ρ, K') := by
  rw [opened, left, lawWith_map]; exact (congrArg (PMF.map _) (left_rest (s.rows _ g) _ (.open l i π v) ⟨rfl, rfl⟩)).trans (PMF.pure_map ..)
theorem after_none {K'} (g : Grows K K') (n : ¬ (v = B'.number l i π ∧ e = told C Cs l i π v B' ρ ∧ B'.Passes (l.at i).kit v)) :
    left (after C Cs cap (strip B') (.send j (.answer l i π v e))) K' = .pure ((), K') := by
  rw [after, if_pos s.last', left_skip (s.told_left g)]; exact congrArg (left · K') (if_neg n)

/-! ## The relation at the end -/
theorem leaving {T : Sums R} {M : Notes R} {fr K₂ F₂ S₂} {U : Set (Secret p)} (m : M = { B'.toNotes with set := M.set })
    (hU : ∀ c ∈ U, ∃ a, c = .tok (l.at i).attempt a ∨ ∃ b, c = .two (l.at i).attempt a b) (op : S₂.opened = S.opened ∪ U) (lg : S₂.log = S.log)
    (gK : Grows K K₂) (gF : Grows F F₂)
    (offK : ∀ c, K₂ c ≠ K c → ∃ z, c = gc z ∧ Real F z ∧ ((guess z).1 ∈ U ∨ ∃ a x, z = .wrap (l.at i).attempt a x))
    (offF : ∀ c, F₂ c ≠ F c → (∃ z, c = .inr (gc z) ∧ Real F z ∧ (guess z).1 ∈ U) ∨
      c = .inr (.inr (.ahead (l.at i).attempt)) ∧ ∃ a, .two (l.at i).attempt a true ∈ U)
    (set : ∀ z, M.set z ≠ B'.set z → Real F z ∧ (guess z).1 ∈ U)
    (new : ∀ z, Real F z → (guess z).1 ∈ U → K₂ (gc z) = (M.set z).or (F₂ (.inr (gc z))))
    (rel : ∀ a, .two (l.at i).attempt a true ∈ U → ∃ T, F₂ (.inr (.inr (.ahead (l.at i).attempt))) = some T ∧
      left ((strip B').responded C l i π v) K₂ = .pure (T, K₂)) :
    Leaving C Cs cap S (noted Cs j l i π v e (strip B') T, K₂) (((ended Cs j l i π v e B' (T, M, fr)).1, (ended Cs j l i π v e B' (T, M, fr)).2, S₂), F₂) := by
  have eq := ended_strip (Cs := Cs) (j := j) (l := l) (i := i) (π := π) (v := v) (e := e) T M fr m
  have nx : Next (strip B') (noted Cs j l i π v e (strip B') T).2 := next_note s.last'.2.1 _
  have st := (s.rel.tidy.answer_last s.last').1
  refine ⟨(congrArg Prod.fst eq :), lg, s.rel.after nx (s.rel.tidy.note s.last'.1 _) (congrArg Prod.snd eq :) ⟨l, i, π, v, e, rfl, s.last'.done _⟩
    (fun c k => ⟨?_, hU c k⟩) op lg gK gF (fun a => s.shut ⟨a, .inl rfl⟩) offK offF set new fun a k => ?_⟩
  · obtain ⟨a, rfl | ⟨b, rfl⟩⟩ := hU c k
    exacts [by rw [s.tok]; nofun, by rw [s.two]; nofun]
  · obtain ⟨T', a₁, a₂⟩ := rel a k
    refine ⟨l, i, π, v, e, T', rfl, s.last'.done _, a₁, fun B₃ K₃ x g => ?_⟩
    rw [responded_next (next_trans nx x) (st.key s.rel.tidy.inv.jobs) st]
    exact pure_later (noDraw_responded π v) a₂ g

/-! ## The middle board -/
omit s in
theorem keyed {β : Type} [Zero β] {F'} {f : p.Helper → Code R β} {x : p.Helper → β} (h : ∀ a, right (f a) F' = .pure (x a, F')) :
    right (keys C (.attempt (l.at i).attempt) f) F' = .pure (fun t => if who l i t ∉ C then x (who l i t) else 0, F') :=
  each_held fun t => by split_ifs; exacts [rfl, h _]
theorem told_right {F'} (g : Grows F F') : right (up (opened C Cs B' l i π v)) F' = .pure (told C Cs l i π v B' ρ, F') := by
  rw [opened, up_map, right, lawWith_map]; exact (congrArg (PMF.map _) (right_rest (s.rows' _ g) _ (.open l i π v) ⟨rfl, rfl⟩)).trans (PMF.pure_map ..)
theorem gifts {F'} (g : Grows F F') : right (up (mine (.gifts (l.at i).attempt))) F' = .pure (y', F') := by
  exact right_drawn (g _ _ s.drawn.2.2.2.1)
theorem streams_law : ∃ fin : (p.Place → Wrap R) → Cells R, (∀ w, Holding C l i (fun t => (.inr (gc (wz l i B' κ t)) : Fine R)) (fun _ => id) F (fin w) w) ∧
    right (up (streams C B' (l.at i).attempt fun t => if who l i t ∉ C then (full l i B' κ (who l i t)).1 else 0)) F =
      (atHonest C l i (Wrap R)).map fun w => (fun t b => ∑ t' with who l i t' ∉ C, (w t' t b - (y' (who l i t')).2.1 t b), fin w) := by
  obtain ⟨fin, law, ends⟩ := each_fresh (ν := Fine.law R) (S := fun t => who l i t ∉ C) (z := fun t => .inr (gc (wz l i B' κ t))) (put := fun _ => id)
    (μ := fun _ => unif (Wrap R)) (f := fun t => (up (if who l i t ∉ C then B'.read (.wrap (l.at i).attempt (who l i t)
      (if who l i t ∉ C then (full l i B' κ (who l i t)).1 else 0)) else pure 0) : Code R (Wrap R))) (d := 0)
    (fun t h => by rw [if_pos h, if_pos h, Notes.read, (s.wrap_new t).2.2.2]; exact fills_call _) (fun t h => by rw [if_neg h]; rfl)
    (fun a b _ _ h => s.apart (by simpa using (by simpa using h : _ ∧ _).1)) fun t _ => (s.wrap_new t).2.2.1
  refine ⟨fin, ends, ?_⟩
  rw [streams, up_bind, right_skip (s.gifts (.refl _)), up_bind, up_each, right, lawWith_seq]
  exact (congrArg (PMF.bind · _) law).trans (PMF.bind_map ..)
theorem lock_law {F'} (g : Grows F F') (u : Sums R) : right (up (lockBy C Cs j (.answer l i π v e) B' 0 u)) F' =
    (right (up (if ¬ (v = B'.number l i π ∧ e.1 = (told C Cs l i π v B' ρ).1) then pure (u, B'.toNotes, B'.released) else
      fairly C l i π v e B'.desk B'.toNotes (fun s => pure (freed B' l i π v, insert (l, i, (freed B' l i π v).isSome) s)) B'.released
        (told C Cs l i π v B' ρ) (restOf C B'.desk (.answer l i π v e) ρ) fun t => (if t ∈ univ.filter (who l i · ∉ C) then (u t).1 else 0, (u t).2))) F').map
      fun r => (ended Cs j l i π v e B' r.1, r.2) := by
  rw [lock_answer s.last, up_map, right, lawWith_map, closing_eq, up_bind]
  refine congrArg (PMF.map _) ((right_skip (right_rest (s.rows' _ g) _ (.open l i π v) ⟨rfl, rfl⟩) _).trans ?_)
  rw [up_bind]; exact right_skip (right_rest (s.rows' _ g) _ (.answer l i π v e) ⟨rfl, rfl⟩) _

/-! ## False values -/
theorem law_unfair (n : ¬ (v = B'.number l i π ∧ e.1 = (told C Cs l i π v B' ρ).1)) (r : Sums R) :
    ((atHonest C l i (Wrap R)).bind fun w => (unif (Sums R)).map fun u => total C l i π v e B' κ u (lessened C l i y w) (told C Cs l i π v B' ρ) - r) =
      unif (Sums R) := by
  have sub : (unif (Sums R)).map (· - r) = unif _ := unif_map_equiv (Equiv.subRight r)
  by_cases two : e.2 = (told C Cs l i π v B' ρ).2
  swap
  · refine Eq.trans (congrArg _ (funext fun w => Eq.trans (congrArg (PMF.map · _) (funext fun u => ?_)) sub)) (PMF.bind_const ..)
    exact congrArg (· - r) (funext fun t => by simp only [total, if_neg n, if_neg two])
  obtain ⟨t₀, h₀⟩ := s.given.keeper (.attempt (l.at i).attempt)
  let c : Wrap R := ∑ t, if who l i t ∈ C then 0 else (y (who l i t)).2.1
  have sum : (atHonest C l i (Wrap R)).map (fun w => ∑ t, lessened C l i y w t) = unif (Wrap R) := by
    rw [← unif_map_equiv (Equiv.neg (Wrap R)), ← sub_sum_unif (μ := fun t => @ite _ (who l i t ∉ C) (propDecidable _) (unif (Wrap R)) (pure 0))
      ⟨t₀, if_pos h₀⟩ c, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun w => by simp [lessened, c])
  conv_rhs => rw [← sub, ← law_entry (decide (B'.Passes (l.at i).kit v)) fun t => (honest C (.attempt (l.at i).attempt) κ t).2 (decide (B'.Passes (l.at i).kit v)),
    PMF.map_bind, ← sum]
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun u => ?_))
  rw [PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun w => congrArg PMF.pure (congrArg (· - r) (funext fun t => ?_)))
  simp only [total, if_neg n, if_pos two, Finset.sum_apply]
theorem unfair (n : ¬ (v = B'.number l i π ∧ e.1 = (told C Cs l i π v B' ρ).1)) : Coupled (Leaving C Cs cap S) 1 0
    (left (before C l i (strip B') >>= fun x => rowsAt l i >>= behind C Cs cap j l i π v e (strip B') x) K) (right (answers C Cs j l i π v e B' S) F) := by
  obtain ⟨fin, ends, law⟩ := s.first_law
  have g (w) := (ends w).grows fun t _ => (s.wrap_new t).2.1
  let T (x : (p.Place → Wrap R) × Sums R) := total C l i π v e B' κ x.2 (lessened C l i y x.1) (told C Cs l i π v B' ρ) - restOf C B'.desk (.answer l i π v e) ρ
  let μ := (atHonest C l i (Wrap R)).bind fun w => (unif (Sums R)).map (w, ·)
  have a : left (before C l i (strip B') >>= fun x => rowsAt l i >>= behind C Cs cap j l i π v e (strip B') x) K =
      μ.map fun x => (noted Cs j l i π v e (strip B') (T x), fin x.1) := by
    simp only [law, μ, PMF.map_bind, PMF.map_comp, s.after_none (g _) fun x => n ⟨x.1, congrArg _ x.2.1⟩, PMF.pure_map]; rfl
  have b : right (answers C Cs j l i π v e B' S) F = μ.map fun x => let r := ended Cs j l i π v e B' (T x, B'.toNotes, B'.released); ((r.1, r.2, S), F) := by
    have : μ.map T = unif (Sums R) := by rw [← s.law_unfair n]; simp only [μ, PMF.map_bind, PMF.map_comp]; rfl
    rw [answers, right_skip (s.told_right (.refl _)), if_neg n, right_sample, ← this, PMF.bind_map]
    refine congrArg _ (funext fun x => ?_)
    rw [comp_apply, right, lawWith_map]
    refine (congrArg (PMF.map _) (s.lock_law (.refl _) _)).trans ?_
    rw [if_pos n, up_pure, right, lawWith_pure, PMF.pure_map, PMF.pure_map]; rfl
  rw [a, b]
  refine coupled_maps _ fun x _ => s.leaving (U := ∅) rfl nofun (by simp) rfl (g _) (.refl _) (fun c k => ?_) (fun _ k => (k rfl).elim)
    (fun _ k => (k rfl).elim) nofun nofun
  obtain ⟨t, -, rfl⟩ := (ends _).moved k
  exact ⟨_, rfl, (s.wrap_new t).1, .inr ⟨_, _, rfl⟩⟩

/-! ## True values -/
omit s in
theorem mapM_same {ι β : Type} {f g : ι → Work R β} {L : List ι} (h : ∀ t ∈ L, f t = g t) : L.mapM f = L.mapM g := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.mapM_cons, List.mapM_cons, h a (by simp), ih fun t ht => h t (by simp [ht])]
theorem is_wrap {z : Oracle R} {t} (r : Real F z) (h : (guess z).1 = .tok (l.at i).attempt (who l i t)) : z = wz l i B' κ t := by
  cases z <;> cases h
  exact congrArg _ (Option.some.inj (Eq.trans (Eq.symm r) (s.tok _)))
theorem is_two {z : Oracle R} {t b} (r : Real F z) (h : (guess z).1 = .two (l.at i).attempt (who l i t) b) :
    z = sz l i B' κ b t ∨ b = true ∧ z = cz l i B' κ t := by
  cases z <;> cases h
  · exact .inl (congrArg _ (Option.some.inj (Eq.trans (Eq.symm r) (s.two ..))))
  · exact .inr ⟨rfl, congrArg₂ _ (Option.some.inj (r.1.symm.trans (s.tok _))) (Option.some.inj (r.2.symm.trans (s.two ..)))⟩
/-- The values that are set at the commitments. -/
def shown (C : Finset p.Helper) (l : Listing p) (i : ℕ) (B' : Board R) (y' : p.Helper → Vec 5 Fq × Wrap R × (Bool → Word))
    (κ : p.Helper → R.Tok × (Bool → R.K)) (b : Bool) : Notes R :=
  (univ.filter (who l i · ∉ C)).toList.foldl (fun M t => M.put (sz l i B' κ b t) ((y' (who l i t)).2.2 b)) B'.toNotes
theorem shown_at {b t} (h : who l i t ∉ C) : (shown C l i B' y' κ b).set (sz l i B' κ b t) = K (gc (sz l i B' κ b t)) :=
  (fold_at (z := sz l i B' κ b) (fun _ _ k => s.apart (by simpa using (by simpa using k : _ ∧ _).1)) _ _ (by simpa using h)).trans
    ((s.drawn.2.2.2.2 _).2.2.2 b).2.symm
omit s in
theorem shown_off {b z} (h : ∀ t, who l i t ∉ C → z ≠ sz l i B' κ b t) : (shown C l i B' y' κ b).set z = B'.set z :=
  fold_off (z := sz l i B' κ b) _ _ fun t ht => h t (by simpa using ht)
/-- With true values in both fields the tokens show, and a pass reads the streams for `y`. -/
theorem whole_law {F'} {w} (hold : Holding C l i (fun t => (.inr (gc (wz l i B' κ t)) : Fine R)) (fun _ => id) F F' w)
    (one : v = B'.number l i π ∧ e.1 = (told C Cs l i π v B' ρ).1) (two : e.2 = (told C Cs l i π v B' ρ).2) (u : Sums R) (r : Sums R) :
    let b := decide (B'.Passes (l.at i).kit v); let part := (B'.desk.naming (l.at i).attempt.unpair.1).token (l.at i).attempt
    let T := total C l i π v e B' κ u (lessened C l i y fun t => if who l i t ∉ C then w t else 0) (told C Cs l i π v B' ρ) - r
    let s' := insert (l, i, b) B'.released; let M := shown C l i B' y' κ b
    right (up (fairly C l i π v e B'.desk B'.toNotes (fun s => pure (freed B' l i π v, insert (l, i, (freed B' l i π v).isSome) s)) B'.released
      (told C Cs l i π v B' ρ) r fun t => (if t ∈ univ.filter (who l i · ∉ C) then
        (if who l i t ∉ C then (full l i B' κ (who l i t)).1 else 0) - (part (who l i t)).1 else 0,
        if who l i t ∉ C then update (u t).2 b ((if who l i t ∉ C then (full l i B' κ (who l i t)).2 b else 0) - (part (who l i t)).2 b +
          ∑ t' with who l i t' ∉ C, (w t' t b - (y' (who l i t')).2.1 t b)) else (u t).2))) F' =
    right (up (match freed B' l i π v, (univ.filter (who l i · ∉ C)).toList with
      | some z, t₀ :: ts => do
        let V : List (Vec 5 Fq) ← ts.mapM fun t => mine (.oracle (cz l i B' κ t)); let r' : Vec 5 Fq ← rest C B'.desk (.respond l i π v)
        let A : Vec 5 Fq ← mine (.ahead (l.at i).attempt)
        pure (T, M.put (cz l i B' κ t₀) (z - r' - A - ∑ a ∈ p.wide (l.at i).attempt \ C, (y' a).1 - V.sum), s')
      | _, _ => pure (T, M, s'))) F' := by
  intro b part T s' M
  have g : Grows F F' := hold.grows fun t _ => (s.wrap_new t).2.2.1
  have hb : (freed B' l i π v).isSome = b := by simp only [freed, b]; split_ifs with c <;> simp [c]
  generalize hu : (fun t => (if t ∈ univ.filter (who l i · ∉ C) then
        (if who l i t ∉ C then (full l i B' κ (who l i t)).1 else 0) - (part (who l i t)).1 else 0,
        if who l i t ∉ C then update (u t).2 b ((if who l i t ∉ C then (full l i B' κ (who l i t)).2 b else 0) - (part (who l i t)).2 b +
          ∑ t' with who l i t' ∉ C, (w t' t b - (y' (who l i t')).2.1 t b)) else (u t).2) : Sums R) = u₀
  let under (t : p.Place) : R.K := ∑ t' with who l i t' ∉ C, ((if t' ∈ univ.filter (who l i · ∉ C) then w t' else 0) t b - (y' (who l i t')).2.1 t b)
  have und (t) : under t = ∑ t' with who l i t' ∉ C, (w t' t b - (y' (who l i t')).2.1 t b) := sum_congr rfl fun t' h => by rw [if_pos h]
  have a₁ (t) (h : t ∈ univ.filter (who l i · ∉ C)) : (u₀ t).1 + (part (who l i t)).1 = (full l i B' κ (who l i t)).1 := by
    rw [← hu]; simp only [if_pos h, if_pos (mem_filter.1 h).2, sub_add_cancel]
  have a₂ (t) (h : t ∈ univ.filter (who l i · ∉ C)) :
      (if t ∈ univ.filter (who l i · ∉ C) then (u₀ t).2 else update (u₀ t).2 b (under t)) b - under t + (part (who l i t)).2 b = (full l i B' κ (who l i t)).2 b := by
    rw [if_pos h, ← hu, und]; simp only [if_pos (mem_filter.1 h).2, update_self]; abel
  have a₃ : (fun t => ((u₀ t).1, if t ∈ univ.filter (who l i · ∉ C) then (u₀ t).2 else update (u₀ t).2 b (under t))) - r = T := by
    have sum (t) : ∑ t', lessened C l i y (fun t => if who l i t ∉ C then w t else 0) t' t b = under t := by
      rw [und, sum_filter]
      refine sum_congr rfl fun t' _ => ?_
      by_cases c : who l i t' ∈ C <;> simp [lessened, c, (s.drawn.2.2.2.2 (who l i t')).2.1]
    refine congrArg (· - r) (funext fun t => ?_)
    simp only [total, if_pos one, if_pos two, ← hu, ← und, honest, mem_filter, mem_univ, true_and]
    erw [sum]
    by_cases c : who l i t ∈ C <;> simp [c, full, part, b]
  have wr : right (up (each (p.h + 1) fun t => (if t ∈ univ.filter (who l i · ∉ C) then
      B'.read (.wrap (l.at i).attempt (who l i t) ((u₀ t).1 + (part (who l i t)).1)) else pure 0 : Work R (Wrap R)))) F' =
      .pure (fun t => if t ∈ univ.filter (who l i · ∉ C) then w t else 0, F') := by
    rw [up_each]
    refine each_held fun t => ?_
    split_ifs with h
    · rw [a₁ t h, Notes.read, (s.wrap_new t).2.2.2]; exact right_drawn (hold.1 t (mem_filter.1 h).2)
    · rfl
  have hM : (univ.filter (who l i · ∉ C)).toList.foldl (fun M t => M.put (.show (l.at i).attempt (who l i t) b
      ((if t ∈ univ.filter (who l i · ∉ C) then (u₀ t).2 else update (u₀ t).2 b (under t)) b - under t + (part (who l i t)).2 b)) ((y' (who l i t)).2.2 b))
      B'.toNotes = M := List.foldl_ext _ _ _ fun M t h => by rw [a₂ t (mem_toList.1 h)]
  rw [fairly, if_neg (not_not.2 two), pure_bind]
  dsimp only
  rw [hb, up_bind, right_skip (s.gifts g), up_bind]
  refine (right_skip wr _).trans ?_
  erw [hM, a₃]
  have all : ∀ t ∈ (univ.filter (who l i · ∉ C)).toList, t ∈ univ.filter (who l i · ∉ C) := fun _ => mem_toList.1
  generalize (univ.filter (who l i · ∉ C)).toList = L at all ⊢
  rcases hz : freed B' l i π v with _ | z
  · rfl
  rcases L with _ | ⟨t₀, ts⟩
  · rfl
  have bt : b = true := by rw [← hb, hz]; rfl
  have pt (t) (h : t ∈ t₀ :: ts) : Oracle.cover (l.at i).attempt (who l i t) ((u₀ t).1 + (part (who l i t)).1)
      ((if t ∈ univ.filter (who l i · ∉ C) then (u₀ t).2 else update (u₀ t).2 b (under t)) b - under t + (part (who l i t)).2 b) = cz l i B' κ t := by
    rw [a₁ t (all t h), a₂ t (all t h), bt]
  refine congrArg (fun q => right (up q) F') (congrArg₂ _ (mapM_same fun t ht => ?_) (funext fun V => bind_congr fun r' => bind_congr fun A => ?_))
  · have := pt t (by simp [ht])
    injection this with _ _ x₁ x₂
    erw [x₁, x₂]
    rw [Notes.read, shown_off fun _ _ k => (by cases k)]; erw [(s.cover_new t).2.2.2]; rfl
  · have := pt t₀ (by simp)
    injection this with _ _ x₁ x₂
    erw [x₁, x₂]
theorem fair (one : v = B'.number l i π ∧ e.1 = (told C Cs l i π v B' ρ).1) : Coupled (Leaving C Cs cap S) 1 0
    (left (before C l i (strip B') >>= fun x => rowsAt l i >>= behind C Cs cap j l i π v e (strip B') x) K) (right (answers C Cs j l i π v e B' S) F) := by
  obtain ⟨fin, ends, law⟩ := s.first_law
  obtain ⟨fin', ends', law'⟩ := s.streams_law
  have g (w) := (ends w).grows fun t _ => (s.wrap_new t).2.1
  have g' (w) := (ends' w).grows fun t _ => (s.wrap_new t).2.2.1
  rw [law, answers, right_skip (s.told_right (.refl _)), if_pos one, 
    right_skip (keyed (f := fun a => key (.tok _ a)) (x := fun a => (full l i B' κ a).1) fun a => right_drawn (s.tok a)), right_seq]
  erw [law']
  rw [PMF.bind_map]
  refine coupled_binds _ fun w hw => ?_
  rw [comp_apply]
  erw [right_sample]
  rw [← unif_second (X := R.Tok) (Y := Bool → R.K), PMF.bind_map]
  refine coupled_binds _ fun u _ => ?_
  have zero : (fun t => if who l i t ∉ C then w t else 0) = w := by
    rw [atHonest, each_mask, PMF.mem_support_map_iff] at hw
    obtain ⟨w, -, rfl⟩ := hw
    funext t; by_cases c : who l i t ∈ C <;> simp [c]
  have wK {c} (k : fin w c ≠ K c) {U : Set (Secret p)} : ∃ z, c = gc z ∧ Real F z ∧ ((guess z).1 ∈ U ∨ ∃ a x, z = .wrap (l.at i).attempt a x) :=
    let ⟨t, _, x⟩ := (ends w).moved k; ⟨_, x, (s.wrap_new t).1, .inr ⟨_, _, rfl⟩⟩
  have wF {c} (k : fin' w c ≠ F c) : ∃ z, c = .inr (gc z) ∧ Real F z ∧ (guess z).1 ∈ named C (.attempt (l.at i).attempt) (.tok (l.at i).attempt) :=
    let ⟨t, h, x⟩ := (ends' w).moved k; ⟨_, x, (s.wrap_new t).1, t, h, rfl⟩
  by_cases two : e.2 = (told C Cs l i π v B' ρ).2
  swap
  · rw [s.after_none (g w) fun x => two (congrArg _ x.2.1), PMF.pure_map, comp_apply, if_neg two, right_map]
    erw [s.lock_law (g' w)]
    rw [if_neg (not_not.2 one), fairly, if_pos two, right_pure, PMF.pure_map, PMF.pure_map]
    have hT : (fun t => (if t ∈ univ.filter (who l i · ∉ C) then (if who l i t ∉ C then (full l i B' κ (who l i t)).1 else 0) -
        ((B'.desk.naming (l.at i).attempt.unpair.1).token (l.at i).attempt (who l i t)).1 else 0, (u t).2) : Sums R) =
        total C l i π v e B' κ u (lessened C l i y w) (told C Cs l i π v B' ρ) := funext fun t => by
      by_cases c : who l i t ∈ C <;> simp [total, one.2, ← one.1, two, honest, c, full]
    erw [hT]
    refine Coupled.pure (s.leaving (U := named C (.attempt (l.at i).attempt) (.tok (l.at i).attempt)) rfl (fun _ ⟨_, _, x⟩ => ⟨_, .inl x⟩) rfl rfl (g w) (g' w)
      (fun c k => wK k) (fun c k => .inl (wF k)) (fun _ k => (k rfl).elim) (fun z r ⟨t, h, x⟩ => ?_) (fun _ ⟨_, _, x⟩ => nomatch x))
    obtain rfl := s.is_wrap r x
    rw [(s.wrap_new t).2.2.2]; exact ((ends w).1 t h).trans ((ends' w).1 t h).symm
  rw [comp_apply, if_pos two, right_skip (keyed (f := fun a => key (.two _ a _)) (x := fun a => (full l i B' κ a).2 _) fun a => right_drawn (g' w _ _ (s.two a _))),
    right_map]
  erw [s.lock_law (g' w)]
  rw [if_neg (not_not.2 one)]
  erw [s.whole_law (ends' w) one two u]
  rw [zero]
  generalize hT : total C l i π v e B' κ u (lessened C l i y w) (told C Cs l i π v B' ρ) - restOf C B'.desk (.answer l i π v e) ρ = T
  generalize hb : decide (B'.Passes (l.at i).kit v) = b
  let U := named C (.attempt (l.at i).attempt) (.tok (l.at i).attempt) ∪ named C (.attempt (l.at i).attempt) (.two (l.at i).attempt · b)
  have hU : ∀ c ∈ U, ∃ a, c = .tok (l.at i).attempt a ∨ ∃ b, c = .two (l.at i).attempt a b := by
    rintro c (⟨_, _, x⟩ | ⟨_, _, x⟩)
    exacts [⟨_, .inl x⟩, ⟨_, .inr ⟨_, x⟩⟩]
  have sets (z) (k : (shown C l i B' y' κ b).set z ≠ B'.set z) : Real F z ∧ (guess z).1 ∈ U := by
    obtain ⟨t, h, rfl⟩ : ∃ t, who l i t ∉ C ∧ z = sz l i B' κ b t := by by_contra! n; exact k (shown_off n)
    exact ⟨s.two .., .inr ⟨t, h, rfl⟩⟩
  have shows (t) (h : who l i t ∉ C) {K₂} (k : Grows K K₂) {o} : K₂ (gc (sz l i B' κ b t)) = ((shown C l i B' y' κ b).set (sz l i B' κ b t)).or o := by
    have := ((s.drawn.2.2.2.2 (who l i t)).2.2.2 b).2
    rw [s.shown_at h]; erw [this, k _ _ this]; rfl
  have wraps (t) (h : who l i t ∉ C) : (shown C l i B' y' κ b).set (wz l i B' κ t) = none := (shown_off fun _ _ k => by cases k).trans (s.wrap_new t).2.2.2
  by_cases pass : B'.Passes (l.at i).kit v
  swap
  · obtain rfl : b = false := by simpa [pass] using hb.symm
    rw [s.after_none (g w) fun x => pass x.2.2, PMF.pure_map, freed, if_neg pass, right_pure, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure (s.leaving (U := U) (fold_rest ..) hU (Set.union_assoc ..) rfl (g w) (g' w) (fun c k => wK k)
      (fun c k => .inl ((wF k).imp fun _ x => ⟨x.1, x.2.1, .inl x.2.2⟩)) sets ?_ ?_)
    · rintro z r (⟨t, h, x⟩ | ⟨t, h, x⟩)
      · obtain rfl := s.is_wrap r x
        rw [wraps t h]; exact ((ends w).1 t h).trans ((ends' w).1 t h).symm
      · obtain rfl | ⟨⟨⟩, -⟩ := s.is_two r x
        exact shows t h (g w)
    · rintro a (⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩)
  obtain rfl : b = true := by simpa [pass] using hb.symm
  have all : ∀ t, t ∈ (univ.filter (who l i · ∉ C)).toList ↔ who l i t ∉ C := by simp
  have nodup := nodup_toList (univ.filter (who l i · ∉ C))
  have sums (V : p.Place → Vec 5 Fq) (z : ∀ t, who l i t ∈ C → V t = 0) : ((univ.filter (who l i · ∉ C)).toList.map V).sum = ∑ t, V t := by
    rw [sum_map_toList, sum_filter]; exact sum_congr rfl fun t _ => by split_ifs with c; exacts [(z t c).symm, rfl]
  rw [freed, if_pos pass]
  generalize (univ.filter (who l i · ∉ C)).toList = L at all nodup sums ⊢
  obtain _ | ⟨t₀, ts⟩ := L
  · obtain ⟨t, h⟩ := s.given.keeper (.attempt (l.at i).attempt); exact nomatch (all t).2 h
  obtain ⟨n₀, nd⟩ := List.nodup_cons.1 nodup
  have cK (t) : fin w (gc (cz l i B' κ t)) = none := ((ends w).2 _ fun _ _ k => by cases k).trans (s.cover_new t).2.1
  have cF (t) : fin' w (.inr (gc (cz l i B' κ t))) = none := ((ends' w).2 _ fun _ _ k => by cases k).trans (s.cover_new t).2.2.1
  have inj {a b} (h : cz l i B' κ a = cz l i B' κ b) : a = b := s.apart (by simpa using (by simpa using h : _ ∧ _).1)
  obtain ⟨last, lawV, endsV⟩ := each_fresh (ν := Cell.law R) (S := fun t => who l i t ∉ C) (z := fun t => gc (cz l i B' κ t)) (put := fun _ => id)
    (μ := fun _ => unif (Vec 5 Fq)) (f := fun t => (if who l i t ∈ C then pure 0 else mine (.oracle (cz l i B' κ t)) : Work R (Vec 5 Fq))) (d := 0)
    (fun t h => by simp only [if_neg h]; exact fills_call _) (fun t h => if_pos (not_not.1 h)) (fun a b _ _ h => inj (by simpa using h)) fun t _ => cK t
  let c := B'.response (l.at i).attempt π.chal - restOf C B'.desk (.respond l i π v) ρ - ∑ a ∈ p.wide (l.at i).attempt \ C, (y a).1
  have holdV (V) : Holding C l i (fun t => gc (cz l i B' κ t)) (fun _ => id) (fin w) (last V) V := endsV V
  have gV (V) : Grows (fin w) (last V) := (holdV V).grows fun t _ => cK t
  have resp : left ((strip B').responded C l i π v) (fin w) = (atHonest C l i (Vec 5 Fq)).map fun V => (c - ∑ t, V t, last V) := by
    refine (left_skip (s.tokens (g w)) _).trans ((left_skip (q := mine (.gifts _)) (left_drawn (g w _ _ s.drawn.2.1)) _).trans
      ((left_skip (left_rest (s.rows _ (g w)) _ (.respond l i π v) ⟨rfl, rfl⟩) _).trans ((left_seq ..).trans ?_)))
    exact (congrArg (PMF.bind · _) lawV).trans (PMF.bind_map ..)
  let q : Code R (List (Vec 5 Fq)) := ts.mapM fun t => id <$> call (R := Fine.Val R) (.inr (gc (cz l i B' κ t)))
  have leaves {r} (hr : r ∈ (right q (fin' w)).support) := mapM_leaves (ν := Fine.law R) (fun t => (.inr (gc (cz l i B' κ t)) : Fine R)) (fun _ => id) ts hr
  have aF {r} (hr : r ∈ (right q (fin' w)).support) : r.2 (.inr (.inr (.ahead (l.at i).attempt))) = none :=
    ((leaves hr).2.2 _ fun _ _ k => by cases k).trans (((ends' w).2 _ fun _ _ k => by cases k).trans s.ahead_new)
  let μ := (right q (fin' w)).bind fun r => (unif (Vec 5 Fq)).map (r, ·)
  have laws : (atHonest C l i (Vec 5 Fq)).map (fun V => (ts.map V, c - ∑ t, V t)) = μ.map fun x => (x.1.1, x.2) := by
    rw [atHonest, law_covers _ ((all t₀).1 (by simp)) n₀ fun t ht => (all t).1 (by simp [ht]),
      ← mapM_fresh (ν := Fine.law R) (fun t => (.inr (gc (cz l i B' κ t)) : Fine R)) (fun _ => id) (fun _ => PMF.map_id _) ts
        (nd.imp fun h k => h (inj (by simpa using k))) fun t _ => cF t, PMF.bind_map]
    simp only [μ, PMF.map_bind, PMF.map_comp]; rfl
  have hq : up (ts.mapM fun t => (mine (.oracle (cz l i B' κ t)) : Work R (Vec 5 Fq))) = q := by
    simp only [q, id_map]; exact up_mapM ..
  rw [after, if_pos s.last', left_skip (s.told_left (g w))]
  erw [if_pos ⟨one.1, Prod.ext one.2 two, pass⟩]
  rw [left_map, resp, PMF.map_comp, PMF.map_comp]
  dsimp only
  rw [up_bind, hq, right_seq, bind_support (g := fun r => (unif (Vec 5 Fq)).map fun A => ((T, (shown C l i B' y' κ true).put (cz l i B' κ t₀)
      (B'.response (l.at i).attempt π.chal - restOf C B'.desk (.respond l i π v) ρ - A - ∑ a ∈ p.wide (l.at i).attempt \ C, (y' a).1 - r.1.sum),
      insert (l, i, true) B'.released), @update (Fine R) (fun c => Option (Fine.Val R c)) (fun _ _ => propDecidable _) r.2 (.inr (.inr (.ahead (l.at i).attempt))) (some A))) fun r hr => by
    rw [up_bind, right_skip (right_rest (s.rows' _ ((g' w).trans (grows_of_run hr))) _ (.respond l i π v) ⟨rfl, rfl⟩), up_bind, up_own, right_seq, right,
      lawWith_call, ro_none _ (aF hr), PMF.bind_map]; rfl]
  have : ∀ {β : Type} (f : List (Vec 5 Fq) × Cells R → Vec 5 Fq → β), ((right q (fin' w)).bind fun r => (unif (Vec 5 Fq)).map (f r)) = μ.map fun x => f x.1 x.2 := by
    intro β f; simp only [μ, PMF.map_bind, PMF.map_comp]; rfl
  rw [this, PMF.map_comp, PMF.map_comp]
  refine Coupled.map ((coupled_of_laws laws).mono ?_ le_rfl le_rfl)
  rintro V ⟨r, A⟩ ⟨eq, hV, hr⟩
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj eq
  have hr : r ∈ (right q (fin' w)).support := by
    obtain ⟨r', h, k⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨_, -, k⟩ := (PMF.mem_support_map_iff ..).1 k
    cases k; exact h
  have zV (t) (h : who l i t ∈ C) : V t = 0 := by
    rw [atHonest, each_mask, PMF.mem_support_map_iff] at hV
    obtain ⟨V, -, rfl⟩ := hV
    exact if_neg (not_not.2 h)
  obtain ⟨l₁, l₂, l₃⟩ := leaves hr
  have gr := grows_of_run hr
  have up' {x : Fine R} (n : x ≠ .inr (.inr (.ahead (l.at i).attempt))) (A) :
    @update (Fine R) (fun c => Option (Fine.Val R c)) (fun _ _ => propDecidable _) r.2 (.inr (.inr (.ahead (l.at i).attempt))) A x = r.2 x := by convert update_of_ne n A r.2
  have put (z) (n : z ≠ cz l i B' κ t₀) (x) : ((shown C l i B' y' κ true).put (cz l i B' κ t₀) x).set z = (shown C l i B' y' κ true).set z := update_of_ne n ..
  simp only [comp_apply]
  refine s.leaving (U := U) (by rw [Notes.put, shown, fold_rest]) hU (Set.union_assoc ..) rfl ((g w).trans (gV V))
    (((g' w).trans gr).trans (by convert Grows.fresh (aF hr) _)) (fun x k => ?_) (fun x k => ?_) (fun z k => ?_) ?_ fun _ _ => ⟨c - ∑ t, V t, by simp, ?_⟩
  · by_cases m : last V x = fin w x
    · exact wK (m ▸ k)
    · obtain ⟨t, h, rfl⟩ := (holdV V).moved m
      exact ⟨_, rfl, (s.cover_new t).1, .inl (.inr ⟨t, h, rfl⟩)⟩
  · by_cases m : x = .inr (.inr (.ahead (l.at i).attempt))
    · exact .inr ⟨m, _, .inr ⟨t₀, (all t₀).1 (by simp), rfl⟩⟩
    rw [up' m] at k
    by_cases m' : r.2 x = fin' w x
    · exact .inl ((wF (m' ▸ k)).imp fun _ x => ⟨x.1, x.2.1, .inl x.2.2⟩)
    · obtain ⟨t, h, rfl⟩ : ∃ t ∈ ts, x = .inr (gc (cz l i B' κ t)) := by by_contra! n; exact m' (l₃ x n)
      exact .inl ⟨_, rfl, (s.cover_new t).1, .inr ⟨t, (all t).1 (by simp [h]), rfl⟩⟩
  · by_cases m : z = cz l i B' κ t₀
    · exact m ▸ ⟨(s.cover_new t₀).1, .inr ⟨t₀, (all t₀).1 (by simp), rfl⟩⟩
    · exact sets z (put z m _ ▸ k)
  · rintro z real (⟨t, h, x⟩ | ⟨t, h, x⟩)
    · obtain rfl := s.is_wrap real x
      rw [put (wz l i B' κ t) nofun, wraps t h, up' (x := .inr (gc (wz l i B' κ t))) nofun]; exact (gV V _ _ ((ends w).1 t h)).trans (gr _ _ ((ends' w).1 t h)).symm
    obtain rfl | ⟨-, rfl⟩ := s.is_two real x
    · rw [put (sz l i B' κ true t) nofun]; exact shows t h ((g w).trans (gV V))
    rw [(endsV V).1 t h]
    rcases List.mem_cons.1 ((all t).2 h) with rfl | m
    · have Y : ∑ a ∈ p.wide (l.at i).attempt \ C, (y' a).1 = ∑ a ∈ p.wide (l.at i).attempt \ C, (y a).1 := sum_congr rfl fun a _ => (s.drawn.2.2.2.2 a).1
      have e₂ : r.1 = ts.map V := e₁.symm
      simp only [Notes.put, update_self, Option.some_or, e₂, ← sums V zV, List.map_cons, List.sum_cons, Y, c, id]
      exact congrArg some (by abel)
    · rw [put _ fun k => n₀ (inj k ▸ m), shown_off fun _ _ k => (by cases k), (s.cover_new t).2.2.2, up' (x := .inr (gc (cz l i B' κ t))) nofun]
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (l₂ t m)
      have := List.map_inj_left.1 (e₁.trans l₁) t m
      rw [hx, id, this, valueAt, hx]; rfl
  · exact pure_of_run (noDraw_responded π v) (T := fin w) (r := (c - ∑ t, V t, last V))
      (resp ▸ (PMF.mem_support_map_iff ..).2 ⟨V, hV, rfl⟩ : _ ∈ (left ((strip B').responded C l i π v) (fin w)).support) (.refl _)
end Scene

theorem swapAnswer (touching : Touch) : SwapAnswer := by
  rintro p R C Cs cap j (_ | _ | _ | ⟨l, i, π, v, e⟩ | _) given ⟨⟩ B K B' S F h nb last
  obtain rfl := h.board
  have st := (h.tidy.answer_last last).1
  rw [first_answer last, second_answer ((last_strip ..).1 last)]
  refine (touching p R C Cs cap _ K B' S F (.attempt _) h (stands_job st)).bind ?_
  rintro - K - F nb ⟨h, ⟨y, y', κ, drawn⟩, -⟩
  let A : Cell R → Prop | .inr (.rows _) => True | _ => False
  have nd : NoDraw (rowsAt l i : Work R _) := noDraw_each fun _ => noDraw_call _
  have rd : MoulinCores.Wire.Locks.Reads A (rowsAt l i : Work R _) := MoulinTables.Wire.Locks.reads_each fun _ => ⟨trivial, fun _ => trivial⟩
  have rb : MoulinCores.Wire.Locks.Reads (¬ A ·) (before C l i (strip B')) := fun _ => ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ =>
    (MoulinTables.Wire.Locks.reads_each fun _ => by dsimp only; split_ifs; exacts [trivial, ⟨id, fun _ => trivial⟩]).bind fun _ => trivial⟩⟩⟩
  have nd' : NoDraw (up (rowsAt l i : Work R _)) := by rw [rowsAt, up_each]; exact noDraw_each fun _ => noDraw_call _
  have early : right (answers C Cs j l i π v e B' S) F = right (up (rowsAt l i) >>= fun _ => answers C Cs j l i π v e B' S) F := by
    have : ∃ f, answers C Cs j l i π v e B' S = up (rowsAt l i) >>= f := ⟨_, by rw [answers, opened, rest_eq, up_map, up_map, bind_map_left, bind_map_left]; rfl⟩
    obtain ⟨f, hf⟩ := this
    rw [hf, right_seq, right_seq]
    exact bind_support fun r hr => (right_skip (pure_of_run nd' hr (.refl _)) f).symm
  unfold Until
  rw [left, early_read rb rd nd, early]
  have one : Until S.log (rowsAt l i) K (up (rowsAt l i)) F fun a K₁ b F₁ => a = b ∧ Alike C Cs cap (strip B') B' S K F K₁ F₁ :=
    read_each h nb fun g K₁ F₁ _ a => (read_own a.1 (z := .rows _) trivial).mono fun _ _ _ _ _ e => ⟨e.1, e.2.2⟩
  rw [lawWith_seq, right_seq]
  refine MoulinCores.coupled_seq (coupled_supports one) ?_
  rintro ⟨ρ, K₁⟩ ⟨ρ', F₁⟩ ⟨k, hK, hF⟩
  by_cases b : Bad S.log F₁
  · exact Coupled.of_forall _ fun _ hr _ => .inl (b.imp fun _ g => ⟨g.1, grows_of_run hr _ _ g.2⟩)
  obtain ⟨rfl, a⟩ := k.resolve_left b
  obtain ⟨y, y', κ, drawn⟩ := Touched.grow (y := .attempt _) a.2.1 a.2.2.1 ⟨y, y', κ, drawn⟩
  have s : Scene C Cs cap j l i π v e B' K₁ S F₁ y y' κ ρ :=
    ⟨given, a.1, b, (last_strip ..).1 last, drawn, fun _ g => pure_of_run nd hK g, fun _ g => pure_of_run nd' hF g⟩
  exact ((Classical.em _).elim s.fair s.unfair).mono (fun _ _ => .inr) le_rfl le_rfl

end OutsideTables.Wire.Ties
