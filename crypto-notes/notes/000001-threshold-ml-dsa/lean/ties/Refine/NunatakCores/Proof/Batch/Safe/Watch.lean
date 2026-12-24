import Refine.NunatakCores.Proof.Batch.Safe.Pass
/-! # The coordinator finds what it reads -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe
variable {p : Profile} {o : items.Order} {A : U32} {l : Layout} {P : Plan}

/-- The replies of the places before round n are there. -/
def Heard (P : Plan) (v : ℕ → Vec) (n : ℕ) : Prop := ∀ q < P.steps.val.length, (Batch.step P q).round.val < n →
  ((Batch.step P q).mask = none → ∀ u ∈ (Batch.step P q).public, (v u.val).There) ∧ ∀ u ∈ (Batch.step P q).voids, (v u.val).There
theorem shape_zero (ring : Batch.Ring) (c : ℕ) : Shape ring (.zero ring c) := by cases ring <;> exact ⟨_, rfl⟩
theorem sum_there {ring c parts v} (hr : RingOk ring) (h : sumOf ring c parts = some v) : v.There := by
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
  have all : ∀ a ∈ l, Shape ring a := by
    clear h
    induction parts generalizing l with
    | nil => cases hl; simp
    | cons b parts ih =>
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hl
      obtain ⟨a, ha, r, hr', rfl⟩ := hl
      exact fun z m => (List.mem_cons.1 m).elim (· ▸ shape_decode hr ha) (ih r hr' z)
  have : ∀ z, Shape ring z → Shape ring (l.foldl Vec.add z) := by
    clear hl h
    induction l with
    | nil => exact fun _ => id
    | cons a l ih => exact fun z hz => ih (fun b m => all b (List.mem_cons_of_mem _ m)) _ (hz.add (all a List.mem_cons_self))
  exact (this _ (shape_zero ..)).there
theorem put_self {u : Public} {v : Vec} {x : ℕ → Vec} (h : v.There) : (put (some u) v x u.val).There := by simpa [put] using h
/-- An answer loses nothing, and puts the reply of its place. -/
theorem answer_keeps (R : Plain P) {r i : ℕ} {m a} (hq : (places P r)[i]! < P.steps.val.length) (h : answer P r m i = some a) (v : ℕ → Vec) :
    (∀ u, (v u).There → (a.keep v u).There) ∧ ((Batch.step P (places P r)[i]!).mask = none → ∀ u ∈ (Batch.step P (places P r)[i]!).public, (a.keep v u.val).There) ∧
      ∀ u ∈ (Batch.step P (places P r)[i]!).voids, (a.keep v u.val).There := by
  have S := R.steps _ hq
  unfold answer at h
  dsimp only at h
  generalize (places P r)[i]! = q at *
  split at h
  · obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 h
    have t (l) : (residuesOf l).There := by simp [residuesOf, Vec.There]
    refine ⟨fun u hu => there_put (fun _ => t _) (there_put (fun _ => k_there _) hu), fun _ u hu => ?_, fun u hu => ?_⟩
    · rw [show (Batch.step P q).public = some u from hu]; exact put_self (t _)
    · refine there_put (fun _ => t _) ?_
      rw [show (Batch.step P q).voids = some u from hu]; exact put_self (k_there _)
  · rename_i ne
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    have t : z.There := by
      split at hz
      · cases hz; unfold unpacked; dsimp only; (repeat' split) <;> simp [Vec.There, numbersOf]
      · exact sum_there (S.1.imp_right (·.imp (·.1) (·.1))) hz
    refine ⟨fun u hu => ?_, fun e u hu => ?_, fun u hu => ?_⟩
    · dsimp only; split
      · exact there_put (fun _ => t) hu
      · exact hu
    · dsimp only; rw [if_pos e, show (Batch.step P q).public = some u from hu]; exact put_self t
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hv, -⟩ := S
      obtain ⟨k, e⟩ := hv u hu
      exact absurd e (ne k)
theorem fold_keeps {α : Type} (f : α → (ℕ → Vec) → ℕ → Vec) (l : List α) (h : ∀ a ∈ l, ∀ v u, (v u).There → (f a v u).There) (v : ℕ → Vec) :
    (∀ u, (v u).There → (l.foldl (fun y a => f a y) v u).There) ∧
      ∀ a ∈ l, ∀ u, (∀ v, (f a v u).There) → (l.foldl (fun y a => f a y) v u).There := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (fun b m => h b (List.mem_cons_of_mem _ m)) (f a v)
    exact ⟨fun u t => h1 u (h a List.mem_cons_self v u t), fun b m u t => (List.mem_cons.1 m).elim (fun e => h1 u (e ▸ t v)) (h2 b · u t)⟩
theorem coordinate_heard (R : Plain P) {x : Coordinator} {m out} (h : ∀ n ∈ x.next, Heard P x.publics n)
    (e : (coordinate P x m).1 = .ok out) : ∀ n ∈ (coordinate P x m).2.next, Heard P (coordinate P x m).2.publics n := by
  unfold coordinate at e ⊢
  cases hr : x.next with
  | none => simp [hr] at e
  | some r =>
    have H := h r hr
    simp only [hr] at e ⊢
    generalize unsealed P r x.g m = m' at *
    split_ifs at e ⊢ with c1 c2 c3 c4
    · rintro n ⟨⟩ q hq lt
      dsimp only
      clear e c1 m
      rename' m' => m
      have mem {i} (hi : i < (places P r).length) := (R.mem_places c2.1 c2.2).1 (bang_mem hi)
      have ea : answers P r m = (List.range (places P r).length).filterMap (answer P r m) := by
        rw [answers, if_pos c3.1, List.takeWhile_eq_self_iff.2 fun i hi => c3.2.1 i (List.mem_range.1 hi)]
      obtain ⟨k1, k2⟩ := fold_keeps (fun a : Answer => a.keep) (answers P r m) (fun a ma v => by
        obtain ⟨i, hi, ei⟩ := List.mem_filterMap.1 (ea ▸ ma)
        exact (answer_keeps R (mem (List.mem_range.1 hi)).1 ei v).1) x.publics
      by_cases c : (Batch.step P q).round.val = r
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((R.mem_places c2.1 c2.2).2 ⟨hq, c⟩)
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (c3.2.1 i hi)
        have ma : a ∈ answers P r m := ea ▸ List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, ha⟩
        have t := answer_keeps R (mem hi).1 ha
        rw [bang hi] at t
        exact ⟨fun e u hu => k2 a ma _ fun v => (t v).2.1 e u hu, fun u hu => k2 a ma _ fun v => (t v).2.2 u hu⟩
      · exact ⟨fun e u hu => k1 _ ((H q hq (by omega)).1 e u hu), fun u hu => k1 _ ((H q hq (by omega)).2 u hu)⟩
    all_goals
      intro n hn q hq lt
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hn
      have := (R.steps q hq).2.2.2
      exact H q hq (by omega)
theorem rounded_fine (h : Lays p o A l P) {v : ℕ → Vec} {g : List ℕ}
    (t : ∀ L ∈ l.slots.val, ∀ F ∈ L.nonces, ∀ u ∈ F.g.val, (v u.val).There) : Fine (rounded p o l P v g) fun _ => True := by
  refine (each_fine (fun _ _ => True) trivial fun s hs a _ => ?_).bind fun _ _ => .pure trivial
  cases e : (slot l s).nonces with
  | none => exact .pure trivial
  | some F =>
    refine (mapM_fine (fun _ => True) fun u hu => ?_).bind fun _ _ => .pure trivial
    obtain ⟨w, mw, rfl⟩ := List.mem_map.1 hu
    obtain ⟨_, r, -⟩ := ((h.lower hs).nonces.2 F e).g.2 w mw
    exact .need ⟨r.1, t _ (slot_mem h hs) F e w mw⟩ (.pure trivial)
/-- The invariant of the coordinator. -/
def Hears (p : Profile) (w : Watching) : Prop := (∃ A, Lays p w.order A w.layout w.plan) ∧ Plain w.plan ∧
  (w.refused = false → ∀ n ∈ w.x.next, Heard w.plan w.x.publics n)
theorem hears_round {w : Watching} (h : Hears p w) (m) : Hears p (w.round m).2 := by
  refine ⟨h.1, h.2.1, fun r => ?_⟩
  simp only [Watching.round, Bool.or_eq_false_iff, Bool.not_eq_false'] at r
  cases e : (coordinate w.plan w.x m).1 with
  | error c => simp [e, Except.isOk, Except.toBool] at r
  | ok out => exact coordinate_heard h.2.1 (h.2.2 r.1) e
theorem seen_fine {M : Mat} {w : Watching} (h : Hears p w) : Fine (w.seen p M) fun _ => True := by
  obtain ⟨⟨A, L⟩, R, H⟩ := h
  unfold Watching.seen
  split
  · exact .pure trivial
  rename_i c
  simp only [not_or, Bool.not_eq_true, not_not] at c
  replace H := H c.1 _ c.2
  have up {q} (hq : q < w.plan.steps.val.length) := H q hq (by have := (R.steps q hq).2.2.2.2.1; omega)
  have no {q} (hq : q < w.plan.steps.val.length) (k : (Batch.step w.plan q).kind = .Open ∨ (Batch.step w.plan q).kind = .Sum ∨ ∃ z, (Batch.step w.plan q).kind = .Cut z) :
      (Batch.step w.plan q).mask = none := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S⟩ := R.steps q hq
    rcases k with k | k | ⟨z, k⟩ <;> rw [k] at S
    exacts [S.1.1, S.2.2.1, S.2.2.1.1]
  refine (rounded_fine L fun T mT F mF u mu => ?_).bind fun _ _ => Fine.bind (Q := fun _ => True) ?_ fun _ _ =>
    (voids_fine L (up L.difference.1.1).2).bind fun _ _ => .pure trivial
  · obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem mT
    obtain ⟨q, r, k, e⟩ := ((L.slots.2 s hs).1.nonces.2 F mF).g.2 u mu
    exact (up r.2.2.1).1 (no r.2.2.1 (.inl k)) u e
  · refine .need ⟨L.difference.2.1.1, (up L.difference.1.1).1 (no L.difference.1.1 (.inr ?_)) _ L.difference.2.2⟩ (.pure trivial)
    rw [L.difference.1.2.1]; split
    exacts [.inl rfl, .inr ⟨_, rfl⟩]

/-- The step draws from no stream. -/
def Wet {α : Type} (a : Halts α) : Prop := a ≠ .error .dry
theorem Wet.pure {α : Type} {a : α} : Wet (pure a) := fun c => by cases c
theorem Wet.bind {α β : Type} {a : Halts α} {f : α → Halts β} (h : Wet a) (hf : ∀ r, Wet (f r)) : Wet (a >>= f) := by
  cases a with
  | ok r => exact hf r
  | error e => exact fun c => h (by cases c; rfl)
theorem Wet.need {c : Prop} : Wet (Batch.need c) := by unfold Batch.need; split <;> exact fun c => by cases c
theorem Wet.foldlM {α σ : Type} {f : σ → α → Halts σ} (h : ∀ s a, Wet (f s a)) (l : List α) (s : σ) : Wet (l.foldlM f s) := by
  induction l generalizing s with
  | nil => exact .pure
  | cons a l ih => rw [List.foldlM_cons]; exact (h s a).bind ih
theorem Wet.mapM {α β : Type} {f : α → Halts β} (h : ∀ a, Wet (f a)) (l : List α) : Wet (l.mapM f) := by
  induction l with
  | nil => exact .pure
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure
theorem seen_ok {M : Mat} {w : Watching} (h : Hears p w) : ∃ e, w.seen p M = .ok e := by
  have wet : Wet (w.seen p M) := by
    unfold Watching.seen
    split
    · exact .pure
    refine Wet.bind (Wet.bind (Wet.foldlM (fun s a => ?_) _ _) fun _ => .pure) fun _ => Wet.bind (Wet.need.bind fun _ => .pure) fun _ =>
      Wet.bind ?_ fun _ => .pure
    · split
      · exact .pure
      · exact (Wet.mapM (fun _ => Wet.need.bind fun _ => .pure) _).bind fun _ => .pure
    · unfold voids
      cases w.layout.voids
      · exact .pure
      · exact Wet.need.bind fun _ => .pure
  have := (seen_fine (M := M) h).1
  revert wet this
  rcases w.seen p M with (_ | _) | e <;> intro a b
  exacts [absurd rfl a, absurd rfl b, ⟨e, rfl⟩]

end Refine.NunatakCores.Prep.Sound
