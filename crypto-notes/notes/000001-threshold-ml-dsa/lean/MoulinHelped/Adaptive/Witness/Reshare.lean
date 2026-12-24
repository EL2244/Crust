import MoulinHelped.Adaptive.Witness.InBatchPath
import MoulinHelped.Adaptive.Witness.Midway
import MoulinHelped.Adaptive.Witness.ReshareCarry
import MoulinHelped.Adaptive.Witness.ReshareRun
/-! # Falls inside and after a resharing from T parties -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness.Reshare
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X Finds)
open MoulinHelped.Correct (Tables)
open MoulinHelped.Witness (PathN numberedS)
open MoulinHelped.Witness.Handover (pair_ok olds all5 T₁ Made keyed handed)

abbrev six : Setup := ⟨6, 64, 64, 64, 64, 32, fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
theorem six_fit : six.Fit := (tie_ok (G := six) (C := ∅)).2 pair_ok
theorem new : six.members 1 = {3, 4, 5} := by decide
def flatAt (v : Vals) (m : ℕ) : Vals := if m = 0 then v else 0
theorem curve_flat (v : Vals) (x : ℕ) : curve 1 (flatAt v) x = v := by simp [curve, flatAt]
variable {g : Tables} {s : Pair} {key c} {w : MoulinHelped.World (six.static ∅)} {st : MoulinHelped.State (six.static ∅)}
theorem holds_old (rng : InRange s) (hk : Made g 0 s key c w st) {x : MoulinHelped.State (six.static ∅)} {y : Stand six}
    (h : st.reports ⊆ x.reports ∧ st.stored ⊆ x.stored) (e : (static y).2 = MoulinHelped.State.up (G := six) (C := ∅) x) : HoldsBut g y ∅ key.up s c := by
  refine ⟨⟨rng, hk.image⟩, hk.zero, fun j hj => ?_⟩
  rw [sdiff_empty, show key.up.committee = 0 from hk.home] at hj
  rw [show y.s.reports = _ from congrArg (·.reports) e, show y.s.stored = _ from congrArg (·.stored) e]
  exact ⟨List.mem_map.2 ⟨_, h.1 (hk.held j hj).1, rfl⟩, List.mem_map.2 ⟨_, h.2 (hk.held j hj).2, rfl⟩⟩
/-- The new shares are the key itself with its tags. -/
theorem tagged_new (hk : Made g 0 s key c w st) : Tagged Class.c32.row s (flatAt (cut (5912, 2608) (c 0)) 0) :=
  ⟨(cut_cut _ _ _).trans hk.zero.1, show MoulinHelped.TrueTags (cut (5912, 2608) (c 0)) by rw [hk.zero.2.eq]; exact (MoulinHelped.withTags_parts _ _ _).2.2.2.2.2⟩
theorem unit_tag (hk : Made g 0 s key c w st) : IsUnit (tagKey (c 0)) := (show tagKey (c 0) = 1 from hk.tag) ▸ isUnit_one
theorem run (g : Tables) (s : Pair) (rng : InRange s) (hb : bits Class.c32.row s = (true, true)) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2) :
    ∃ key c w st w₁ w' s₁ no I D₀, Made g 0 s key c w st ∧ MoulinHelped.Witness.Handover.Cut g key c n st w w₁ w' s₁ no I D₀ := by
  obtain ⟨key, c, w, st, hk⟩ := keyed pair_ok rfl (ρ := 0) ⟨subset_rfl, ⟨0, by decide⟩, (by decide : 3 ≤ #(six.members 0)), trivial⟩
    (by decide) (by decide) g rng hb
  obtain ⟨w₁, w', s₁, no, I, D₀, h⟩ := handed hk h1 h2
  exact ⟨key, c, w, st, w₁, w', s₁, no, I, D₀, hk, h⟩
theorem task_ok {key : KeyInfo} (home : key.committee = 0) : (Task.reshare olds key 1 : Task six).Ok :=
  ⟨by show olds ⊆ six.members key.committee; rw [home]; decide, ⟨0, (by decide : (0 : Party six) ∈ olds)⟩, (by decide : 2 ≤ #olds), by rw [home]; decide, rfl, by rw [new]; decide⟩
theorem shut {G : Setup} {C : Finset (Party G)} {z z' xs} (h : PathN (G := G.static C) g z xs z') :
    ∀ x ∈ xs.map (MoulinHelped.Move.up (G := G) (C := C)), ∀ c ts m, x ≠ .online (.sign c ts m) ∧ ∀ v, x ≠ .online (.fastSign c ts m v) := fun x m c ts msg => by
  obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
  refine ⟨fun q => ?_, fun v q => ?_⟩ <;> rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> cases q
  exacts [(h.2 _ m' _ _ _).1 rfl, (h.2 _ m' _ _ _).2 _ rfl]
theorem unnamed {w : MoulinHelped.World (six.static ∅)} (hn : ∀ b ∈ w.runs, b.own.1.named = fun _ => none) :
    ∀ a ∈ (MoulinHelped.World.up (G := six) (C := ∅) w).runs, a.own.1.named = fun _ => none := fun a ha => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  funext j; exact congrArg (Option.map upPair) (congrFun (hn b hb) j)
theorem key_counts {G : Setup} {g : Tables} {z : Stand G} {no : ℕ} {y} {s : Pair} (h : z.s.stored[no]? = some y) (hy : y.1 ∉ z.fallen) (hc : z.Capped)
    (hs : Finds (g (Ora.a y.2.1.rho)) y.2.1.t s) (onMu : Bool) : fixed g (stock true onMu (.key no s) z) = .pure true := by
  have c : z.Counts (.key no s) := ⟨hc, fun x hx => by cases (h.symm.trans hx : some y = some x); exact hy⟩
  simp only [stock, Stand.wins, if_pos c, adversaryWins, h, Option.elim_some, Up.fixed_map, Up.fixed_call, PMF.pure_map, decide_eq_true hs]
  simp [Win.Stock]

theorem reach {xs} {w : MoulinHelped.World (six.static ∅)} {x} (p : PathN g MoulinHelped.Witness.Play.init xs (w, x, false))
    (hn : ∀ b ∈ w.runs, b.own.1.named = fun _ => none) : ∃ (ys : _) (z : Stand six), Path g .init ys z ∧ z.falls = [] ∧
      static z = upGame (G := six) (C := ∅) (w, x) ∧ z.s.fast.waits = [] ∧ z.opened = [] := by
  obtain ⟨ys, z, a, b, c, -, -, d, e⟩ := path_unnamed (z := { Stand.init with falls := [] }) (calm_start []) rfl (shut p) (still_of_path (G := six) (C := ∅) p.1) (unnamed hn)
  exact ⟨ys, z, a, b, c, congrArg (·.waits) d, e⟩
theorem reshares_with_falls : ResharesWithFalls := by
  refine ⟨six, six_fit, fun g s rng hb => ?_⟩
  obtain ⟨key, c, w, st, w₁, w', s₁, no, I, D₀, hk, h⟩ := run g s rng hb le_rfl one_le_two
  obtain ⟨_, p₀⟩ := hk.path
  obtain ⟨_, p₁⟩ := h.before
  obtain ⟨_, p₂⟩ := h.after
  obtain ⟨_, s₂, p₃, news, hr⟩ := h.ends
  have rest := (p₁.append g p₂).append g p₃
  obtain ⟨ys, z₀, path, f₀, e, -, op⟩ := reach (p₀.append g rest) h.named.2
  have e₂ := congrArg Prod.snd e
  have k₀ := holds_old rng hk ⟨MoulinHelped.Witness.reports_path rest.1, MoulinHelped.Witness.recs_path' rest.1⟩ e₂
  let c' := flatAt (cut (5912, 2608) (c 0))
  have k₁ : HoldsBut g z₀ ∅ { key.up with runNo := no, committee := 1 } s c' := ⟨k₀.1, tagged_new hk, fun j hj => by
    rw [show z₀.s.reports = _ from congrArg (·.reports) e₂, show z₀.s.stored = _ from congrArg (·.stored) e₂, curve_flat]
    exact ⟨List.mem_map.2 ⟨_, (news j (mem_sdiff.1 hj).1).1, rfl⟩, List.mem_map.2 ⟨_, (news j (mem_sdiff.1 hj).1).2, rfl⟩⟩⟩
  have home' : key.up.committee = 0 := hk.home
  have bears : six.Bears (z₀.falls ++ ([1] ++ [5])).toFinset := fun ρ => by
    rw [f₀]
    refine card_le_one.2 fun a ha b hb => ?_
    have ca := (mem_filter.1 (mem_inter.1 ha).1).2
    have cb := (mem_filter.1 (mem_inter.1 hb).1).2
    have ma := (mem_inter.1 ha).2
    have mb := (mem_inter.1 hb).2
    simp only [List.nil_append, List.cons_append, List.toFinset_cons, List.toFinset_nil, mem_insert, insert_empty_eq, mem_singleton] at ma mb
    obtain rfl | rfl := ma <;> obtain rfl | rfl := mb <;> first | rfl | exact absurd (ca.trans cb.symm) (by decide)
  have fallen : (afterAll z₀ ([1] ++ [5])).fallen = {1, 5} := by rw [Stand.fallen, afterAll_falls, f₀]; rfl
  have cap : (afterAll z₀ ([1] ++ [5])).Capped := fun D _ => by
    have l : (afterAll z₀ ([1] ++ [5])).w.runs.length = 8 := by
      have := congrArg List.length (afterAll_runs ([1] ++ [5]) z₀)
      rw [List.length_map, List.length_map] at this
      rw [this, show z₀.w = _ from congrArg (·.1) e]; exact (List.length_map _).trans h.len.2
    refine ⟨fun t => List.countP_le_length.trans (l.le.trans ?_), by rw [afterAll_opened, op]; exact Nat.zero_le _⟩
    cases t <;> exact (by decide : 8 ≤ 64)
  obtain ⟨place, hpl⟩ := List.getElem?_of_mem (k₁.2.2 3 (by rw [sdiff_empty]; exact new ▸ by decide)).2
  rw [← afterAll_stored ([1] ++ [5]) z₀] at hpl
  refine ⟨ys, z₀, afterAll z₀ ([1] ++ [5]), key.up, olds, 1, no, place, c, c', [1], [5], task_ok home', rfl, rfl,
    path, f₀, k₀, k₁, unit_tag hk, rfl, fun j hj => ?_, by decide, rfl, by rw [new]; decide, rfl,
    ⟨_, serve_falls (by rw [f₀]; decide) bears, fun y hy => ?_⟩, by rw [afterAll_falls, f₀]; rfl, fun j _ => ?_, ⟨_, hpl, rfl⟩,
    key_counts hpl (by rw [fallen]; exact (by decide : (3 : Party six) ∉ ({1, 5} : Finset _))) cap k₁.1⟩
  · obtain ⟨a, ha, u, v, w⟩ := hr j hj
    refine ⟨upOnline a, ?_, u, congrArg (MoulinHelped.Task.up (G := six) (C := ∅)) v, w⟩
    rw [show z₀.s.runs = _ from congrArg (·.runs) e₂]; exact List.mem_map_of_mem ha
  · simp only [showsAll, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain rfl | rfl := hy
    · exact ⟨_, rfl, by
        rw [if_pos List.mem_cons_self]
        exact ((shows_any _ _ _).1 _ _).2 (k₀.2.2 1 (by rw [sdiff_empty, home']; decide)).2⟩
    · exact ⟨_, rfl, by
        rw [if_neg (by decide : (5 : Party six) ∉ [1])]
        exact ((shows_any _ _ _).1 _ _).2 (k₁.2.2 5 (by rw [sdiff_empty]; exact new ▸ by decide)).2⟩
  · by_cases hj : j ∈ (afterAll z₀ ([1] ++ [5])).fallen
    · exact congrArg pure (if_neg fun m => m.1 hj)
    · refine refused hj ?_
      rw [fallen]
      exact (by decide : ∀ j : Party six, #(six.members (six.committee j) ∩ {1, 5}) = 1) j

/-- A run that waits for nothing stays so. -/
def Idle {G : Setup} (t : Task G) (c : ℕ) (w : World G) : Prop := ∃ a ∈ w.runs[c]?, a.wait = none ∧ a.transcript.task = t
theorem idle_host {G : Setup} [Bad] {t : Task G} {c : ℕ} (x : Move G) (y : GameState G) (h : Idle t c y.1) : Leaves (fun r => Idle t c r.2.1) (host real x y) := by
  obtain ⟨a₀, h₀, n₀⟩ := h
  have other {c' : ℕ} (u : c' ≠ c) {w' : World G} {b} (e : w'.runs = y.1.runs.set c' b) : Idle t c w' := ⟨a₀, by rw [e, List.getElem?_set_ne u]; exact h₀, n₀⟩
  have stop {c' : ℕ} {a : PrepRun G} (ha : y.1.runs[c']? = some a) : Idle t c { y.1 with runs := y.1.runs.set c' { a with wait := none } } := by
    by_cases u : c' = c
    · subst u
      obtain rfl : a₀ = a := Option.some.inj ((show some a₀ = _ from h₀.symm).trans ha)
      exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, rfl, n₀.2⟩
    · exact other u rfl
  cases x with
  | look => exact ⟨a₀, h₀, n₀⟩
  | online x => rw [online_does]; exact leaves_map (fun _ _ => by exact ⟨a₀, h₀, n₀⟩) (leaves_any _)
  | abort c' =>
    simp only [host, answer]
    split
    · rename_i a ha; exact stop ha
    · exact ⟨a₀, h₀, n₀⟩
  | start j t' =>
    simp only [host, answer]
    refine leaves_map (fun _ u => by exact u) ((?_ : Says _ fun r : Response G × World G => Idle t c r.2) y.2)
    refine .bind (.any _) fun b _ => ?_
    split
    · refine (says_pre _ _ _ _).mono fun r ⟨b, u, _⟩ => ?_
      have l := (List.getElem?_eq_some_iff.1 h₀).1
      exact ⟨a₀, by rw [u, List.getElem?_set_ne l.ne', List.getElem?_append_left l]; exact h₀, n₀⟩
    · exact .pure ⟨a₀, h₀, n₀⟩
  | reply c' r p =>
    by_cases u : c' = c
    · subst u
      have e : a₀.take y.1.tags (fun j => a₀.transcript.past.length = 2 ∧ y.1.KeysDiffer a₀ j) r p = none := by simp [Run.take, n₀.1]
      simp only [host, answer, show y.1.runs[c']? = some a₀ from h₀, e]
      exact ⟨a₀, h₀, n₀⟩
    cases ha : y.1.runs[c']? with
    | none => simp only [host, answer, ha]; exact ⟨a₀, h₀, n₀⟩
    | some a =>
      simp only [host]
      obtain ⟨v, w', q, e⟩ | ⟨k, e⟩ := reply_cases ha r p <;> rw [show answer Task.plan real (.reply c' r p) y.1 = _ from e p.named]
      · obtain rfl | rfl := q
        exacts [⟨a₀, h₀, n₀⟩, stop ha]
      · exact leaves_map (fun _ ⟨b, q, _⟩ => other u q) (says_goOn _ _ _ _ _ _ _ y.2)
theorem idle_still {G : Setup} [Bad] {g : Tables} {t : Task G} {c : ℕ} {y y' : GameState G} {xs} (h : Still g y xs y') (m : Idle t c y.1) : Idle t c y'.1 := by
  induction h with
  | nil => exact m
  | cons x y r y₁ xs y₂ hx _ ih => exact ih (leaves_fixed g (idle_host x y m) _ hx)
theorem sid_prep {G : Setup} {C : Finset (Party G)} (a : MoulinHelped.PrepRun (G.static C)) : (upPrep a).transcript.sid = a.transcript.sid.map upSid := by
  show a.transcript.up.sid = _
  generalize a.transcript = d
  obtain ⟨t, l⟩ := d
  simp only [Transcript.sid, MoulinHelped.Transcript.sid, MoulinHelped.Transcript.up, List.getLast?_map, Option.map_map]
  cases t <;> rfl
theorem lookup_up {G : Setup} {C : Finset (Party G)} {I T} : ∀ {l : List (MoulinHelped.SessionId (G.static C) × MoulinHelped.Table (G.static C))}, l.lookup I = some T →
    (l.map fun y => (upSid y.1, upTable y.2)).lookup (upSid I) = some (upTable T)
  | (J, U) :: l, h => by
    by_cases e : I = J
    · subst e; rw [List.lookup_cons_self] at h; cases h; exact List.lookup_cons_self
    · rw [List.lookup_cons, beq_false_of_ne e] at h
      rw [List.map_cons, List.lookup_cons, beq_false_of_ne fun u => e (sid_up_inj.1 u)]; exact lookup_up h
section
variable {G : Setup} {C : Finset (Party G)} {w : MoulinHelped.World (G.static C)} {a : MoulinHelped.PrepRun (G.static C)}
theorem up_at {i : ℕ} (h : w.runs[i]? = some a) : w.up.runs[i]? = some (upPrep a) := by rw [up_prepRuns, List.getElem?_map, h]; rfl
theorem up_len : w.up.runs.length = w.runs.length := List.length_map _
theorem up_wait : (upPrep a).wait.isSome = a.wait.isSome := by simp [upPrep, MoulinHelped.Run.up]
theorem up_idle (h : a.wait = none) : (upPrep a).wait = none := by simp [upPrep, MoulinHelped.Run.up, h]
theorem up_result : (upPrep a).result.isSome = a.result.isSome := by simp [upPrep, MoulinHelped.Run.up]
theorem up_open (h : a.result = none) : (upPrep a).result = none := by simp [upPrep, MoulinHelped.Run.up, h]
theorem up_number {I} {n : ℕ} (h : (w.committed.map (·.1))[n]? = some I) : (w.up.committed.map (·.1))[n]? = some (upSid I) := by
  simp only [MoulinHelped.World.up, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at h ⊢
  obtain ⟨y, u, rfl⟩ := h
  exact ⟨y, u, rfl⟩
theorem up_sid {I} (h : a.transcript.sid = some I) : (upPrep a).transcript.sid = some (upSid I) := by rw [sid_prep, h]; rfl
end

/-- The state at the cut, before party 1 falls. -/
structure Before (g : Tables) (s : Pair) (key : MoulinHelped.KeyInfo) (c : ℕ → Vals) (n : ℕ) (y : GameState six) (I : SessionId six) (z₀ : Stand six) : Prop where
  path : ∃ xs, Path g .init xs z₀
  falls : z₀.falls = []
  same : static z₀ = y
  holds : HoldsBut g z₀ ∅ key.up s c
  task : I.1 = .reshare olds key.up 1
  live : ∀ a ∈ z₀.w.runs, a.wait.isSome → a.transcript.sid = some I
  waits : ∀ i ∈ olds ∪ six.members 1, ∃ a ∈ z₀.w.runs, a.party = i ∧ a.transcript.sid = some I ∧ a.transcript.past.length = n ∧ a.wait.isSome
  table : (I, upTable (C := ∅) T₁) ∈ z₀.w.tables
  fall : z₀.answer (.fall 1) = pure (some (z₀.history 1), z₀.without 1)
  share : (key.up, curve 1 c (six.point 1)) ∈ (z₀.history 1).stored
  row : (I, fun i => (upTable (C := ∅) T₁ 1 i, upTable (C := ∅) T₁ i 1)) ∈ (z₀.history 1).rows
  follows : Early.Follows 1 I (upTable (C := ∅) T₁) (z₀.without 1).w z₀.s.stored y (z₀.without 1)
  calm : y.2.fast.waits = []
theorem before (rng : InRange s) (hk : Made g 0 s key c w st) {n w₁ w' s₁ no I D₀} (h : MoulinHelped.Witness.Handover.Cut g key c n st w w₁ w' s₁ no I D₀) :
    ∃ z₀, Before g s key c n (upGame (C := ∅) (w₁, st)) (upSid (C := ∅) I) z₀ := by
  obtain ⟨_, p₀⟩ := hk.path
  obtain ⟨_, p₁⟩ := h.before
  obtain ⟨ys, z₀, path, f₀, e, wt, -⟩ := reach (p₀.append g p₁) h.named.1
  have ew : z₀.w = MoulinHelped.World.up (G := six) (C := ∅) w₁ := congrArg (·.1) e
  have k₀ := holds_old rng hk ⟨List.Subset.refl _, List.Subset.refl _⟩ (congrArg Prod.snd e)
  have at' (j : Party six) (hj : j ∈ all5) : ∃ a, z₀.w.runs[numberedS all5 3 j]? = some a ∧ a.party = j ∧ a.transcript.sid = some (upSid I) ∧
      a.transcript.past.length = n ∧ a.wait.isSome ∧ a.result = none := by
    obtain ⟨a, ha, e₁, e₂, e₃, e₄, e₅⟩ := h.waits j hj
    exact ⟨upPrep a, ew ▸ up_at (G := six) (C := ∅) ha, e₁, up_sid (G := six) (C := ∅) e₂, (List.length_map _).trans e₃, (up_wait (G := six) (C := ∅)).trans e₄,
      up_open (G := six) (C := ∅) e₅⟩
  have task : (upSid (G := six) (C := ∅) I).1 = Task.reshare (G := six) olds key.up 1 := congrArg (MoulinHelped.Task.up (G := six) (C := ∅)) h.table.2
  have both : ∀ a ∈ z₀.w.runs, (a.wait.isSome → a.transcript.sid = some (upSid I)) ∧ (a.transcript.sid = some (upSid I) → a.result = none) := fun a ha => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    have lt : i < 8 := (List.getElem?_eq_some_iff.1 hi).1.trans_eq ((congrArg (·.runs.length) ew).trans ((up_len (G := six) (C := ∅)).trans h.len.1))
    by_cases q : i < 3
    · have l : i < w.runs.length := q.trans_eq (hk.len.trans (by decide)).symm
      obtain ⟨b, hb, v, v'⟩ := @idle_still six (Bad.of ∅) g (.keygen 0) i _ _ _ (still_of_path (G := six) (C := ∅) p₁.1)
        ⟨_, up_at (G := six) (C := ∅) (List.getElem?_eq_getElem l), up_idle (G := six) (C := ∅) (hk.runs _ (List.getElem_mem l)).2.1,
          congrArg (MoulinHelped.Task.up (G := six) (C := ∅)) (hk.runs _ (List.getElem_mem l)).1⟩
      rw [ew] at hi
      obtain rfl : b = a := Option.some.inj ((show some b = _ from hb.symm).trans hi)
      refine ⟨fun u => (by rw [v] at u; cases u), fun u => ?_⟩
      obtain ⟨_, -, u⟩ := Option.map_eq_some_iff.1 u
      cases v'.symm.trans ((congrArg (·.1) u).trans task)
    · have l : i - 3 < (all5.sort (· ≤ ·)).length := by rw [length_sort, show #all5 = 5 by decide]; omega
      obtain ⟨b, hb, -, v, -, -, v'⟩ := at' _ ((mem_sort _).1 (List.getElem_mem l))
      rw [numberedS, (sort_nodup _ _).idxOf_getElem _ l, show 3 + (i - 3) = i by omega, hi] at hb
      cases hb; exact ⟨fun _ => v, fun _ => v'⟩
  have tb : z₀.w.tables.lookup (upSid I) = some (upTable T₁) := by rw [ew]; exact lookup_up h.table.1
  have mem : (upSid I, upTable T₁) ∈ z₀.w.tables := by
    obtain ⟨l₁, l₂, u, -⟩ := List.lookup_eq_some_iff.1 tb
    rw [u]; simp
  have may : z₀.May 1 := by
    have u : z₀.fallen = ∅ := by rw [Stand.fallen, f₀]; rfl
    exact ⟨by simp [u], fun ρ => (card_le_card inter_subset_right).trans (by rw [u]; exact le_rfl)⟩
  refine ⟨z₀, ⟨ys, path⟩, f₀, e, k₀, task, fun a ha => (both a ha).1, fun i hi => ?_, mem, answer_fall may,
    ((shows_any _ _ _).1 _ _).2 (k₀.2.2 1 (by rw [sdiff_empty, show key.up.committee = 0 from hk.home]; decide)).2,
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem, decide_eq_true (mem_union_left _ (by rw [task]; exact (by decide : (1 : Party six) ∈ olds)))⟩, rfl⟩,
    e ▸ Early.follows_fall (j := 1) f₀ tb (fun a ha => ⟨(both a ha).1, unnamed h.named.1 a (ew ▸ ha)⟩) fun a ha => (both a ha).2, e ▸ wt⟩
  obtain ⟨a, ha, u⟩ := at' i hi
  exact ⟨a, List.mem_of_getElem? ha, u.1, u.2.1, u.2.2.1, u.2.2.2.1⟩
theorem reshares_across_fall : ResharesAcrossFall := by
  refine ⟨six, six_fit, fun g s rng hb n hn => ?_⟩
  obtain ⟨key, c, w, st, w₁, w', s₁, no, I, D₀, hk, h⟩ := run g s rng hb (n := n) (by simp at hn; omega) (by simp at hn; omega)
  obtain ⟨z₀, b⟩ := before rng hk h
  obtain ⟨_, p₂⟩ := h.after
  obtain ⟨_, s₂, p₃, news, -⟩ := h.ends
  obtain ⟨ys, path⟩ := b.path
  obtain ⟨zs, z, pz, ⟨fz, near, f, k⟩, -⟩ := Early.follow_path (still_of_path (G := six) (C := ∅) (p₂.append g p₃).1)
    (((up_len (G := six) (C := ∅)).trans h.len.2).trans ((up_len (G := six) (C := ∅)).trans h.len.1).symm).le
    (fun x m c ts u => (shut (p₂.append g p₃) x m c ts u).2) b.calm b.follows
  refine ⟨ys, zs, z₀, z, key.up, olds, 1, no, c, flatAt (cut (5912, 2608) (c 0)), 1, upSid I, upTable T₁, _, task_ok hk.home, rfl, rfl, path, b.falls, b.holds, unit_tag hk, rfl, b.task,
    by rw [show z₀.w = _ from congrArg (·.1) b.same]; exact (List.length_map _).trans (h.same ▸ hk.passed.1), b.live, fun y hy => ?_, b.waits, by decide, b.fall,
    b.share, b.table, b.row, pz, fz, ?_, fun i hi => ?_, ?_, b.holds.1, tagged_new hk, fun i hi => ?_⟩
  · rw [show z₀.s.stored = _ from congrArg (·.2.stored) b.same] at hy
    obtain ⟨y, m, rfl⟩ := List.mem_map.1 hy
    exact fun q => absurd ((hk.only y m).1.symm.trans q) (by decide)
  · simpa [heads, Stand.without] using congrArg List.length near.heads
  · obtain ⟨a, ha, e₁, e₂, e₃⟩ := h.passed i (mem_erase.1 hi).2
    obtain ⟨nm, u, -⟩ := near.runs _ (upPrep a) (up_at (G := six) (C := ∅) ha) fun q => (mem_erase.1 hi).1 (e₁.symm.trans q)
    exact ⟨_, List.mem_of_getElem? u, e₁, up_sid (G := six) (C := ∅) e₂, (up_result (G := six) (C := ∅)).trans e₃⟩
  · obtain ⟨a, ha, e₁, e₂, e₃⟩ := h.passed (0 : Party six) (by decide)
    have d := near.done _ (List.mem_of_getElem? (up_at (G := six) (C := ∅) ha)) (fun q => absurd (congrArg Fin.val (e₁.symm.trans q)) (by decide))
      (up_sid (G := six) (C := ∅) e₂) ((up_result (G := six) (C := ∅)).trans e₃)
    have n' := up_number (G := six) (C := ∅) h.number
    have e' := near.committed
    unfold Early.pass at e'
    rw [if_pos d] at e'
    rw [e']
    split
    · exact n'
    · rw [List.map_append]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 n').1).trans n'
  · have m := (mem_sdiff.1 hi).1
    have ne : i ≠ 1 := by rintro rfl; exact absurd (new ▸ m) (by decide)
    rw [curve_flat]
    refine ⟨k.reports _ (List.mem_map.2 ⟨_, (news i m).1, rfl⟩) ne, List.mem_of_mem_filter (p := fun y => decide (y.1 ≠ 1)) ?_⟩
    rw [k.stored]
    exact List.mem_filter.2 ⟨List.mem_map.2 ⟨_, (news i m).2, rfl⟩, decide_eq_true ne⟩
end MoulinHelped.Adaptive.Witness.Reshare
