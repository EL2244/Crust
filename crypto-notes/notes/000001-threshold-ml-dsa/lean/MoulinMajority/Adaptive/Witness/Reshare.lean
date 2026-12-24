import MoulinMajority.Adaptive.Witness.EarlyPath
import MoulinMajority.Adaptive.Witness.Midway
import MoulinMajority.Adaptive.Witness.ReshareCarry
import MoulinMajority.Adaptive.Witness.ReshareRun
/-! # Falls in both committees after a resharing -/
noncomputable section
namespace MoulinMajority.Adaptive.Witness.Reshare
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X Finds)
open MoulinMajority.Correct (Tables)

abbrev six : Setup := ⟨3 * 2, 64, 1, 1, 1, 32, fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 3, fun _ => .c32⟩
theorem six_fit : six.Fit := (tie_ok (G := six) (C := ∅)).2 (MoulinMajority.Witness.trio_ok 2)
theorem six_f (ρ : ℕ) : six.f ρ = 1 := by simp [Setup.f]
theorem old : six.members 0 = {0, 1, 2} := by decide
theorem new : six.members 1 = {3, 4, 5} := by decide
theorem six_parties {t : Task six} (h : t.Ok) : t.parties = {0, 1, 2} ∨ t.parties = {3, 4, 5} := by
  obtain ⟨i, hi⟩ := h.2.1
  have c : i.val / 3 = t.committee := (mem_filter.1 (h.1 hi)).2
  have s := h.1
  have n : 3 ≤ #t.parties := h.2.2.1
  have l := i.2
  obtain e | e : t.committee = 0 ∨ t.committee = 1 := by simp only at l; omega
  · rw [e, old] at s; exact .inl (eq_of_subset_of_card_le s n)
  · rw [e, new] at s; exact .inr (eq_of_subset_of_card_le s n)
theorem past_ok {t : Task six} (h : Past t) : t.Ok := by
  obtain ⟨t₀, ok, rfl⟩ := h
  rcases t₀ with _ | ⟨S, key, K, _ | k, w⟩ | _
  · exact ok
  · exact ok
  · have n : #S = 3 := by obtain e | e := six_parties ok <;> exact (congrArg card e).trans (by decide)
    have := ok.2.2.2.2.2.2
    simp only [Task.f, six_f, n] at this
    omega
  · exact ok
theorem no_leader {F : Finset (Party six)} (h0 : 0 ∉ F) (h3 : 3 ∉ F) {t : Task six} (h : t.Ok) {j : Party six} (hj : j = 2 ∨ j = 5) :
    ¬ @Task.IsLeader (Bad.of F) six t j := fun e => by
  simp only [Task.IsLeader, corrupt_at] at e
  have m := (mem_sdiff.1 (mem_of_min e)).1
  obtain u | u := six_parties h <;> rw [u] at e m
  · have := min_le_of_eq (mem_sdiff.2 ⟨(by decide : (0 : Party six) ∈ ({0, 1, 2} : Finset _)), h0⟩) e
    obtain rfl | rfl := hj <;> exact absurd this (by decide)
  · have := min_le_of_eq (mem_sdiff.2 ⟨(by decide : (3 : Party six) ∈ ({3, 4, 5} : Finset _)), h3⟩) e
    obtain rfl | rfl := hj
    · exact absurd m (by decide)
    · exact absurd this (by decide)
/-- The old shares, and the new shares, which are the key itself. -/
theorem holds_old {g : Tables} {s c key} {x : MoulinMajority.State (six.static ∅)} {y : Stand six} (home : key.committee = 0)
    (h1 : Finds (g (Ora.a key.rho)) key.t s) (h0 : c 0 = MoulinMajority.keyAndGram Class.c32.row s)
    (h : ∀ j ∈ six.members 0, (j, key) ∈ x.reports ∧ (j, key, curve 1 c (six.point j)) ∈ x.stored)
    (e : (static y).2 = MoulinMajority.State.up (G := six) (C := ∅) x) : HoldsBut g y ∅ key.up s c := by
  refine ⟨h1, h0, fun j hj => ?_⟩
  rw [sdiff_empty, show key.up.committee = 0 from home] at hj
  rw [show y.s.reports = _ from congrArg (·.reports) e, show y.s.stored = _ from congrArg (·.stored) e, six_f]
  exact ⟨List.mem_map.2 ⟨_, (h j hj).1, rfl⟩, List.mem_map.2 ⟨_, (h j hj).2, rfl⟩⟩
def flatAt (v : Vals) (m : ℕ) : Vals := if m = 0 then v else 0
theorem curve_flat (v : Vals) (x : ℕ) : curve 1 (flatAt v) x = v := by simp [curve, flatAt]
theorem cut_key (s : Pair) : cut (2944, 1280) (MoulinMajority.keyAndGram Class.c32.row s) = keyAndGram Class.c32.row s := by
  funext k; simp only [MoulinMajority.keyAndGram, keyAndGram, cut]; split_ifs <;> rfl
/-- The static run: a key, and its resharing cut after round n. -/
theorem run (g : Tables) (s : Pair) (rng : InRange s) (hb : bits Class.c32.row s = (true, true)) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2) :
    ∃ xs w st key c w₁ z no I T, MoulinMajority.Witness.KeysAt2 g key xs w st ∧ (∀ a ∈ w.runs, a.wait = none) ∧ (w.committed.length = 1 ∧ ∀ x ∈ st.stored, x.2.1.committee = 0) ∧
      Finds (g (Ora.a key.rho)) key.t s ∧ c 0 = MoulinMajority.keyAndGram Class.c32.row s ∧
      (∀ j ∈ six.members 0, (j, key) ∈ st.reports ∧ (j, key, curve 1 c (six.point j)) ∈ st.stored) ∧
      MoulinMajority.Witness.Handover.Cut g key (keyAndGram Class.c32.row s) n st w w₁ z no I T := by
  obtain ⟨xs, w, st, key, c, hk, idle, hT, h0, rep, one, home, rec⟩ := MoulinMajority.Witness.Handover.keyed g s rng hb
  obtain ⟨w₁, z, no, I, T, h⟩ := MoulinMajority.Witness.Handover.handed hk rec h1 h2
  rw [h0, cut_key] at h
  refine ⟨xs, w, st, key, c, w₁, z, no, I, T, hk, idle, ⟨one, home⟩, ⟨rng, hT⟩, h0, fun j hj => ⟨rep j hj, ?_⟩, h⟩
  obtain ⟨v, hv⟩ := hk.stored j (mem_sdiff.2 ⟨hj, notMem_empty _⟩)
  exact (rec _ hv hj : v = _) ▸ hv
theorem task_ok {key : KeyInfo} (home : key.committee = 0) : (Task.reshare (six.members 0) key 1 : Task six).Ok :=
  ⟨home ▸ subset_rfl, by rw [Task.parties, old]; decide, by rw [Task.parties, old]; exact le_rfl, by rw [home]; decide, rfl, by rw [new]; decide⟩
theorem unnamed {w : MoulinMajority.World (six.static ∅)} (hn : ∀ b ∈ w.runs, b.own.1.named = fun _ => none) :
    ∀ a ∈ (MoulinMajority.World.up (G := six) (C := ∅) w).runs, a.own.1.named = fun _ => none := fun a ha => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  funext j; exact congrArg (Option.map upPair) (congrFun (hn b hb) j)
theorem key_counts {G : Setup} {g : Tables} {z : Stand G} {no : ℕ} {y} {s : Pair} (h : z.s.stored[no]? = some y) (hy : y.1 ∉ z.fallen) (hc : z.Capped)
    (hs : Finds (g (Ora.a y.2.1.rho)) y.2.1.t s) (onMu : Bool) : fixed g (stock true onMu (.key no s) z) = .pure true := by
  have c : z.Counts (.key no s) := ⟨hc, fun x hx => by cases (h.symm.trans hx : some y = some x); exact hy⟩
  simp only [stock, Stand.wins, if_pos c, adversaryWins, h, Option.elim_some, Up.fixed_map, Up.fixed_call, PMF.pure_map, decide_eq_true hs]
  simp [Win.Stock]

theorem reshares_with_falls : ResharesWithFalls := by
  refine ⟨six, six_fit, fun g s rng hb => ?_⟩
  obtain ⟨xs, w, st, key, c, w₁, x, no, I, T, hk, -, -, find, h0, olds, h⟩ := run g s rng hb le_rfl one_le_two
  obtain ⟨_, p₁⟩ := h.before
  obtain ⟨_, p₂⟩ := h.after
  have rest := MoulinMajority.Witness.Path.append g p₁ p₂
  have home := hk.home
  have hr := h.online
  obtain ⟨ys, z₀, path, f₀, e, calm, src⟩ := path_unnamed (z := { Stand.init with falls := [] }) (calm_start []) ⟨nofun, nofun⟩
    (still_of_path (G := six) (C := ∅) (MoulinMajority.Witness.Path.append g hk.path rest)) (unnamed h.named.2)
  have e₂ := congrArg Prod.snd e
  have k₀ := holds_old home find h0 (fun j hj => ⟨MoulinMajority.Witness.reports_path rest _ (olds j hj).1, MoulinMajority.Witness.recs_path' rest _ (olds j hj).2⟩) e₂
  let c' := flatAt (keyAndGram Class.c32.row s)
  have k₁ : HoldsBut g z₀ ∅ { key.up with runNo := no, committee := 1 } s c' := ⟨find, rfl, fun j hj => by
    rw [show z₀.s.reports = _ from congrArg (·.reports) e₂, show z₀.s.stored = _ from congrArg (·.stored) e₂, six_f, curve_flat]
    exact ⟨List.mem_map.2 ⟨_, (h.stored j (mem_sdiff.1 hj).1).1, rfl⟩, List.mem_map.2 ⟨_, (h.stored j (mem_sdiff.1 hj).1).2, rfl⟩⟩⟩
  have f₀ : z₀.falls = [] := f₀
  have home' : key.up.committee = 0 := home
  have bears : six.Bears (z₀.falls ++ ([2] ++ [5])).toFinset := fun ρ => by
    rw [f₀, six_f]
    refine card_le_one.2 fun a ha b hb => ?_
    have ca := (mem_filter.1 (mem_inter.1 ha).1).2
    have cb := (mem_filter.1 (mem_inter.1 hb).1).2
    have ma := (mem_inter.1 ha).2
    have mb := (mem_inter.1 hb).2
    simp only [List.nil_append, List.cons_append, List.toFinset_cons, List.toFinset_nil, mem_insert, insert_empty_eq, mem_singleton] at ma mb
    obtain rfl | rfl := ma <;> obtain rfl | rfl := mb <;> first | rfl | exact absurd (ca.trans cb.symm) (by decide)
  have fallen : (afterAll z₀ ([2] ++ [5])).fallen = {2, 5} := by rw [Stand.fallen, afterAll_falls, f₀]; rfl
  have none₀ : z₀.fallen = ∅ := by rw [Stand.fallen, f₀]; rfl
  have cap : (afterAll z₀ ([2] ++ [5])).Capped := by
    refine capped_fall (z := z₀.without 2) (fun a ma => ?_) (fun y my => no_leader (by simp [none₀]) (by simp [none₀]) (past_ok (src.1 y my)) (.inr rfl))
      (capped_fall (fun a ma => no_leader (by simp [none₀]) (by simp [none₀]) (calm.prep a ma).2 (.inl rfl))
        (fun y my => no_leader (by simp [none₀]) (by simp [none₀]) (past_ok (src.1 y my)) (.inl rfl)) calm.capped)
    obtain ⟨b, mb, u⟩ := List.mem_map.1 (without_runs z₀ 2 ▸ List.mem_map_of_mem (f := fun a : PrepRun six => (a.party, a.transcript.task)) ma)
    exact no_leader (by simp [none₀]) (by simp [none₀]) ((Prod.mk.inj u).2 ▸ (calm.prep b mb).2) (.inr rfl)
  obtain ⟨place, hpl⟩ := List.getElem?_of_mem (k₁.2.2 3 (by rw [sdiff_empty]; exact new ▸ by decide)).2
  rw [← afterAll_stored ([2] ++ [5]) z₀] at hpl
  refine ⟨ys, z₀, afterAll z₀ ([2] ++ [5]), key.up, six.members 0, 1, no, place, c, c', [2], [5], task_ok home',
    path, f₀, k₀, k₁, fun j _ => ?_, by rw [old]; decide, (six_f _).symm, by rw [new]; decide, (six_f _).symm,
    ⟨_, serve_falls (by rw [f₀]; decide) bears, fun y hy => ?_⟩, by rw [afterAll_falls, f₀]; rfl, fun j _ => ?_, ⟨_, hpl, rfl⟩,
    key_counts hpl (by rw [fallen]; exact (by decide : (3 : Party six) ∉ ({2, 5} : Finset _))) cap k₁.1⟩
  · obtain ⟨a, ha, u, v, w⟩ := hr j
    refine ⟨upOnline a, ?_, u, congrArg (MoulinMajority.Task.up (G := six) (C := ∅)) v, w⟩
    rw [show z₀.s.runs = _ from congrArg (·.runs) e₂]; exact List.mem_map_of_mem ha
  · simp only [showsAll, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain rfl | rfl := hy
    · exact ⟨_, rfl, by
        rw [if_pos List.mem_cons_self]
        exact ((shows_any _ _ _).1 _ _).2 (k₀.2.2 2 (by rw [sdiff_empty, home', old]; decide)).2⟩
    · exact ⟨_, rfl, by
        rw [if_neg (by decide : (5 : Party six) ∉ [2])]
        exact ((shows_any _ _ _).1 _ _).2 (k₁.2.2 5 (by rw [sdiff_empty]; exact new ▸ by decide)).2⟩
  · by_cases hj : j ∈ (afterAll z₀ ([2] ++ [5])).fallen
    · exact congrArg pure (if_neg fun m => m.1 hj)
    · refine refused hj ?_
      rw [fallen, six_f]
      exact (by decide : ∀ j : Party six, #(six.members (six.committee j) ∩ {2, 5}) = 1) j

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
theorem sid_prep {G : Setup} {C : Finset (Party G)} (a : MoulinMajority.PrepRun (G.static C)) : (upPrep a).transcript.sid = a.transcript.sid.map upSid := by
  show a.transcript.up.sid = _
  generalize a.transcript = d
  obtain ⟨t, l⟩ := d
  simp only [Transcript.sid, MoulinMajority.Transcript.sid, MoulinMajority.Transcript.up, List.getLast?_map, Option.map_map]
  cases t <;> rfl
theorem lookup_up {G : Setup} {C : Finset (Party G)} {I T} : ∀ {l : List (MoulinMajority.SessionId (G.static C) × MoulinMajority.Table (G.static C))}, l.lookup I = some T →
    (l.map fun y => (upSid y.1, upTable y.2)).lookup (upSid I) = some (upTable T)
  | (J, U) :: l, h => by
    by_cases e : I = J
    · subst e; rw [List.lookup_cons_self] at h; cases h; exact List.lookup_cons_self
    · rw [List.lookup_cons, beq_false_of_ne e] at h
      rw [List.map_cons, List.lookup_cons, beq_false_of_ne fun u => e (sid_up_inj.1 u)]; exact lookup_up h
section
variable {G : Setup} {C : Finset (Party G)} {w : MoulinMajority.World (G.static C)} {a : MoulinMajority.PrepRun (G.static C)}
theorem up_at {i : ℕ} (h : w.runs[i]? = some a) : w.up.runs[i]? = some (upPrep a) := by rw [up_prepRuns, List.getElem?_map, h]; rfl
theorem up_len : w.up.runs.length = w.runs.length := List.length_map _
theorem up_wait : (upPrep a).wait.isSome = a.wait.isSome := by simp [upPrep, MoulinMajority.Run.up]
theorem up_idle (h : a.wait = none) : (upPrep a).wait = none := by simp [upPrep, MoulinMajority.Run.up, h]
theorem up_result : (upPrep a).result.isSome = a.result.isSome := by simp [upPrep, MoulinMajority.Run.up]
theorem up_open (h : a.result = none) : (upPrep a).result = none := by simp [upPrep, MoulinMajority.Run.up, h]
theorem up_number {I} {n : ℕ} (h : (w.committed.map (·.1))[n]? = some I) : (w.up.committed.map (·.1))[n]? = some (upSid I) := by
  simp only [MoulinMajority.World.up, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at h ⊢
  obtain ⟨y, u, rfl⟩ := h
  exact ⟨y, u, rfl⟩
theorem up_sid {I} (h : a.transcript.sid = some I) : (upPrep a).transcript.sid = some (upSid I) := by rw [sid_prep, h]; rfl
end

theorem reshares_across_fall : ResharesAcrossFall := by
  refine ⟨six, six_fit, fun g s rng hb n hn => ?_⟩
  obtain ⟨xs, w, st, key, c, w₁, x, no, I, T, hk, idle, one, find, h0, olds, h⟩ := run g s rng hb (n := n) (by simp at hn; omega) (by simp at hn; omega)
  obtain ⟨_, p₁⟩ := h.before
  obtain ⟨_, p₂⟩ := h.after
  obtain ⟨ys, z₀, path, f₀, e, -, -⟩ := path_unnamed (z := { Stand.init with falls := [] }) (calm_start []) ⟨nofun, nofun⟩
    (still_of_path (G := six) (C := ∅) (MoulinMajority.Witness.Path.append g hk.path p₁)) (unnamed h.named.1)
  have f₀ : z₀.falls = [] := f₀
  have ew : z₀.w = MoulinMajority.World.up (G := six) (C := ∅) w₁ := congrArg (·.1) e
  have k₀ := holds_old hk.home find h0 olds (congrArg Prod.snd e)
  have at' (j : Party six) : ∃ a, z₀.w.runs[3 + j.val]? = some a ∧ a.party = j ∧ a.transcript.sid = some (upSid I) ∧ a.transcript.past.length = n ∧ a.wait.isSome ∧
      a.result = none := by
    obtain ⟨a, ha, e₁, -, e₂, e₃, e₄, e₅⟩ := h.waits j
    exact ⟨upPrep a, ew ▸ up_at (G := six) (C := ∅) ha, e₁, up_sid (G := six) (C := ∅) e₂, (List.length_map _).trans e₃, (up_wait (G := six) (C := ∅)).trans e₄,
      up_open (G := six) (C := ∅) e₅⟩
  have task : (upSid I).1 = .reshare (six.members 0) key.up 1 := congrArg (MoulinMajority.Task.up (G := six) (C := ∅)) h.table.2
  have both : ∀ a ∈ z₀.w.runs, (a.wait.isSome → a.transcript.sid = some (upSid I)) ∧ (a.transcript.sid = some (upSid I) → a.result = none) := fun a ha => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    have lt : i < 9 := (List.getElem?_eq_some_iff.1 hi).1.trans_eq ((congrArg (·.runs.length) ew).trans ((up_len (G := six) (C := ∅)).trans h.len.1))
    by_cases q : i < 3
    · have l : i < w.runs.length := hk.len ▸ q
      obtain ⟨b, hb, v, v'⟩ := @idle_still six (Bad.of ∅) g (.keygen 0) i _ _ _ (still_of_path (G := six) (C := ∅) p₁)
        ⟨_, up_at (G := six) (C := ∅) (List.getElem?_eq_getElem l), up_idle (G := six) (C := ∅) (idle _ (List.getElem_mem l)),
          congrArg (MoulinMajority.Task.up (G := six) (C := ∅)) (hk.runs _ (List.getElem_mem l)).1⟩
      rw [ew] at hi
      obtain rfl : b = a := Option.some.inj ((show some b = _ from hb.symm).trans hi)
      refine ⟨fun u => (by rw [v] at u; cases u), fun u => ?_⟩
      obtain ⟨_, -, u⟩ := Option.map_eq_some_iff.1 u
      cases v'.symm.trans ((congrArg (·.1) u).trans task)
    · obtain ⟨b, hb, -, v, -, -, v'⟩ := at' ⟨i - 3, by show _ < 3 * 2; omega⟩
      rw [show 3 + (i - 3) = i by omega, hi] at hb
      cases hb; exact ⟨fun _ => v, fun _ => v'⟩
  have live := fun a ha => (both a ha).1
  have tb : z₀.w.tables.lookup (upSid I) = some (upTable T) := by rw [ew]; exact lookup_up h.table.1
  have mem : (upSid I, upTable T) ∈ z₀.w.tables := by
    obtain ⟨l₁, l₂, u, -⟩ := List.lookup_eq_some_iff.1 tb
    rw [u]; simp
  have fol := Early.follows_fall (j := 2) f₀ tb (fun a ha => ⟨live a ha, unnamed h.named.1 a (ew ▸ ha)⟩) fun a ha => (both a ha).2
  rw [e] at fol
  obtain ⟨zs, z, pz, ⟨fz, near, f, k⟩, -⟩ := Early.follow_path (still_of_path (G := six) (C := ∅) p₂)
    (((up_len (G := six) (C := ∅)).trans h.len.2).trans ((up_len (G := six) (C := ∅)).trans h.len.1).symm).le fol
  have may : z₀.May 2 := by
    have u : z₀.fallen = ∅ := by rw [Stand.fallen, f₀]; rfl
    exact ⟨by simp [u], fun ρ => (card_le_card inter_subset_right).trans (by rw [u, six_f]; exact le_rfl)⟩
  have two : (2 : Party six) ∈ six.members 0 := old ▸ by decide
  refine ⟨ys, zs, z₀, z, key.up, six.members 0, 1, no, c, flatAt (keyAndGram Class.c32.row s), 2, upSid I, upTable T, _, task_ok hk.home, path, f₀, k₀, task,
    by rw [ew]; exact (List.length_map _).trans (h.same ▸ one.1), live, fun y hy => ?_, fun i _ => ?_, two, answer_fall may,
    ((shows_any _ _ _).1 _ _).2 (k₀.2.2 2 (by rw [sdiff_empty, show key.up.committee = 0 from hk.home]; exact two)).2, mem,
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem, decide_eq_true (mem_union_left _ (by rw [task]; exact two))⟩, rfl⟩, pz, fz, ?_, fun i hi => ?_, ?_, find, rfl, fun i hi => ?_⟩
  · rw [show z₀.s.stored = _ from congrArg (·.2.stored) e] at hy
    obtain ⟨y, m, rfl⟩ := List.mem_map.1 hy
    exact fun q => absurd ((one.2 y m).symm.trans q) (by decide)
  · obtain ⟨a, ha, u⟩ := at' i
    exact ⟨a, List.mem_of_getElem? ha, u.1, u.2.1, u.2.2.1, u.2.2.2.1⟩
  · simpa [heads, Stand.without] using congrArg List.length near.heads
  · obtain ⟨a, ha, e₁, e₂, e₃⟩ := h.passed i
    obtain ⟨nm, u, -⟩ := near.runs (3 + i.val) (upPrep a) (up_at (G := six) (C := ∅) ha) fun q => (mem_erase.1 hi).1 (e₁.symm.trans q)
    exact ⟨_, List.mem_of_getElem? u, e₁, up_sid (G := six) (C := ∅) e₂, (up_result (G := six) (C := ∅)).trans e₃⟩
  · obtain ⟨a, ha, e₁, e₂, e₃⟩ := h.passed (0 : Party six)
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
    have ne : i ≠ 2 := by rintro rfl; exact absurd (new ▸ m) (by decide)
    rw [six_f, curve_flat]
    refine ⟨k.reports _ (List.mem_map.2 ⟨_, (h.stored i m).1, rfl⟩) ne, List.mem_of_mem_filter (p := fun y => decide (y.1 ≠ 2)) ?_⟩
    rw [k.stored]
    exact List.mem_filter.2 ⟨List.mem_map.2 ⟨_, (h.stored i m).2, rfl⟩, decide_eq_true ne⟩
end MoulinMajority.Adaptive.Witness.Reshare
