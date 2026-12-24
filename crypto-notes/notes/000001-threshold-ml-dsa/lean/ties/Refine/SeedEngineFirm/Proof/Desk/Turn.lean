import Refine.SeedEngineFirm.Proof.Desk.Chain
/-! # The desk: each step keeps its turn -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Vectors
open Refine.SeedEngineFirm.Desk (Move naming sole partAt repliesAt shownAt)
variable {P : Plan} {r : ℕ} {m : List Bytes} {x : Desk}

/-- The lengths and the turn of a desk. -/
structure Sound (P : Plan) (x : Desk) : Prop where
  logs : x.log.length = x.views.length ∧ x.views.length < cap ∧ (x.commits = [] ∨ x.commits.length = (ranks P).length)
  turn : ∀ r ∈ x.next, r ≤ rounds P + 1 → (x.views = [] ∧ r ≤ 1 ∨ x.views.length = max r 1) ∧ ((revealIn P r).isSome → x.commits ≠ []) ∧
    (2 ≤ r → ∀ p ∈ locks P, ∀ u ∈ (step P p).public, (x.publics u.val).There)
/-- The desk at the start of a step, and the step. -/
def opened (x : Desk) : Desk := if x.views = [] then { x with views := [x.g], log := x.log ++ [[]], passed := none } else { x with passed := none }
def moved (P : Plan) (x : Desk) (m : List Bytes) (r : ℕ) : Move :=
  if r = 0 then (opened x).join P m else if r ≤ rounds P then (opened x).round P m r else (opened x).unlock P m
theorem step_eq' (e : x.next = some r) (t : ¬ (m.length ≠ (ranks P).length ∨ rounds P + (if P.run then 0 else 1) < r)) :
    coordinateFirm P x m = ((moved P x m r).1, { (moved P x m r).2 with next := (if (moved P x m r).1.toBool ∧ (moved P x m r).2.passed ≠ some false then
      some (if r = 0 ∧ x.commits = [] then 0 else r + 1) else none) }) := by
  simp only [coordinateFirm, e, if_neg t]; rfl
theorem step_order (t : ∀ r ∈ x.next, m.length ≠ (ranks P).length ∨ rounds P + (if P.run then 0 else 1) < r) :
    coordinateFirm P x m = (.error .order, x) := by
  unfold coordinateFirm
  split
  · rfl
  · exact if_pos (t _ ‹_›)
theorem opened_same : (opened x).commits = x.commits ∧ (opened x).toCoordinator = x.toCoordinator := by
  unfold opened; split <;> exact ⟨rfl, rfl⟩
theorem Sound.starts (s : Sound P x) (e : x.next = some r) (hr : r ≤ rounds P + 1) :
    (opened x).views.length = max r 1 ∧ (opened x).log.length = max r 1 := by
  have a := (s.turn r e hr).1
  have b := s.logs.1
  unfold opened
  split
  · rename_i c
    simp only [c, List.length_nil, true_and] at a b
    simp only [List.length_singleton, List.length_append, b]
    omega
  · rename_i c
    exact ⟨a.resolve_left fun d => c d.1, b.trans (a.resolve_left fun d => c d.1)⟩
theorem naming_snd {bad next} (Q : Desk → Prop) (a : Q x) (b : Q next.2) : Q (naming P x bad next).2 := by
  unfold naming; split <;> assumption
theorem listed_same (y : Desk) (a b rings f) : ∃ c, (Desk.listed P y m a b rings f).2 = { y with passed := c } :=
  (naming_cases _ _).elim (fun ⟨_, e⟩ => ⟨y.passed, congrArg Prod.snd e⟩) fun ⟨_, e⟩ => ⟨_, congrArg Prod.snd e⟩
theorem join_same (y : Desk) : (y.join P m).2.views = y.views ∧ (y.join P m).2.log.length = y.log.length ∧
    ((y.join P m).2.commits = y.commits ∨ (y.join P m).2.commits = m) := by
  unfold Desk.join
  dsimp only
  refine naming_snd (fun z => z.views = y.views ∧ z.log.length = y.log.length ∧ (z.commits = y.commits ∨ z.commits = m)) ⟨rfl, rfl, .inl rfl⟩ ?_
  split
  · exact ⟨rfl, rfl, .inr rfl⟩
  · obtain ⟨_, e⟩ := listed_same (P := P) (m := m) { y with log := y.log.set 0 m } (tallyName y.g 0 joinNo) y.g [.K] id
    rw [e]
    exact ⟨rfl, List.length_set .., .inl rfl⟩
theorem unlock_same (y : Desk) : (y.unlock P m).2 = y := naming_snd (· = y) rfl (naming_snd (· = y) rfl rfl)

variable (h : FirmOk P)
include h
theorem kept_there {L : List ℕ} (hL : ∀ p ∈ L, p < P.steps.val.length) {v : ℕ → Vec} {u : ℕ} (t : (v u).There ∨ ∃ p ∈ L,
    (decode (step P p).ring (step P p).count.val (shownAt P m r p)).isSome ∧ ∃ a ∈ (step P p).public, a.val = u) : (keptOf P r m L v u).There := by
  induction L generalizing v with
  | nil => simpa [keptOf] using t
  | cons p L ih =>
    refine ih (fun q hq => hL q (by simp [hq])) ?_
    simp only [List.mem_cons, exists_eq_or_imp, ← or_assoc] at t
    refine t.imp_left fun t => ?_
    cases e : decode (step P p).ring (step P p).count.val (shownAt P m r p) with
    | none => simpa [e] using t
    | some y =>
      have := (has_of_decode (h.toFramed.sized (hL p (by simp))).ring e).there
      cases q : (step P p).public with
      | none => simpa [e, q, put] using t
      | some a =>
        by_cases c : u = a.val
        · simpa [e, q, put, c] using this
        · simpa [e, q, put, c, Ne.symm c] using t
theorem lock_facts {p : ℕ} (hp : p ∈ locks P) : 1 ≤ rounds P ∧ p < P.steps.val.length ∧ (step P p).round.val = 1 ∧
    (∃ j, (step P p).kind = .Note j) ∧ (step P p).ring = .Bit ∧ (step P p).count.val = 512 := by
  cases e : P.run
  swap
  · rw [(h.online e).unlinked.2.2.2.2.1] at hp; cases hp
  obtain ⟨c, -, -, -, a, -⟩ := (h.batch e).tally
  have f := (h.batch e).locks.1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨⟨b1, b2, b3, b4⟩, b5⟩ := (List.forall₂_iff_get.1 f).2 i hi (f.length_eq ▸ hi)
  exact ⟨by omega, b1, b5, ⟨_, b2⟩, b3, b4⟩
theorem lock_shown (g : Good P 1 m) {p : ℕ} (hp : p ∈ locks P) :
    p ∈ places P 1 ∧ (decode (step P p).ring (step P p).count.val (shownAt P m 1 p)).isSome := by
  obtain ⟨h2, lt, ro, ⟨t, k⟩, -⟩ := lock_facts h hp
  have mem := (h.toFramed.mem_places le_rfl h2).2 ⟨lt, ro⟩
  obtain ⟨i, hi, home⟩ := home_exists h.laid le_rfl h2 mem
  have ok := (h.steps _ lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [k] at ok
  obtain ⟨s, _, c⟩ | ⟨q, c⟩ := load_cases (spaced h.laid) le_rfl h2 (load_mem hi)
  · rw [keys, Load.places, c.carry] at home
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 home
    have := (c.places e he).2.2.1
    rw [unpacked_of_kind h.toFramed lt (by rw [k]; nofun) (by rw [k]; nofun)] at this
    cases this
  rw [keys, c.places] at home
  obtain rfl : p = q := by simpa using home
  obtain ⟨-, -, w, e⟩ := id c.place
  have : t.val ∈ (Desk.sendersAt P 1 i).map (holder P) := by
    rw [senders_listed h.carried le_rfl h2 hi, c.senders, ok.2.1]
    exact mem_listed.2 ⟨ok.1, Nat.testBit_two_pow_self⟩
  obtain ⟨j, hj, -⟩ := List.mem_map.1 this
  exact ⟨mem, (list_shown h.carried le_rfl h2 hi (e ▸ (single_list w).2 ⟨rfl, t, .inr k⟩) hj
    fun n => (g j (mem_sendersAt.1 hj).1).2 ⟨i, hi, hj, n⟩).2⟩
theorem reveal_early (hr : r ≤ 1) : revealIn P r = none := Option.eq_none_iff_forall_ne_some.2 fun _ e => by
  have := (revealIn_some h e).2.1; omega
/-- **Each step keeps the lengths and the turn.** -/
theorem Sound.moves (s : Sound P x) (m : List Bytes) : Sound P (coordinateFirm P x m).2 := by
  by_cases t : ∀ r ∈ x.next, m.length ≠ (ranks P).length ∨ rounds P + (if P.run then 0 else 1) < r
  · rwa [step_order t]
  obtain ⟨r, e, t⟩ : ∃ r, x.next = some r ∧ ¬ (m.length ≠ (ranks P).length ∨ rounds P + (if P.run then 0 else 1) < r) := by
    simpa only [not_forall, exists_prop, Option.mem_def] using t
  have hr : r ≤ rounds P + 1 := by have := mt Or.inr t; split at this <;> omega
  have hm : m.length = (ranks P).length := not_not.1 (mt Or.inl t)
  obtain ⟨o1, o2⟩ := s.starts e hr
  obtain ⟨o3, o4⟩ := opened_same (x := x)
  have small : max r 1 + 1 < cap := by have := h.kind.2.2.2.2.2; rw [cap_eq]; omega
  have logs : (opened x).log.length = (opened x).views.length ∧ (opened x).views.length < cap ∧
    ((opened x).commits = [] ∨ (opened x).commits.length = (ranks P).length) := ⟨o2.trans o1.symm, by omega, o3 ▸ s.logs.2.2⟩
  rw [step_eq' e t, moved]
  by_cases c0 : r = 0
  · rw [if_pos c0]
    obtain ⟨j1, j2, j3⟩ := join_same (P := P) (m := m) (opened x)
    refine ⟨⟨by rw [j1, j2]; exact logs.1, j1 ▸ logs.2.1, j3.elim (fun a => a ▸ logs.2.2) fun a => .inr ((congrArg _ a).trans hm)⟩, fun k hk _ => ?_⟩
    have : k ≤ 1 := by
      obtain ⟨-, a⟩ := Option.ite_none_right_eq_some.1 (Option.mem_def.1 hk)
      rw [← Option.some.inj a]; split <;> omega
    exact ⟨.inr (by rw [j1, o1]; omega), by simp [reveal_early h this], by omega⟩
  rw [if_neg c0]
  by_cases c1 : r ≤ rounds P
  swap
  · rw [if_neg c1, unlock_same]
    refine ⟨logs, fun k hk q => ?_⟩
    obtain ⟨-, a⟩ := Option.ite_none_right_eq_some.1 (Option.mem_def.1 hk)
    rw [if_neg fun z => c0 z.1] at a
    have := Option.some.inj a; omega
  rw [if_pos c1]
  obtain ⟨_, q⟩ | ⟨g, -, q⟩ := round_cases (P := P) (x := opened x) (m := m) (r := r) <;> rw [q]
  · exact ⟨logs, fun k hk => by simp [Except.toBool] at hk⟩
  have tl : (tailsOf P r m).length = (ranks P).length := by simp [tailsOf]
  have next : (after P r m (opened x)).log.length = (after P r m (opened x)).views.length ∧ (after P r m (opened x)).views.length < cap ∧
      ((after P r m (opened x)).commits = [] ∨ (after P r m (opened x)).commits.length = (ranks P).length) := by
    simp only [after, List.length_append, List.length_singleton, o1, o2, true_and]
    exact ⟨small, by split; exacts [.inr tl, logs.2.2]⟩
  obtain ⟨_, q⟩ | ⟨_, _, q, -⟩ := ending_cases (P := P) (x := opened x) (m := m) (r := r) <;> rw [q]
  · exact ⟨next, fun k hk => by simp [Except.toBool] at hk⟩
  refine ⟨next, fun k hk _ => ?_⟩
  obtain ⟨-, a⟩ := Option.ite_none_right_eq_some.1 (Option.mem_def.1 hk)
  rw [if_neg fun z => c0 z.1] at a
  obtain rfl := Option.some.inj a
  refine ⟨.inr (by simp only [after, List.length_append, List.length_singleton, o1]; omega), fun z => ?_, fun _ p hp u hu => ?_⟩
  · have z : (commitIn P r).isSome := z
    have := h.toFramed.preparers_card
    simp only [after, if_pos z]
    rw [← List.length_pos_iff, tl, ranks_card h]; omega
  · refine kept_there h (fun q hq => ((h.toFramed.mem_places (by omega) c1).1 hq).1) ?_
    by_cases c : r = 1
    · subst c
      exact .inr ⟨p, (lock_shown h g hp).1, (lock_shown h g hp).2, u, hu, rfl⟩
    · exact .inl (o4 ▸ (s.turn r e hr).2.2 (by omega) p hp u hu)

end Refine.SeedEngineFirm.Proof.Desk
