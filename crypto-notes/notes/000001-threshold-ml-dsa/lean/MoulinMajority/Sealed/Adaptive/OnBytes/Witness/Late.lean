import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.LateSteps
import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.Run
/-! # The run with copies, End and a later fall -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Witness
open Classical Finset Common Common.Threshold Common.Hop
open Function hiding eval
open MoulinMajority.Adaptive.Sessions
open Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Witness (path_of_still calm_start)
open MoulinMajority.Adaptive.Sealed.Witness (script_none)
open MoulinMajority.Sealed.OnBytes.Run (Turns.input Turns.deskAt Turns.saidAt Turns.ageOf Turns.Runs Turns.course)
open MoulinMajority.ByteMove.Run (Tri Sit)
open MoulinMajority.Witness.More (fineTable)
variable {G : Setup} {V : Type}

/-- The count of steps of process 0. -/
def aged (s : Store G × Desk G V) : ℕ := (s.2.procs 0).elim 0 (·.age)
/-- Up to turn m the steps on the inputs x carry the task t and rising numbers. -/
def Rising (N : Setting G V) (o : Tables G) (x : ℕ → Party G → Command (types G V) ⊕ Bid) (w₀ : Config (onBytes N)) (t : Task G) (m : ℕ) : Prop := ∀ k < m, ∀ j, aged (trail N o x w₀ j k) ≤ aged (trail N o x w₀ j (k + 1)) ∧
  ∀ z ∈ (heard N o x w₀ j k).2, z.1 = t ∧ z.2.2 = aged (trail N o x w₀ j k) ∧ aged (trail N o x w₀ j k) < aged (trail N o x w₀ j (k + 1))
/-- The run with no fall, turn by turn. -/
structure Going (N : Setting three Unit) (o : Tables three) (c : Course) (w₀ : Config (onBytes N)) : Prop where
  (starts : ((), w₀) ∈ (fixed o (play N fun _ => pure ())).support) (fresh : w₀.log.events = []) (empty : ∀ j, (w₀.state j).2 = {})
  (marks : Rising N o c.input w₀ (.batch univ c.key.up 4) 27) (inside : ∀ k, 1 ≤ k → k < 27 → ∀ j, ∃ a ∈ (trail N o c.input w₀ j k).2.procs 0, Inside k a)
  (signs : ∀ j, ∃ m, (heard N o c.input w₀ j 21).1 = .octets m)
theorem course_at (numbered : Bytes) (apart : ∀ N : Setting three Unit, N.home = 0 → N.committee = numbered → N.Apart) :
    ∃ (N : Setting three Unit) (o : _) (c : Course), (Shaped N numbered ∧ c.key.committee = 0 ∧ c.task.length < 2 ^ 10 ∧ c.r.msg = []) ∧ N.Apart ∧
      Law.Calls startsBatch N.driver 0 ∧ ∀ o', Alike o o' → ∃ w₀, Going N o' c w₀ := by
  obtain ⟨key, xs, w, s, task, B, W, o₀, home, short, no, m, has, run⟩ := Turns.course numbered fun N₀ a b =>
    apart ⟨.ret ((), fun _ => false), fun _ _ => 0, N₀.home, N₀.committee, fun _ => []⟩ a b
  obtain ⟨ys, z, sub, hp, hf, hz, -⟩ := path_of_still (Sealed.Witness.Single.alone single_three) (calm_start []) (g := fineTable) (still_drive (G := three) (C := ∅) xs m)
  have kp := kept_up (s := s) (congrArg (·.2.stored) hz) key
  let l₀ := MoulinMajority.Sealed.OnBytes.Run.Turns.kept s key
  let N := keeps (ys.map .move) key.up numbered
  let N₀ := MoulinMajority.Sealed.OnBytes.Run.Turns.setting xs key numbered
  let r₀ : Request (MoulinMajority.Sessions.types Tri Unit) := ⟨MoulinMajority.Sessions.holding Tri Unit (fun _ _ => 3) (l₀.map (·.2.1)) key, univ, [], .attempts [0]⟩
  let c : Course := ⟨key, task, B, W, upRequest (C := ∅) r₀⟩
  refine ⟨N, lifted (C := ∅) o₀, c, ⟨keeps_shaped .., home, short, rfl⟩, apart _ rfl rfl, script_none _ _ fun x u => ?_, fun o al => ?_⟩
  · obtain ⟨y', u', rfl⟩ := List.mem_map.1 u
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 (sub.subset u')
    have := List.countP_eq_zero.1 no y my
    rcases y with ⟨_, _ | _ | _⟩ | _ | _ | _ | _
    all_goals first | rfl | exact absurd rfl this
  obtain ⟨ora, R⟩ := run _ (alike_down al)
  have low : (fun y => o (.inl y)) = fineTable := funext ora
  let w₀ := begun N () z (kept z key.up) 0 0
  let dk := Turns.deskAt N₀ (down (C := ∅) o) key task B W r₀ (MoulinMajority.Sessions.mine l₀)
  let sd := Turns.saidAt N₀ (down (C := ∅) o) key task B W r₀ (MoulinMajority.Sessions.mine l₀)
  have st (j : Party three) : w₀.state j = ((mine (kept z key.up) j, fun _ => 0, 0), {}) := by simp only [w₀, begun, hf, List.not_mem_nil, if_false]; rfl
  have inp (k) (j : Party three) : c.input k j = upBidden (C := ∅) (Turns.input key task B W r₀ k j) := by
    unfold Course.input Turns.input; split_ifs <;> rfl
  have tr (j : Party three) (k) : trail N o c.input w₀ j k = (upStore (C := ∅) (MoulinMajority.Sessions.mine l₀ j, fun _ => 0, 0), (dk j k).up) := by
    induction k with
    | zero => rw [trail, st, kp, mine_up (G := three) (C := ∅) l₀]; rfl
    | succ k ih => rw [trail, ih, inp]; exact congrArg (·.2) (step_up N N₀.driver o ..)
  have hd (j : Party three) (k) : heard N o c.input w₀ j k = upWord (sd j k) := by rw [heard, tr, inp]; exact congrArg (·.1) (step_up N N₀.driver o ..)
  have age (j : Party three) (k) : aged (trail N o c.input w₀ j k) = Turns.ageOf (dk j k) := by
    rw [tr, aged, Turns.ageOf]; show (((dk j k).procs 0).map _).elim _ _ = _; cases (dk j k).procs 0 <;> rfl
  refine ⟨w₀, play_mem (low ▸ hp) 0 0 ((PMF.mem_support_pure_iff ..).2 rfl), by simp only [w₀, begun, hf, List.map_nil], fun j => by rw [st], fun k u j => ?_, fun n u hn i => ?_, fun j => ?_⟩
  · rw [age, age, hd]
    refine ⟨(R.marks k u j).1, fun y e => ?_⟩
    obtain ⟨b, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨congrArg (MoulinMajority.Task.up (G := three) (C := ∅)) ((R.marks k u j).2 b e').1, ((R.marks k u j).2 b e').2⟩
  · obtain ⟨a, ma, lv, p₁, p₂, p₃⟩ := R.inside n u hn i
    refine ⟨MoulinMajority.Sealed.OnBytes.Proc.up (G := three) (C := ∅) a, by rw [tr]; exact congrArg (Option.map _) ma, lv, by rwa [up_depth (G := three) (C := ∅) a, up_waits (G := three) (C := ∅) a], fun a b => (up_ready _).trans (p₂ a b), fun u => ?_⟩
    obtain ⟨b, mb, wt, ec⟩ := p₃ u
    exact ⟨upPhase (G := three) (C := ∅) b, congrArg (Option.map _) mb, (Option.isSome_map ..).trans wt,
      fun v => ec ((congrArg (·.echo) (up_faceAt (G := three) (C := ∅) b)).symm.trans v)⟩
  · have word (k) (u : k < 6) : ∃ m, (heard N o c.input w₀ j (k + 21)).1 = .octets m := ⟨_, (congrArg (·.1) (hd j _)).trans (congrArg (MoulinMajority.Sealed.OnBytes.Word.up (G := three) (C := ∅)) (R.phase k u j))⟩
    exact word 0 (by decide)

variable {N : Setting three Unit} {o : Tables three} {c : Course} {w₀ : Config (onBytes N)}
theorem input_reply {k} (h₁ : 1 ≤ k) (h : k ≤ 19) (j) : ∃ y, c.input k j = .inr (.feed 0 (.reply y)) := ⟨_, by rw [Course.input, if_neg (by omega), if_pos h]⟩
theorem late_bid : ∀ k < 21, ∀ j, ∃ b, c.late k j = .inr b := fun k u j => by
  rw [Course.late]; split_ifs
  exacts [(Nat.eq_zero_or_pos k).elim (fun e => e ▸ ⟨_, rfl⟩) fun e => let ⟨_, e⟩ := input_reply e (by omega) j; ⟨_, e⟩, ⟨_, rfl⟩,
    let ⟨_, e⟩ := input_reply (k := k - 1) (by omega) (by omega) j; ⟨_, e⟩]
attribute [local irreducible] trail heard stepOf took
/-- The process after the first reply: End can disclose, its next step carries its number, and the ready process is its kin. -/
theorem Going.second (h : Going N o c w₀) : ∃ (a : Party three → Proc three) (rid : Dig), ∀ j, (trail N o c.input w₀ j 2).2.procs 0 = some (a j) ∧ (trail N o c.input w₀ j 2).2.procs 1 = none ∧
    Inside 2 (a j) ∧ ((a j).memory.phases 0 = none ∧ commits (a j).memory = false) ∧ (a j).t = .batch univ c.key.up 4 ∧ (a j).rid = rid ∧
    (heard N o c.input w₀ j 2).2 = some ((a j).t, (a j).rid, (a j).age) ∧ ∃ b ∈ (trail N o c.input w₀ j 20).2.procs 0, Inside 20 b ∧ Kin (a j) b := by
  choose a ha ia using h.inside 2 (by decide) (by decide)
  have step {j k a} (h₁ : 1 ≤ k) (h₂ : k ≤ 19) (ha : (trail N o c.input w₀ j k).2.procs 0 = some a) : ∃ y, let r := took N o j (trail N o c.input w₀ j k).1 (trail N o c.input w₀ j k).2.armed a (.reply y)
      (trail N o c.input w₀ j (k + 1)).2.procs 1 = (trail N o c.input w₀ j k).2.procs 1 ∧ (r = none → (trail N o c.input w₀ j (k + 1)).2.procs 0 = some a) ∧
      ∀ z, r = some z → (∃ n, (trail N o c.input w₀ j (k + 1)).2.procs 0 = some { z.2 with age := n }) ∧ (z.2.depth ≠ 0 → (heard N o c.input w₀ j k).2 = some (z.2.t, z.2.rid, a.age)) := by
    obtain ⟨y, e⟩ := input_reply (c := c) h₁ h₂ j
    refine ⟨y, ?_⟩
    rw [trail, heard, e]; exact feed_cases ha _
  have kin (j) (k) : k ≤ 18 → ∃ b ∈ (trail N o c.input w₀ j (k + 2)).2.procs 0, Kin (a j) b := by
    induction k with
    | zero => exact fun _ => ⟨_, ha j, rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      intro u
      obtain ⟨b, hb, kb⟩ := ih (by omega)
      obtain ⟨b', hb', -, deep, -⟩ := h.inside (k + 2) (by omega) (by omega) j
      cases hb.symm.trans hb'
      obtain ⟨y, -, same, moved⟩ := step (k := k + 2) (by omega) (by omega) hb
      rcases Option.eq_none_or_eq_some _ with e | ⟨z, e⟩
      · exact ⟨b, same e, kb⟩
      obtain ⟨⟨n, p⟩, -⟩ := moved z e
      have q := reply_kin (by have := (deep (by omega)).1; omega) e
      exact ⟨_, p, q.1.trans kb.1, q.2.1.trans kb.2.1, q.2.2.1.trans kb.2.2.1, q.2.2.2.trans kb.2.2.2⟩
  have named (j) : ∃ l, decodeParts (encode [MoulinMajority.ByteMove.Run.zeros 64, counted [0], c.r.msg]) = some (List.ofFn (a j).rid :: l) := by
    obtain ⟨b, hb, kb⟩ := kin j 18 le_rfl
    obtain ⟨m, e⟩ := h.signs j
    have hb : (trail N o c.input w₀ j 21).2.procs 0 = some b := by
      rw [trail, show c.input 20 j = .inl (.sign c.r) from rfl, stepOf_eq]; exact hb
    rw [heard] at e
    exact kb.2.1 ▸ sign_names hb e
  refine ⟨a, (a ⟨0, by decide⟩).rid, fun j => ?_⟩
  obtain ⟨a₁, h₁, i₁⟩ := h.inside 1 le_rfl (by decide) j
  obtain ⟨y₁, n₁, same₁, moved₁⟩ := step (k := 1) le_rfl (by decide) h₁
  obtain ⟨y₂, -, same₂, moved₂⟩ := step (k := 2) (by decide) (by decide) (ha j)
  have d₁ := (i₁.2.1 (by decide)).1
  have d₂ := ((ia j).2.1 (by decide)).1
  have o₁ := open_cases (N := N) (o := o) (i := j) (w₀.state j) 0 c.task 0 0
  have t₁ : trail N o c.input w₀ j 1 = (stepOf N o j (w₀.state j) (.inr (.open 0 c.task 0 0))).2 := by rw [trail, trail]; rfl
  dsimp only at o₁
  rw [← t₁, h.empty] at o₁
  obtain e₁ | ⟨t, u, v, parts, ok, e₁⟩ := o₁
  · rw [e₁] at h₁; cases h₁
  have mark : (heard N o c.input w₀ j 2).2 = some ((a j).t, (a j).rid, (a j).age) := by
    obtain ⟨a₃, h₃, -, i₃, -⟩ := h.inside 3 (by decide) (by decide) j
    have d₃ := (i₃ (by decide)).1
    rcases Option.eq_none_or_eq_some _ with e | ⟨z, e⟩
    · cases (same₂ e).symm.trans h₃; omega
    obtain ⟨⟨n, p⟩, m⟩ := moved₂ z e
    cases p.symm.trans h₃
    have q := reply_kin (by omega) e
    rw [m (by change z.2.depth + 1 = 3 at d₃; omega), q.1, q.2.1]
  obtain ⟨b, hb, kb⟩ := kin j 18 le_rfl
  obtain ⟨b', hb', ib⟩ := h.inside 20 (by decide) (by decide) j
  cases hb.symm.trans hb'
  refine ⟨ha j, by rw [n₁, e₁]; simp, ia j, ?_, ((h.marks 2 (by decide) j).2 _ mark).1, ?_, mark, b, hb, ib, kb⟩
  · obtain rfl : a₁ = { t := t, source := u, nonce := v, parts := parts } := by rw [e₁] at h₁; simpa using h₁.symm
    rcases Option.eq_none_or_eq_some _ with e | ⟨z, e⟩
    · have := (same₁ e).symm.trans (ha j)
      rw [← Option.some.inj this] at d₂; omega
    obtain ⟨⟨n, p⟩, -⟩ := moved₁ z e
    have q := Option.some.inj ((ha j).symm.trans p)
    have lv := (ia j).1
    rw [q] at lv ⊢
    exact first_early (by rwa [trail_store]) e lv
  · obtain ⟨_, e⟩ := named j
    obtain ⟨_, e'⟩ := named ⟨0, by decide⟩
    exact List.ofFn_injective (List.cons.inj (Option.some.inj (e.symm.trans e'))).1
theorem Going.late (h : Going N o c w₀) : ∃ rid, let t : Task three := .batch univ c.key.up 4
    ∀ w ∈ outcomes o (copied c N) w₀, ∀ i, ∀ y ∈ outcomes o (ending N {i}ᶜ fun _ => 1) w.2, (∀ j ≠ i, ∃ m n, y.1 j = some (.octets m, some (t, rid, n))) ∧
      fallen y.2 = ∅ ∧ Budget (asRead y.2).log ∧ (∀ j, ∃ a ∈ (y.2.state j).2.procs 0, Inside 20 a ∧ a.rid = rid) ∧
      (∀ z : Config (onBytes N), (∀ j, z.log.Corrupt j ↔ j = i) → (∀ j, stepsOf z j = stepsOf y.2 j) → Forked (asRead z).log (fun _ => 2) ∧ ¬ Budget (asRead z).log) ∧
      ∀ j b, Discloses N o j (w.2.state j) 1 b → Discloses N o j (y.2.state j) 0 b := by
  obtain ⟨a, rid, A⟩ := h.second
  refine ⟨rid, fun w mw i y my => ?_⟩
  have low (j k) (u : k ≤ 2) : trail N o c.late w₀ j k = trail N o c.input w₀ j k := by
    induction k with
    | zero => rw [trail, trail]
    | succ k ih => rw [trail, trail, ih (by omega), Course.late, if_pos (by omega)]
  have shift (j k) : c.late (k + 3) j = c.input (k + 2) j := by rw [Course.late, if_neg (by omega), if_neg (by omega)]; rfl
  have both (j k) (u : k ≤ 17) : stepOf N o j (beside (a j) (trail N o c.input w₀ j (k + 2))) (c.input (k + 2) j) =
      (heard N o c.input w₀ j (k + 2), beside (a j) (trail N o c.input w₀ j (k + 3))) := by
    obtain ⟨x, e⟩ := input_reply (c := c) (k := k + 2) (by omega) (by omega) j
    obtain ⟨b, hb, -⟩ := h.inside (k + 2) (by omega) (by omega) j
    rw [heard, trail.eq_2 (k := k + 2), e]; exact feed_beside hb ..
  have copy (j) : stepOf N o j (trail N o c.late w₀ j 2) (c.late 2 j) = ((.nothing, none), beside (a j) (trail N o c.input w₀ j 2)) := by
    rw [low j 2 le_rfl, show c.late 2 j = .inr (.copy 0 1) from rfl, copy_eq _ (A j).2.1, (A j).1]; rfl
  have high (j k) (u : k ≤ 18) : trail N o c.late w₀ j (k + 3) = beside (a j) (trail N o c.input w₀ j (k + 2)) := by
    induction k with
    | zero => rw [trail, copy]
    | succ k ih => rw [trail, ih (by omega), shift, both j k (by omega)]
  have told (j k) (u : k ≤ 17) : heard N o c.late w₀ j (k + 3) = heard N o c.input w₀ j (k + 2) := by rw [heard, high j k (by omega), shift, both j k u]
  have age (b) (s : Store three × Desk three Unit) : aged (beside b s) = aged s := by rw [aged, beside_zero, aged]
  have rise : Rising N o c.late w₀ (.batch univ c.key.up 4) 21 := fun k u j => by
    obtain v | rfl | v := lt_trichotomy k 2
    · rw [low j k v.le, low j (k + 1) v, heard, low j k v.le, Course.late, if_pos v, ← heard]; exact h.marks k (by omega) j
    · rw [high j 0 (by decide), heard, copy, low j 2 le_rfl, age]; exact ⟨le_rfl, nofun⟩
    · obtain ⟨k, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
      rw [high j k (by omega), high j (k + 1) (by omega), told j k (by omega), age, age]; exact h.marks (k + 2) (by omega) j
  obtain ⟨r, mr, mw⟩ := mem_then.1 (show w ∈ outcomes o (_ >>= fun _ => pure ()) w₀ from mw)
  cases mem_done.1 mw
  obtain ⟨up, st, sp⟩ := turns_each c.late h.fresh 21 late_bid r mr
  have st (j) : r.2.state j = beside (a j) (trail N o c.input w₀ j 20) := (st j).trans (high j 18 le_rfl)
  obtain ⟨got, T⟩ := hears_each {i}ᶜ (fun _ => .feed 1 .stop) id injective_id r.2 y my
  have one (j) : (r.2.state j).2.procs 1 = some (a j) := by rw [st]; simp [beside]
  choose m b stop using fun j => stop_eq (N := N) (o := o) (i := j) (one j) (A j).2.2.1.1 (((A j).2.2.1.2.1 (by decide)).2 le_rfl)
    (by have := ((A j).2.2.1.2.1 (by decide)).1; omega) (A j).2.2.2.1
  have stop (j) : stepOf N o j (r.2.state j) (.inr (.feed 1 .stop)) = ((.octets (m j), some (.batch univ c.key.up 4, rid, (a j).age)), beside (b j) (r.2.state j)) := by
    rw [stop, (A j).2.2.2.2.1, (A j).2.2.2.2.2.1]
  have yes {j} (u : j ≠ i) : (j ∈ ({i}ᶜ : Finset (Party three)) ∧ ∃ k, id k = j) ∧ ¬ r.2.log.Corrupt j := ⟨⟨by simpa using u, j, rfl⟩, up j⟩
  have zero (j) : (y.2.state j).2.procs 0 = (trail N o c.input w₀ j 20).2.procs 0 ∧ (y.2.state j).1 = (r.2.state j).1 := by
    rw [T.state]; split_ifs
    · rw [stop, beside_zero, st, beside_zero]; exact ⟨rfl, rfl⟩
    · rw [st, beside_zero]; exact ⟨rfl, rfl⟩
  have stands (j) : ¬ y.2.log.Corrupt j := (T.bad j).not.2 (up j)
  have fl : fallen y.2 = ∅ := eq_empty_of_forall_notMem fun j u => stands j (mem_fallen.1 u)
  have task {z : Config (onBytes N)} (same : ∀ j, stepsOf z j = stepsOf y.2 j) {j run x u} {t' : Task three} {rid' n notes}
      (e : .step j run x (u, some (t', rid', n)) notes ∈ (asRead z).log.events) : t' = .batch univ c.key.up 4 := by
    obtain ⟨_ | _, e, v⟩ := List.mem_map.1 e <;> cases v
    have := mem_steps.2 ⟨_, _, e⟩
    have old (x) (e : (x, u, some (t', rid', n)) ∈ stepsOf r.2 j) : t' = .batch univ c.key.up 4 := by
      rw [sp, List.mem_reverse, List.mem_map] at e
      obtain ⟨k, lt, e⟩ := e
      exact ((rise k (List.mem_range.1 lt) j).2 _ (congrArg (·.2.2) e)).1
    rw [same, T.steps] at this
    split_ifs at this
    · rw [stop] at this
      exact (List.mem_cons.1 this).elim (fun e => (Prod.mk.inj (Option.some.inj (congrArg (·.2.2) e))).1) (old _)
    · exact old _ this
  refine ⟨fun j u => ⟨_, _, (got j).trans ((if_pos ⟨(yes u).1.1, up j⟩).trans (congrArg (some ·.1) (stop j)))⟩, fl, ⟨?_, fun j _ _ _ t' rid' _ _ e => ?_⟩, fun j => ?_,
    fun z bad same => ⟨⟨?_, fun j _ _ _ t' rid' _ _ e => ?_⟩, fun bud => ?_⟩, fun j x ⟨p, hp, d, hd, e⟩ => ?_⟩
  · rw [read_fallen, fl]; exact fun _ => by simp
  · refine ⟨i, task (fun _ => rfl) e ▸ mem_univ _, (asRead_bad ..).not.2 (stands i), ?_⟩
    rw [ages_steps, T.steps, if_neg fun u => by simpa using u.1.1, sp, List.filterMap_reverse, List.nodup_reverse, List.filterMap_map]
    refine (rising (a := fun k => aged (trail N o c.late w₀ i k)) 21 fun k u => ⟨(rise k u i).1, fun v e => ?_⟩).1
    obtain ⟨b, e₁, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ((rise k u i).2 b (Option.filter_eq_some_iff.1 e₁).1).2
  · obtain ⟨p, hp, ip, kp⟩ := (A j).2.2.2.2.2.2.2
    exact ⟨p, (zero j).1.trans hp, ip, kp.2.1.trans (A j).2.2.2.2.2.1⟩
  · rw [read_fallen, show fallen z = {i} by ext j; rw [mem_fallen, bad, mem_singleton]]
    exact fun ρ => (card_le_card inter_subset_right).trans (by simp [Setup.f])
  · refine (card_le_card (t := {i}ᶜ) fun g u => ?_).trans (by rw [card_compl, card_singleton]; exact le_rfl)
    exact mem_compl.2 fun v => (mem_filter.1 u).2.1 ((asRead_bad ..).2 ((bad g).2 (mem_singleton.1 v)))
  · have ends {j} (u : j ≠ i) : stepsOf z j = (.inr (.feed 1 .stop), .octets (m j), some (.batch univ c.key.up 4, rid, (a j).age)) :: stepsOf r.2 j := by
      rw [same, T.steps, if_pos (yes u), stop]
    obtain ⟨j, u⟩ := exists_ne i
    obtain ⟨run, n, e⟩ := mem_steps.1 (ends u ▸ List.mem_cons_self ..)
    obtain ⟨g, -, good, line⟩ := bud.2 _ _ _ _ _ _ _ _ (List.mem_map.2 ⟨_, e, rfl⟩)
    have v : g ≠ i := fun v => good ((asRead_bad ..).2 ((bad g).2 v))
    rw [ages_steps, ends v, List.filterMap_cons_some (b := (a g).age) (by simp), List.nodup_cons] at line
    refine line.1 (List.mem_filterMap.2 ⟨(c.late 3 g, heard N o c.late w₀ g 3), by rw [sp]; exact List.mem_reverse.2 (List.mem_map.2 ⟨3, by decide, rfl⟩), ?_⟩)
    rw [told g 0 (by decide), (A g).2.2.2.2.2.2.1, (A g).2.2.2.2.2.1]; simp
  · obtain ⟨q, hq, -, kq⟩ := (A j).2.2.2.2.2.2.2
    cases (one j).symm.trans hp
    exact ⟨q, (zero j).1.trans hq, d, by rw [kq.disclosed, (zero j).2]; exact hd, e⟩
theorem play_then {α : Type} {p : Net N α} {r} (h : ((), w₀) ∈ (fixed o (play N fun _ => pure ())).support) (m : r ∈ outcomes o p w₀) : r ∈ (fixed o (play N fun _ => p)).support := by
  obtain ⟨s, ms, K, g, e⟩ := mem_play.1 h
  cases mem_done.1 e
  exact mem_play.2 ⟨s, ms, K, g, m⟩
theorem lateFall : LateFall := by
  obtain ⟨bytes, apart⟩ := apart_bytes
  obtain ⟨N, o, c, ⟨sh, -⟩, ap, no, run⟩ := course_at bytes fun N _ => apart _ N single_three.1
  refine ⟨N, o, c, ap, no, fun o' al => ?_⟩
  obtain ⟨w₀, h⟩ := run o' al
  obtain ⟨rid, all⟩ := h.late
  obtain ⟨w, mw⟩ : (outcomes o' (copied c N) w₀).Nonempty := PMF.support_nonempty _
  have mp := play_then h.starts mw
  refine ⟨w, mp, c.key.up, rid, fun i => ?_⟩
  obtain ⟨y, my⟩ : (outcomes o' (ending N {i}ᶜ fun _ => 1) w.2).Nonempty := PMF.support_nonempty _
  obtain ⟨words, fl, bud, rdy, after, same⟩ := all w mw i y my
  have up (j) : ¬ y.2.log.Corrupt j := fun u => notMem_empty j (fl ▸ mem_fallen.2 u)
  have bad (j) : (y.2.log.add (.corrupt i)).Corrupt j ↔ j = i := by have := up j; simp_all [Log.Corrupt, Log.add]
  obtain ⟨fk, nb⟩ := after { y.2 with log := y.2.log.add (.corrupt i) } bad fun j => by simp [stepsOf, Log.add]
  have st (j) : (y.2.state j).1 = (w.2.state j).1 := kept_path (I := fun g => (g.state j).1 = (w.2.state j).1) (fun _ _ h => h)
    (fun g i run x h _ => (stepped_store g i run x j).trans h) _ _ rfl y my
  refine ⟨y, my, words, fl, bud, fun j => let ⟨a, ha, ia, e⟩ := rdy j; ⟨a, ha, ia.2.2.1 le_rfl (by decide), e⟩, _, mem_fall.2 (if_neg (up i)).symm,
    by ext j; rw [mem_fallen, bad, mem_singleton], fk, nb, _, fixed_unsealed .., fun j u => same j _ ?_⟩
  refine ended_opens (on_path mp).1 (subset_univ _) (by rw [sh.1, single_three.2.1]; exact subset_univ _) my (fun j u => words j (by simpa using u)) (fun k _ => ?_) (by simpa using u)
  by_cases v : k = i
  · subst v; simp [st]
  · simp [v]
end MoulinMajority.Adaptive.Sealed.OnBytes.Witness
