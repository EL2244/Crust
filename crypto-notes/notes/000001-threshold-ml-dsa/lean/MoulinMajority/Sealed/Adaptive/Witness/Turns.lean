import MoulinMajority.Sealed.Adaptive.Witness.Sim
import MoulinMajority.Sealed.Adaptive.Witness.Static
/-! # Each turn of the network -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sealed.Seen (At Before After Round Wave Carried whole none' ora)
open MoulinMajority.Sealed.Seen.Any (request loading phase waving g₁ sumAt)
open MoulinMajority.Witness (L lq)
open MoulinMajority.Witness.Keyed (A₁)
open Shared.Games Moulin.Proof
variable {G : Setup} {D : Form G Unit} {F : MoulinMajority.Sealed.Form (Old G) Unit} {o : Tables G} {K : Party G × Party G → Dig}
  {st : Party G → MoulinMajority.Sealed.Store (Old G)} {dec : Bytes → MoulinMajority.Sealed.Inner (Old G)} {key : MoulinMajority.KeyInfo} {v : ℕ → Vals} {T : MoulinMajority.Table (Old G)}
  {r : ℕ → MoulinMajority.Broadcast (Old G)} {N n : ℕ} {κ : MoulinMajority.PrepResult (Old G)} {p : Party G → MoulinMajority.ReadyBatch} {cw cz : ℕ → Vals} {P : Pick}
  {l : List MoulinMajority.KeyInfo} {c c' : Config (MoulinMajority.Sealed.layered F)} {x : Held G} {z : Both D} {j₀ : Party G} {E : Finset (Party G)} {w₀ : Config (layered D)}

variable (F dec key N l j₀) in
def course : Course G Unit := ⟨fun b => upInner (dec b), key.up, N, upRequest (request F key l), j₀⟩
abbrev ups (w : Party G → MoulinMajority.Sealed.Word (Old G)) : Party G → Word G := fun j => (w j).up
variable (o K st dec key v T r N κ p l) in
/-- The static run before turn n, and what the network holds then. -/
structure Facts (n : ℕ) (c : Config (MoulinMajority.Sealed.layered F)) (x : Held G) : Prop where
  zero : n = 0 → c = ⟨⟨([], ()), []⟩, fun i => (st i, {}), ()⟩
  one : n = 1 → At c st [] (whole (Old G) key 4) (MoulinMajority.Sealed.Seen.fresh (down o) st (whole (Old G) key 4)) ∧ ∀ i, drawn (x.w i) = (MoulinMajority.Sealed.Seen.fresh (down o) st (whole (Old G) key 4) i).nonce
  two : n = 2 → ∀ j, ∃ a ∈ (c.state j).2.procs 0, a.rid = x.rid ∧ ¬ ((a.memory.phases 0).isSome ∨ MoulinMajority.Sealed.commits a.memory)
  early : 2 ≤ n → n ≤ N → ∃ w pub, x.w = ups w ∧ Before (down o) K st dec key 4 T r (n - 1) pub c (x.th, w)
  late : ∀ m < 2, n = N + 1 + m → ∃ w pub, x.w = ups w ∧ After (down o) K st dec key 4 (MoulinMajority.Sealed.Seen.Any.points key v T κ) (loading key T r N κ) m (N + m) pub c (x.th, w)
  ready : ∀ m < 2, n = N + 3 + m → ∃ a rid th, At c st (if m = 0 then [] else [request F key l]) (whole (Old G) key 4) a ∧
    ∀ j, MoulinMajority.Sealed.Seen.Stand (whole (Old G) key 4) rid th (N + 2) (a j) ∧ MoulinMajority.Sealed.Seen.Ready key 4 (MoulinMajority.Sealed.Seen.Any.points key v T κ) p j (a j).memory
  wave : ∀ m, n = N + 5 + m → ∃ w pub, x.w = ups w ∧ Wave (down o) K st key 4 (MoulinMajority.Sealed.Seen.Any.points key v T κ) (phase key p) (request F key l) m pub c w
  second : N + 6 ≤ n → ∀ j, body (x.w₂ j) = (MoulinMajority.Sealed.Seen.bodyOf (waving key v T κ p 1 j) (MoulinMajority.Sealed.Seen.Any.points key v T κ j)).up
  deals : 2 < n → ∀ j, (x.heard 2 j).deal = (MoulinMajority.Sealed.Seen.bodies (Old G) key 4 T r 1 j).deal
  third : 3 < n → ∀ j, (x.heard 3 j).toCoordinator = (MoulinMajority.Sealed.Seen.bodies (Old G) key 4 T r 2 j).toCoordinator
  masked : N + 1 < n → ∀ j, (x.heard (N + 1) j).toCoordinator = (MoulinMajority.Sealed.Seen.bodyOf (lq g₁ (whole (Old G) key 4) univ (MoulinMajority.Sealed.Seen.Any.points key v T κ) (loading key T r N κ) 0 j) (MoulinMajority.Sealed.Seen.Any.points key v T κ j)).toCoordinator
  past : ∃ more, x.past = (L (whole (Old G) key 4) T none' r (min (n - 1) N)).tail.map (·.up) ++ more ∧ (n ≤ N + 1 → more = [])
theorem runs_mapped {α β : Type} {q : Net D α} {a z'} (f : α → β) (h : runs o q z = (a, z')) : runs o (f <$> q) z = (f a, z') := runs_then o h
theorem stages (N n : ℕ) : n = 0 ∨ n = 1 ∨ (2 ≤ n ∧ n ≤ N) ∨ (∃ m < 2, n = N + 1 + m) ∨ (∃ m < 2, n = N + 3 + m) ∨ ∃ m, n = N + 5 + m := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ (2 ≤ n ∧ n ≤ N) ∨ (N + 1 ≤ n ∧ n < N + 3) ∨ (N + 3 ≤ n ∧ n < N + 5) ∨ N + 5 ≤ n) with h | h | h | h | h | h
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl ⟨n - (N + 1), by omega, by omega⟩))),
    .inr (.inr (.inr (.inr (.inl ⟨n - (N + 3), by omega, by omega⟩)))), .inr (.inr (.inr (.inr (.inr ⟨n - (N + 5), by omega⟩))))]
theorem Facts.summed (f : Facts (F := F) o K st dec key v T r N κ p l n c x) (h : 3 < n) (τ) : summed (course F dec key N l j₀) x τ = sumAt key T r τ :=
  funext fun k => sum_congr rfl fun i _ => by rw [f.third h]; rfl
theorem Facts.clean (f : Facts (F := F) o K st dec key v T r N κ p l n c x) (i) : ¬ c.log.Corrupt i := by
  rcases stages N n with
    h | h | h | ⟨m, h, e⟩ | ⟨m, h, e⟩ | ⟨m, e⟩
  · rw [f.zero h]; nofun
  · exact (f.one h).1.clean i
  · obtain ⟨_, _, -, -, _, _, u, -⟩ := f.early h.1 h.2; exact u.at'.clean i
  · obtain ⟨_, _, -, -, _, _, u, -⟩ := f.late m h e; exact u.at'.clean i
  · obtain ⟨_, _, _, u, -⟩ := f.ready m h e; exact u.clean i
  · obtain ⟨_, _, -, -, _, _, u, -⟩ := f.wave m e; exact u.clean i
/-- Where the processes stand before turn n. -/
theorem Facts.inside (f : Facts (F := F) o K st dec key v T r N κ p l n c x) (hn : 2 ≤ n) (j) : ∃ a ∈ (c.state j).2.procs 0, Inside N n a.up ∧ a.depth ≠ 0 := by
  rcases stages N n with h | h | ⟨-, h⟩ | ⟨m, h, e⟩ | ⟨m, h, e⟩ | ⟨m, e⟩
  · omega
  · omega
  · obtain ⟨_, _, -, -, a, _, u, -⟩ := f.early hn h
    have s := u.stand j
    exact ⟨a j, (u.at'.state j).2.2, ⟨s.1.live, fun _ => ⟨(up_waits _).trans s.2.waits, by rw [up_depth, s.1.depth]; omega⟩, by omega, by omega⟩, s.1.depth ▸ s.1.pos⟩
  · obtain ⟨_, _, -, -, a, _, u, -⟩ := f.late m h e
    obtain ⟨s, _, y, _, _, -, hp, -, -, -, -, -, hon⟩ := u.stand j
    exact ⟨a j, (u.at'.state j).2.2, ⟨s.live, fun _ => ⟨(up_waits _).trans (by simp [MoulinMajority.Sealed.Proc.waits, hp, hon.1]), by rw [up_depth, s.depth]; omega⟩,
      by omega, by omega⟩, s.depth ▸ s.pos⟩
  · obtain ⟨a, _, _, u, s⟩ := f.ready m h e
    obtain ⟨s, _, y, -, hp, -, -, -, res⟩ := s j
    exact ⟨a j, (u.state j).2.2, ⟨s.live, by omega, fun _ _ => (up_ready _).trans (by simp [MoulinMajority.Sealed.ready, hp, res]), by omega⟩, s.depth ▸ s.pos⟩
  · obtain ⟨_, _, -, -, a, _, u, s⟩ := f.wave m e
    obtain ⟨-, -, lv, -, _, y, _, _, hb, hp, -, -, -, hon⟩ := s j
    exact ⟨a j, (u.state j).2.2, ⟨lv, by omega, by omega, fun _ => ⟨upPhase y, by simp [MoulinMajority.Sealed.Proc.up, upMemory, hp], by simp [upPhase, MoulinMajority.Run.up, hon.1]⟩⟩,
      MoulinMajority.Sealed.Seen.depth_pos hb⟩
/-- A turn of the batch or the load. -/
theorem relay_turn (hm : Matches F D) (hA : ∀ rho, o (.inl (.a rho)) = A₁) (k : Kept (whole (Old G) key 4).up E (upRequest (request F key l)) w₀ z) (h : Rel z c)
    (clean : ∀ i, ¬ c.log.Corrupt i) (hn : 2 ≤ n ∧ n ≤ N + 2) {w d b y r₀ x₁ sp} (hw : x.w = ups w) (car : Carried (down o) K dec x.th d w b y)
    (hr : further (course F dec key N l j₀) x A₁ n = r₀.up) (hs : decide (n = N + 1) = sp)
    (e : MoulinMajority.Sealed.Seen.ran (down o) (MoulinMajority.Sealed.relay F dec (whole (Old G) key 4) sp r₀ (x.th, w)) c = (x₁, c')) :
    ∃ m z', runs o (turn D (course F dec key N l j₀) x n) z = ({ x with th := x₁.1, w := ups x₁.2, heard := update x.heard n m, past :=
        x.past ++ [(MoulinMajority.Sealed.common (whole (Old G) key 4) sp b r₀).up] }, z') ∧ Kept (whole (Old G) key 4).up E (upRequest (request F key l)) w₀ z' ∧ Rel z' c' ∧ Moved z z' ∧
      ∀ j, (m j).deal = (b j).deal ∧ (m j).toCoordinator = (b j).toCoordinator := by
  obtain ⟨sd, sd', op⟩ := car.opened (D := F) c
  obtain ⟨z', r', rest⟩ := relay_sim hm k h clean op e
  refine ⟨fun j => MoulinMajority.Message.up { b j with seeds := sd j }, z', ?_, rest.1, rest.2.1, rest.2.2, fun _ => ⟨rfl, rfl⟩⟩
  rw [turn, if_neg (by omega), if_neg (by omega), if_pos (by exact hn.2), hw]
  refine (runs_then o (runs_each o fun j => (opened_up (c := c) x.th j).trans (by rw [op j]))).trans ((runs_then o (runs_hashing ..)).trans ?_)
  rw [eval_call, hA, hr, show decide (n = (course F dec key N l j₀).N + 1) = sp from hs]
  exact (runs_then o r').trans rfl
theorem turn_step (hm : Matches F D) (S : MoulinMajority.Sealed.Seen.Any.Scene F (down o) K st dec key v T r N κ p cw cz P l) (hn : n < N + 10)
    (f : Facts o K st dec key v T r N κ p l n c x) (k : Kept (whole (Old G) key 4).up E (upRequest (request F key l)) w₀ z) (h : Rel z c) :
    ∃ (x' : _) (z' : _) (c' : Config (MoulinMajority.Sealed.layered F)), runs o (turn D (course F dec key N l j₀) x n) z = (x', z') ∧ Facts o K st dec key v T r N κ p l (n + 1) c' x' ∧
      Kept (whole (Old G) key 4).up E (upRequest (request F key l)) w₀ z' ∧ Rel z' c' ∧ Moved z z' ∧ (2 ≤ n → x'.rid = x.rid) ∧
      (n = N + 3 → ∀ i, ¬ (z.d i).isSome → z'.w.log.Started i 1 (.sign (upRequest (request F key l)))) := by
  have long := S.plays.long
  have hA (rho) : o (.inl (.a rho)) = A₁ := congrFun S.table (.a rho)
  obtain ⟨more, past, none₁⟩ := f.past
  have heard {m j} (u : j ≠ n) : update x.heard n m j = x.heard j := update_of_ne u ..
  have cases : n = 0 ∨ n = 1 ∨ (2 ≤ n ∧ n ≤ N) ∨ (∃ m < 2, n = N + 1 + m) ∨ n = N + 3 ∨ n = N + 4 ∨ ∃ m < 5, n = N + 5 + m :=
    (stages N n).imp_right (.imp_right (.imp_right (.imp_right fun h => h.elim (fun ⟨m, _, _⟩ => by omega) fun ⟨m, e⟩ => .inr (.inr ⟨m, by omega, e⟩))))
  rcases cases with rfl | rfl | hn | ⟨m, hm', rfl⟩ | rfl | rfl | ⟨m, hm', rfl⟩
  · obtain rfl := f.zero rfl
    obtain ⟨c', e, at'⟩ := MoulinMajority.Sealed.Seen.Any.start_ran (F := F) (o := down o) (pub := ([], ())) S.fair.admits
    obtain ⟨z', r', k', h', mv, -⟩ := tells_sim hm k h f.clean (fun _ => .inr (.start 0 (whole (Old G) key 4) (0, 0))) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) nofun e
    refine ⟨_, z', c', runs_mapped _ r', ⟨nofun, fun _ => ⟨at', fun _ => rfl⟩, nofun, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, more, past, fun _ => none₁ (by omega)⟩, k', h', mv, by omega, by omega⟩
  · obtain ⟨at', dr⟩ := f.one rfl
    obtain ⟨w, c', e, b, two⟩ := MoulinMajority.Sealed.Seen.Any.first_ran S.fair at'
    obtain ⟨z', r', k', h', mv⟩ := toAll_sim hm k h f.clean _ e
    refine ⟨_, z', c', by
      rw [turn, if_neg one_ne_zero, if_pos rfl, funext dr]
      exact (runs_then o (runs_point ..)).trans ((runs_then o (runs_point ..)).trans ((runs_then o (runs_point ..)).trans ((runs_then o r').trans rfl))),
      ⟨nofun, nofun, fun _ => two, fun _ _ => ⟨w, _, rfl, b⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, more, ?_, fun _ => none₁ (by omega)⟩,
      k', h', mv, by omega, by omega⟩
    rw [show min (1 + 1 - 1) N = 1 by omega]; exact past
  · obtain ⟨w, pub, hw, b⟩ := f.early hn.1 hn.2
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at b past
    obtain ⟨x₁, c', e, b'⟩ : ∃ x₁ c', MoulinMajority.Sealed.Seen.ran (down o) (MoulinMajority.Sealed.relay F dec (whole (Old G) key 4) false (r n) (x.th, w)) c = (x₁, c') ∧
        (n + 1 < N → Before (down o) K st dec key 4 T r (n + 1) pub c' x₁) ∧
        (N = n + 1 → After (down o) K st dec key 4 (MoulinMajority.Sealed.Seen.Any.points key v T κ) (loading key T r N κ) 0 N pub c' x₁) := by
      rcases hn.2.lt_or_eq with u | u
      · obtain ⟨x₁, c', e, b'⟩ := S.fair.before (by omega) u b
        exact ⟨x₁, c', e, fun _ => b', by omega⟩
      · obtain ⟨x₁, c', e, b'⟩ := S.commit u.symm b
        exact ⟨x₁, c', e, by omega, fun _ => b'⟩
    obtain ⟨-, _, _, -, car⟩ := b
    obtain ⟨m, z', r', k', h', mv, hb⟩ := relay_turn (N := N) (n := n + 1) (j₀ := j₀) hm hA k h f.clean ⟨hn.1, by omega⟩ hw car (by
      rw [further, S.plays.named]
      by_cases u : n = 2
      · rw [if_pos (by omega), if_pos u]; rfl
      rw [if_neg (by omega), if_neg u]
      by_cases u' : n = 3
      · rw [if_pos (by omega), if_pos u']; simp only [f.summed (by omega)]; rfl
      · rw [if_neg (by omega), if_neg u']; rfl) (decide_eq_false (by omega)) e
    refine ⟨_, z', c', r', ⟨nofun, by omega, by omega, fun _ u => ⟨_, pub, rfl, b'.1 u⟩, fun m _ u => ⟨_, pub, rfl, ?_⟩, by omega, by omega, by omega, fun _ j => ?_,
      fun _ j => ?_, by omega, [], ?_, fun _ => rfl⟩, k', h', mv, fun _ => rfl, by omega⟩
    · obtain rfl : m = 0 := by omega
      exact b'.2 (by omega)
    · by_cases u : n = 1
      · subst u; exact (congrArg (fun y : Party G → Message G => (y j).deal) (update_self 2 m x.heard)).trans (hb j).1
      · exact (congrArg (fun y => (y j).deal) (heard (by omega))).trans (f.deals (by omega) j)
    · by_cases u : n = 2
      · subst u; exact (congrArg (fun y : Party G → Message G => (y j).toCoordinator) (update_self 3 m x.heard)).trans (hb j).2
      · exact (congrArg (fun y => (y j).toCoordinator) (heard (by omega))).trans (f.third (by omega) j)
    · have ne : L (whole (Old G) key 4) T none' r n ≠ [] := fun u => by have := MoulinMajority.Witness.L_length (whole (Old G) key 4) T none' r n; rw [u] at this; simp at this; omega
      rw [none₁ (by omega), min_eq_left (by omega)] at past
      rw [show min (n + 1 + 1 - 1) N = n + 1 by omega, MoulinMajority.Witness.L_succ, List.tail_append_of_ne_nil ne, List.map_append, List.append_nil]
      exact congrArg₂ (· ++ ·) (past.trans (List.append_nil _)) rfl
  · obtain ⟨w, pub, hw, b⟩ := f.late m hm' rfl
    obtain ⟨x₁, c', e, b₀, b₁⟩ := S.load j₀ hm' b
    obtain ⟨-, _, _, -, car⟩ := b
    obtain ⟨m', z', r', k', h', mv, hb⟩ := relay_turn (N := N) (n := N + 1 + m) (j₀ := j₀) hm hA k h f.clean ⟨by omega, by omega⟩ hw car
      (by rw [further, if_neg (by omega), if_neg (by omega)]; rfl) (decide_eq_decide.2 (by omega)) e
    refine ⟨_, z', c', r', ⟨nofun, by omega, by omega, by omega, fun m₁ _ u => ⟨_, pub, rfl, ?_⟩, fun m₁ _ u => ?_, by omega, by omega,
      fun _ j => (congrArg (fun y => (y j).deal) (heard (by omega))).trans (f.deals (by omega) j),
      fun _ j => (congrArg (fun y => (y j).toCoordinator) (heard (by omega))).trans (f.third (by omega) j), fun _ j => ?_, ?_⟩,
      k', h', mv, fun _ => rfl, by omega⟩
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ m₁ = 1 := by omega
      exact b₀ rfl
    · obtain ⟨rfl, rfl⟩ : m = 1 ∧ m₁ = 0 := by omega
      obtain ⟨a, rid, u⟩ := b₁ rfl
      exact ⟨a, rid, _, u.at', u.stand⟩
    · by_cases u : m = 0
      · subst u; exact (congrArg (fun y : Party G → Message G => (y j).toCoordinator) (update_self (N + 1) m' x.heard)).trans ((hb j).2.trans (by rw [S.table]))
      · exact (congrArg (fun y => (y j).toCoordinator) (heard (by omega))).trans (f.masked (by omega) j)
    · rw [min_eq_right (by omega)] at past ⊢
      exact ⟨_, (congrArg (· ++ _) past).trans (List.append_assoc ..), by omega⟩
  · obtain ⟨a, rid, th, at', s⟩ := f.ready 0 (by omega) rfl
    obtain ⟨w, c', e, -, at''⟩ := at'.approve (o := down o) (request F key l)
    obtain ⟨z', r', k', h', mv, ev⟩ := tells_sim hm k h f.clean (fun _ => .inl (.sign (request F key l))) (fun _ => ⟨_, rfl⟩) (fun _ => rfl) (fun i _ => ⟨(at'.state i).2.1, at'.quiet rfl i 1⟩) e
    refine ⟨x, z', c', ?_, ⟨nofun, by omega, by omega, by omega, by omega, fun m _ u => ?_, by omega, by omega, fun _ => f.deals (by omega),
      fun _ => f.third (by omega), fun _ => f.masked (by omega), more, ?_, by omega⟩, k', h', mv, fun _ => rfl, fun _ i u => let ⟨y, m⟩ := ev i u; ⟨y, _, m⟩⟩
    · rw [turn, if_neg (by omega), if_neg (by omega), if_neg (by simp [course]), if_pos (by rfl)]; exact runs_mapped _ r'
    · obtain rfl : m = 1 := by omega
      exact ⟨a, rid, th, at'', s⟩
    · rwa [min_eq_right (by omega)] at past ⊢
  · obtain ⟨a, rid, th, at', s⟩ := f.ready 1 (by omega) rfl
    obtain ⟨w, c', e, b⟩ := S.sign at' s
    obtain ⟨z', r', k', h', mv⟩ := toAll_sim hm k h f.clean _ e
    refine ⟨{ x with w := ups w }, z', c', ?_, ⟨nofun, by omega, by omega, by omega, by omega, by omega, fun m u => ?_, by omega, fun _ => f.deals (by omega),
      fun _ => f.third (by omega), fun _ => f.masked (by omega), more, ?_, by omega⟩, k', h', mv, fun _ => rfl, by omega⟩
    · rw [turn, if_neg (by omega), if_neg (by omega), if_neg (by simp [course]), if_neg (by simp [course]), if_pos (by rfl)]; exact runs_mapped _ r'
    · obtain rfl : m = 0 := by omega
      exact ⟨w, _, rfl, b⟩
    · rwa [min_eq_right (by omega)] at past ⊢
  · obtain ⟨w, pub, hw, b⟩ := f.wave m rfl
    obtain ⟨w', c', e, b'⟩ := S.wave j₀ hm' b
    obtain ⟨z', r', k', h', mv⟩ := pass_sim hm k h f.clean e
    refine ⟨{ x with w := ups w', w₂ := if m = 0 then ups w' else x.w₂ }, z', c', ?_, ⟨nofun, by omega, by omega, by omega, by omega, by omega, fun m' u => ?_, fun _ j => ?_,
      fun _ => f.deals (by omega), fun _ => f.third (by omega), fun _ => f.masked (by omega), more, ?_, by omega⟩, k', h', mv, fun _ => rfl, by omega⟩
    · have e (k) : (N + 5 + m = (course F dec key N l j₀).N + k) = (5 + m = k) := propext (by simp only [course]; omega)
      rw [turn, if_neg (by omega), if_neg (by omega), if_neg (by simp only [course]; omega), if_neg (by rw [e]; omega), if_neg (by rw [e]; omega), hw,
        show decide (N + 5 + m = (course F dec key N l j₀).N + 6) = decide (m = 1) from decide_eq_decide.2 (by rw [e]; omega)]
      exact (runs_mapped _ r').trans (congrArg (fun y => ({ x with w := ups w', w₂ := y }, z')) (if_congr (by rw [e]; omega) rfl rfl))
    · obtain rfl : m' = m + 1 := by omega
      exact ⟨w', pub, rfl, b'⟩
    · dsimp only; split_ifs with u
      · subst u
        obtain ⟨-, _, _, -, s⟩ := b'
        rw [ups, body_up, (s j).1, S.table]; rfl
      · exact f.second (by omega) j
    · rwa [min_eq_right (by omega)] at past ⊢
end MoulinMajority.Adaptive.Sealed.Witness
