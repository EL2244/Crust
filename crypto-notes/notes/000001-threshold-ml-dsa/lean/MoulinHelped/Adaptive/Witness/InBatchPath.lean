import MoulinHelped.Adaptive.Witness.InBatchWorld
/-! # After an early fall: a static path with no new run goes on -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness.Early
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
variable {G : Setup} {g : Tables} {j : Party G} {I : SessionId G} {T : Table G} {W w : World G} {f : ℕ → ℕ}
  {B : List (Party G × KeyInfo × Vals)} {s : State G} {z : Stand G}

/-- Each act is a move that opens no session and is no step of four rounds. -/
def Soft (xs : List (Act G)) : Prop := ∀ x ∈ xs, ∃ y, x = .move y ∧ Six y ∧ ∀ c ts m, y ≠ .online (.sign c ts m)
theorem Soft.nil : Soft ([] : List (Act G)) := nofun
theorem Soft.one {y : Move G} (h : Six y := by trivial) (h' : ∀ c ts m, y ≠ .online (.sign c ts m) := by nofun) : Soft [.move y] :=
  fun _ m => ⟨y, List.mem_singleton.1 m, h, h'⟩
theorem Soft.append {xs ys : List (Act G)} (h : Soft xs) (h' : Soft ys) : Soft (xs ++ ys) := fun x m => (List.mem_append.1 m).elim (h x) (h' x)
theorem Soft.keeps {z' : Stand G} {xs} (p : Path g z xs z') (h : Soft xs) : z'.links = z.links ∧ z'.s.fast = z.s.fast ∧ z'.opened = z.opened := by
  induction p with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x z r y xs _ m _ ih =>
    obtain ⟨x, rfl, six, no⟩ := h x List.mem_cons_self
    obtain ⟨a, b, c⟩ := leaves_fixed g (six_side z six) _ m
    obtain ⟨a', b', c'⟩ := ih fun x u => h x (List.mem_cons_of_mem _ u)
    exact ⟨a'.trans a, b'.trans b, c'.trans (c no)⟩
def weight (l : List (Party G × Task G × ℕ)) : ℕ := (l.map (·.2.2)).sum
def cost : Move G → ℕ | .online (.sign _ ts _) => ts.length | _ => 0
/-- From z to z' no step of four rounds is made, and the openings take at most n attempts. -/
structure Quiet (z z' : Stand G) (n : ℕ) : Prop where
  links : z'.links = z.links
  fast : z'.s.fast = z.s.fast
  spent : weight z'.opened ≤ weight z.opened + n
  same : n = 0 → z'.opened = z.opened
theorem Quiet.trans {z' z'' : Stand G} {n m} (h : Quiet z z' n) (h' : Quiet z' z'' m) : Quiet z z'' (n + m) :=
  ⟨h'.links.trans h.links, h'.fast.trans h.fast, by have := h.spent; have := h'.spent; omega, fun e => (h'.same (by omega)).trans (h.same (by omega))⟩
theorem Soft.quiet {z' : Stand G} {xs} (p : Path g z xs z') (h : Soft xs) (n) : Quiet z z' n :=
  let ⟨a, b, c⟩ := h.keeps p; ⟨a, b, c ▸ Nat.le_add_right .., fun _ => c⟩
theorem cost_zero {xs : List (Move G)} (h : ∀ x ∈ xs, ∀ c ts m, x ≠ .online (.sign c ts m)) : (xs.map cost).sum = 0 := List.sum_eq_zero fun n m => by
  obtain ⟨x, u, rfl⟩ := List.mem_map.1 m
  unfold cost; split
  exacts [absurd rfl (h _ u _ _ _), rfl]
theorem start_or [Bad] (i : Party G) (t) (y : GameState G) : ∃ r w, host real (.start i t) y = pure (r, w, y.2) ∧ (w = y.1 ∨ w.runs.length = y.1.runs.length + 1) := by
  by_cases h : t.Ok ∧ i ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ y.1.runs.length < G.maxRuns ∧ (y.2.share t i).isSome = true ∧
      (t.IsLeader i → y.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
  · exact ⟨_, _, congrArg (_ <$> StateT.run · _) (if_pos h), .inr (by simp)⟩
  · exact ⟨.quiet, _, congrArg (_ <$> StateT.run · _) (if_neg h), .inl rfl⟩
theorem still_len {y y₂ : GameState G} {xs} (h : @Still G (Bad.of (G := G) ∅) g y xs y₂) : y.1.runs.length ≤ y₂.1.runs.length := by
  let _ := Bad.of (G := G) ∅
  induction h with
  | nil => exact le_rfl
  | cons x y r y' xs y'' m _ ih =>
    refine le_trans ?_ ih
    obtain ⟨w, s⟩ := y
    cases x with
    | look => cases (PMF.mem_support_pure_iff _ _).1 m; exact le_rfl
    | abort c =>
      cases ha : w.runs[c]? with
      | none => simp only [host, answer, ha] at m; cases (PMF.mem_support_pure_iff _ _).1 m; exact le_rfl
      | some a => obtain ⟨_, e⟩ := abort_state (s := s) ha; rw [e] at m; cases (PMF.mem_support_pure_iff _ _).1 m; exact List.length_set.ge
    | start i t =>
      obtain ⟨_, w₁, e, u⟩ := start_or i t (w, s)
      rw [e] at m; cases (PMF.mem_support_pure_iff _ _).1 m
      obtain rfl | u := u
      exacts [le_rfl, u.ge.trans' (Nat.le_succ _)]
    | online x => rw [host_online, Up.fixed_map, PMF.mem_support_map_iff] at m; obtain ⟨_, -, e⟩ := m; cases e; exact le_rfl
    | reply c r p =>
      simp only [host, Up.fixed_map, PMF.mem_support_map_iff] at m
      obtain ⟨u, m, e⟩ := m
      cases e
      have := (leaves_fixed g (kept_reply w c r p (by simp [corrupt_at]) s (by simp [Good, corrupt_at])) _ m).1
      simpa [heads] using (congrArg List.length this).ge
/-- The state of the game with falls follows the static state y. -/
def Follows (j : Party G) (I : SessionId G) (T : Table G) (W : World G) (B : List (Party G × KeyInfo × Vals)) (y : GameState G) (z : Stand G) : Prop :=
  z.falls = [j] ∧ Near j I T W y.1 z.w ∧ ∃ f, At j B f y.2 z.s
theorem one_move (hz : z.falls = [j]) {x : Move G} (hx : (∃ c, x = .abort c) ∨ ∃ c r p, x = .online (.next c r p)) {r w' s'}
    (m : (r, w', s') ∈ (fixed g (@host (Bad.of {j}) G _ _ (@real G (Bad.of {j})) x (z.w, z.s))).support) : Path g z [.move x] { z with w := w', s := s' } := by
  have hf : z.fallen = {j} := by simp [Stand.fallen, hz]
  rw [← hf] at m
  obtain ⟨c, rfl⟩ | ⟨c, r, p, rfl⟩ := hx
  all_goals
    refine .cons _ z r _ _ _ ?_ (.nil _)
    simp only [Stand.answer, Stand.move, Up.fixed_map, PMF.mem_support_map_iff]
    exact ⟨_, m, rfl⟩
theorem stop_run (h : Follows j I T W B (w, s) z) {c} {a : PrepRun G} (ha : w.runs[c]? = some a) :
    ∃ ys z₂, Path g z ys z₂ ∧ Follows j I T W B ({ w with runs := w.runs.set c { a with wait := none } }, s) z₂ ∧ Soft ys := by
  obtain ⟨hz, n, k⟩ := h
  by_cases e : a.party = j
  · exact ⟨[], z, .nil _, ⟨hz, n.setMine (b := { a with wait := none }) (l := []) e nofun nofun, k⟩, .nil⟩
  by_cases u : a.wait.isSome
  · obtain ⟨nm, ha', q⟩ := n.runs c a ha e
    obtain ⟨r, m⟩ := @abort_state G _ z.s (Bad.of {j}) _ _ ha'
    have p := one_move (g := g) hz (.inl ⟨c, rfl⟩) ((congrArg (fun q => _ ∈ (fixed g q).support) m).mpr ((PMF.mem_support_pure_iff _ _).2 rfl))
    refine ⟨_, _, p, ⟨hz, ?_, k⟩, .one⟩
    obtain rfl := q u
    exact n.set (b := { a with wait := none }) ha e rfl rfl nofun (n.done a (List.mem_of_getElem? ha) e) []
  · have : { a with wait := none } = a := by obtain ⟨_, _, _, _, _ | _, _⟩ := a; exacts [rfl, absurd rfl u]
    obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 ha
    rw [this, ← e, List.set_getElem_self]
    exact ⟨[], z, .nil _, ⟨hz, n, k⟩, .nil⟩
theorem follow_reply (h : Follows j I T W B (w, s) z) {c r p y}
    (m : y ∈ (fixed g (@answer (Bad.of (G := G) ∅) G _ _ Task.plan (@real G (Bad.of (G := G) ∅)) (.reply c r p) w s)).support) :
    ∃ ys z₂, Path g z ys z₂ ∧ Follows j I T W B (y.1.2, y.2) z₂ ∧ Soft ys := by
  rcases hy : @World.hears (Bad.of (G := G) ∅) G w c r p with _ | x
  · rw [@answer_reply_none (Bad.of (G := G) ∅) _ _ _ _ _ _ _ _ _ _ hy] at m
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact ⟨[], z, .nil _, h, .nil⟩
  obtain ⟨a, ha⟩ : ∃ a, w.runs[c]? = some a := by
    cases ha : w.runs[c]? with
    | none => simp [World.hears, ha] at hy
    | some a => exact ⟨a, rfl⟩
  rcases x with x | k
  · rw [@answer_reply_word (Bad.of (G := G) ∅) _ _ _ _ _ _ _ _ _ _ _ _ ha hy] at m
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact stop_run h ha
  obtain ⟨hz, n, f, at'⟩ := h
  have wt := @hears_wait G w (Bad.of (G := G) ∅) _ _ _ _ _ ha hy
  obtain ⟨hs, hn⟩ := n.live a (List.mem_of_getElem? ha) wt
  obtain ⟨v, hv, m⟩ := (@reply_mem G g I T w s (Bad.of (G := G) ∅) _ _ _ _ _ ha hy hs n.table.1 _).1 m
  by_cases e : a.party = j
  · obtain ⟨n', k', -⟩ := @settle_mineW G g j I T W w z.w f B s z.s (Bad.of (G := G) ∅) n at' _ _ (by exact e) (sid_cons hs r).1 (by exact hn) rfl _ _ m
    exact ⟨[], z, .nil _, ⟨hz, n', f, k'⟩, .nil⟩
  obtain ⟨f', y', m', n', k', -⟩ := settle_otherW n at' ha e (by rfl) (by rfl) (sid_cons hs r).1 (by exact hn) (by exact n.done a (List.mem_of_getElem? ha) e hs) _ m
  obtain ⟨nm, ha', q⟩ := n.runs c a ha e
  obtain rfl := q wt
  have hf : z.fallen = {j} := by simp [Stand.fallen, hz]
  have p₁ : (z.names c p).spoiled = p.spoiled := by unfold Stand.names; split <;> rfl
  have p₂ : (z.names c p).received = p.received := by unfold Stand.names; split <;> rfl
  rw [@hears_take G w (Bad.of (G := G) ∅) _ _ _ _ ha (sid_cons hs r).2] at hy
  have hy' : @World.hears (Bad.of {j}) G z.w c r (z.names c p) = some (.inr k) := by
    rw [@hears_take G z.w (Bad.of {j}) _ _ _ _ ha' (sid_cons hs r).2]
    refine take_pass p₁ p₂ n.tags (fun i ne u => ?_) hy
    obtain u | ⟨b, mb, u⟩ := u.2
    · exact u (update_of_ne (f := fun _ => none) ne _)
    · have fb := List.find?_some mb
      simp only [decide_eq_true_eq] at fb
      exact u (n.clean b (List.mem_of_find?_eq_some mb) (fb.1 ▸ ne) (fb.2.2.trans hs) _ e)
  refine ⟨_, { z with w := y'.1.2, s := y'.2 }, .cons (.move (.reply c r p)) z y'.1.1 _ _ _ ?_ (.nil _), ⟨hz, n', f', k'⟩, .one⟩
  simp only [Stand.answer, Stand.move, host, Up.fixed_map, PMF.mem_support_map_iff]
  refine ⟨_, ⟨y', ?_, rfl⟩, rfl⟩
  rw [hf]
  exact (@reply_mem G g I T z.w z.s (Bad.of {j}) _ _ _ _ _ ha' hy' hs n.table.2 _).2 ⟨v, hv, p₂ ▸ m'⟩
theorem follow_move (h : Follows j I T W B (w, s) z) {x : Move G} {r y}
    (m : (r, y) ∈ (fixed g (@host (Bad.of (G := G) ∅) G _ _ (@real G (Bad.of (G := G) ∅)) x (w, s))).support) (l : y.1.runs.length ≤ w.runs.length)
    (hx : ∀ c ts m v, x ≠ .online (.fastSign c ts m v)) (hw : s.fast.waits = []) :
    ∃ ys z₂, Path g z ys z₂ ∧ Follows j I T W B y z₂ ∧ Quiet z z₂ (cost x) ∧ y.2.fast = s.fast := by
  have still (n) : Quiet z z n := Soft.quiet (g := g) (.nil _) .nil n
  have same : ∃ ys z₂, Path g z ys z₂ ∧ Follows j I T W B (w, s) z₂ ∧ Quiet z z₂ (cost x) ∧ s.fast = s.fast := ⟨[], z, .nil _, h, still _, rfl⟩
  cases x with
  | look => cases (PMF.mem_support_pure_iff _ _).1 m; exact same
  | abort c =>
    cases ha : w.runs[c]? with
    | none => simp only [host, answer, ha] at m; cases (PMF.mem_support_pure_iff _ _).1 m; exact same
    | some a =>
      obtain ⟨_, e⟩ := @abort_state G _ s (Bad.of (G := G) ∅) _ _ ha
      rw [e] at m; cases (PMF.mem_support_pure_iff _ _).1 m
      obtain ⟨ys, z₂, p, u, o⟩ := stop_run (g := g) h ha
      exact ⟨ys, z₂, p, u, o.quiet p _, rfl⟩
  | start i t =>
    obtain ⟨_, w₁, e, u⟩ := @start_or G (Bad.of (G := G) ∅) i t (w, s)
    rw [e] at m; cases (PMF.mem_support_pure_iff _ _).1 m
    obtain rfl | u := u
    exacts [same, absurd l (by simp only [u]; omega)]
  | reply c r p =>
    simp only [host, Up.fixed_map, PMF.mem_support_map_iff] at m
    obtain ⟨u, m, e⟩ := m
    cases e
    obtain ⟨ys, z₂, p', u, o⟩ := follow_reply h m
    exact ⟨ys, z₂, p', u, o.quiet p' _, (leaves_fixed g ((@blind_reply G (Bad.of (G := G) ∅) w c r p).fast s) _ m).1⟩
  | online x =>
    rw [@host_online G (Bad.of (G := G) ∅), Up.fixed_map, PMF.mem_support_map_iff] at m
    obtain ⟨u, m, e⟩ := m
    cases e
    obtain ⟨hz, n, f, k⟩ := h
    cases x with
    | ora o => cases (PMF.mem_support_pure_iff _ _).1 m; exact same
    | look => cases (PMF.mem_support_pure_iff _ _).1 m; exact same
    | next c r p =>
      have sd := (leaves_fixed g ((@blind_next G (Bad.of (G := G) ∅) c r p).fast s) _ m).1
      by_cases e : ∀ a ∈ s.runs[c]?, a.party = j
      · exact ⟨[], z, .nil _, ⟨hz, n, f, @next_mine G g j f B s z.s (Bad.of (G := G) ∅) k _ _ _ _ e m⟩, still _, sd⟩
      simp only [not_forall] at e
      obtain ⟨a, ha, e⟩ := e
      obtain ⟨s₂', m', k'⟩ := next_other k ha e m
      have q := one_move (g := g) hz (.inr ⟨f c, r, spoil a s.tags r p, rfl⟩) (r := u.1) (w' := z.w) (s' := s₂') (by
        rw [@host_online G (Bad.of {j}), Up.fixed_map, PMF.mem_support_map_iff]
        exact ⟨_, m', rfl⟩)
      exact ⟨_, _, q, ⟨hz, n, f, k'⟩, Soft.quiet q .one _, sd⟩
    | sign c ts msg =>
      have sd := leaves_fixed g (@sign_fast G (Bad.of (G := G) ∅) c ts msg s) _ m
      obtain k' | ⟨ne, f', s₂', o, m', k'⟩ := sign_any (B₂ := Bad.of z.fallen) k m
      · exact ⟨[], z, .nil _, ⟨hz, n, f, k'⟩, still _, sd⟩
      have step : (u.1, ({ z with s := s₂', opened := z.opened ++ [(o.1, o.2, ts.length)] } : Stand G)) ∈
          (fixed g (z.answer (.move (.online (.sign (f c) ts msg))))).support := by
        simp only [Stand.answer, Stand.move, Up.fixed_map, PMF.mem_support_map_iff]
        exact ⟨_, m', rfl⟩
      obtain ⟨a, b, -⟩ := leaves_fixed g (six_side z (x := .online (.sign (f c) ts msg)) trivial) _ step
      exact ⟨_, _, .cons _ z _ _ _ _ step (.nil _), ⟨hz, n, f', k'⟩, ⟨a, b, by simp [weight, cost], fun e => absurd (List.length_eq_zero_iff.1 e) ne⟩, sd⟩
    | fastSign c ts msg v => exact absurd rfl (hx c ts msg v)
    | fastNext c r v =>
      simp only [State.answer, hw, List.lookup_nil] at m
      cases e : s.runs[c]? <;> rw [e] at m <;> cases (PMF.mem_support_pure_iff _ _).1 m <;> exact same
    | peek c r =>
      rw [@peek_does G (Bad.of (G := G) ∅), Up.fixed_map, PMF.mem_support_map_iff] at m
      obtain ⟨_, -, rfl⟩ := m
      exact same
theorem follow_path {y y₂ : GameState G} {xs} (hs : @Still G (Bad.of (G := G) ∅) g y xs y₂) (l : y₂.1.runs.length ≤ y.1.runs.length)
    (hx : ∀ x ∈ xs, ∀ c ts m v, x ≠ .online (.fastSign c ts m v)) (hw : y.2.fast.waits = []) :
    ∀ {z : Stand G}, Follows j I T W B y z → ∃ ys z₂, Path g z ys z₂ ∧ Follows j I T W B y₂ z₂ ∧ Quiet z z₂ (xs.map cost).sum := by
  induction hs with
  | nil => exact fun h => ⟨[], _, .nil _, h, Soft.quiet (g := g) (.nil _) .nil _⟩
  | cons x y r y' xs y'' m rest ih =>
    intro z h
    have l₂ := still_len rest
    have l₁ := still_len (@Still.cons G (Bad.of (G := G) ∅) g x y r y' [] y' m (@Still.nil G (Bad.of (G := G) ∅) g _))
    obtain ⟨ys, z₁, p, h₁, o, sd⟩ := follow_move (w := y.1) (s := y.2) h m (by omega) (hx x List.mem_cons_self) hw
    obtain ⟨zs, z₂, p', h₂, o'⟩ := ih (by omega) (fun x u => hx x (List.mem_cons_of_mem _ u)) (sd ▸ hw) h₁
    exact ⟨_, z₂, p.append p', h₂, o.trans o'⟩
/-- The fall itself. -/
theorem follows_fall (h0 : z.falls = []) (t : z.w.tables.lookup I = some T)
    (lv : ∀ a ∈ z.w.runs, (a.wait.isSome → a.transcript.sid = some I) ∧ a.own.1.named = fun _ => none)
    (open' : ∀ a ∈ z.w.runs, a.transcript.sid = some I → a.result = none) :
    Follows j I T (z.without j).w z.s.stored (static z) (z.without j) := by
  have fz : z.fallen = ∅ := by rw [Stand.fallen, h0]; rfl
  refine ⟨by show z.falls ++ _ = _; rw [h0]; rfl, ⟨rfl, fun c a e n => ?_, fun _ _ e _ => e, fun a m u => ⟨(lv a m).1 u, (lv a m).2⟩, fun b m n _ i ne => ?_, ⟨t, t⟩,
    fun _ m _ => m, rfl, fun a m _ e u => by rw [open' a m e] at u; cases u⟩, id, fun c a e n => (List.getElem?_map ..).trans (by rw [show z.s.runs[id c]? = some a from e, Option.map_some, if_neg n]), fun _ _ _ _ _ _ _ _ e => e, fun _ m _ => m, rfl, fun _ m _ => m, fun _ m _ => m, fun _ m => m⟩
  · refine ⟨_, (List.getElem?_map ..).trans (by rw [show z.w.runs[c]? = some a from e, Option.map_some, if_neg n]; rfl), fun u => funext fun i => ?_⟩
    obtain ⟨hs, hn⟩ := lv a (List.mem_of_getElem? e)
    have ne : a.transcript.past ≠ [] := fun q => (sid_cons (hs u) {}).2 (by rw [q]; rfl)
    by_cases q : i = j
    · subst q; simp [kept, ne, World.own, hs u, hn, t, corrupt_at, fz]
    · simp [kept, q, n, hn]
  · obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
    have n : a.party ≠ j := n
    simp [ne, n, (lv a ma).2]
/-- The run a has gone on to b. -/
def Went (a b : PrepRun G) : Prop := b.party = a.party ∧ a.log <:+ b.log ∧ (∀ I, a.transcript.sid = some I → b.transcript.sid = some I) ∧ (a.wait = none → b = a)
theorem Went.refl (a : PrepRun G) : Went a a := ⟨rfl, List.suffix_refl _, fun _ h => h, fun _ => rfl⟩
theorem went_set {c i : ℕ} {a b x : PrepRun G} (ha : w.runs[c]? = some a) (h : Went a b) (e : w.runs[i]? = some x) : ∃ y, (w.runs.set c b)[i]? = some y ∧ Went x y := by
  by_cases u : c = i
  · subst u; obtain rfl := Option.some.inj (ha.symm.trans e)
    exact ⟨b, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, h⟩
  · exact ⟨x, (List.getElem?_set_ne u).trans e, .refl x⟩
theorem commit_runs [Bad] (w : World G) (a κ) (s : State G) : Leaves (fun r => r.1.2.runs = w.runs) (World.commit w real a κ s) := by
  cases hs : a.transcript.sid with
  | none => simp only [World.commit, hs]; rfl
  | some I => rw [commit_run hs]; exact leaves_map (fun _ _ => by rfl) (leaves_any _)
theorem went_move [Bad] {x : Move G} {r y} (m : (r, y) ∈ (fixed g (host real x (w, s))).support) {i : ℕ} {a} (e : w.runs[i]? = some a) :
    ∃ b, y.1.runs[i]? = some b ∧ Went a b := by
  have stop {c : ℕ} {x} (ha : w.runs[c]? = some x) : Went x { x with wait := none } :=
    ⟨rfl, List.suffix_refl _, fun _ h => h, fun h => by obtain ⟨_, _, _, _, _, _⟩ := x; cases h; rfl⟩
  cases x with
  | look => cases (PMF.mem_support_pure_iff _ _).1 m; exact ⟨a, e, .refl a⟩
  | abort c =>
    cases ha : w.runs[c]? with
    | none => simp only [host, answer, ha] at m; cases (PMF.mem_support_pure_iff _ _).1 m; exact ⟨a, e, .refl a⟩
    | some x => obtain ⟨_, q⟩ := abort_state (s := s) ha; rw [q] at m; cases (PMF.mem_support_pure_iff _ _).1 m; exact went_set ha (stop ha) e
  | start k t =>
    by_cases h : t.Ok ∧ k ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ w.runs.length < G.maxRuns ∧ (s.share t k).isSome = true ∧
      (t.IsLeader k → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    · rw [show host real (.start k t) (w, s) = pure _ from congrArg (_ <$> StateT.run · _) (if_pos h)] at m
      cases (PMF.mem_support_pure_iff _ _).1 m
      have l := (List.getElem?_eq_some_iff.1 e).1
      exact ⟨a, (List.getElem?_set_ne l.ne').trans ((List.getElem?_append_left l).trans e), .refl a⟩
    · rw [show host real (.start k t) (w, s) = pure _ from congrArg (_ <$> StateT.run · _) (if_neg h)] at m
      cases (PMF.mem_support_pure_iff _ _).1 m; exact ⟨a, e, .refl a⟩
  | online x => rw [host_online, Up.fixed_map, PMF.mem_support_map_iff] at m; obtain ⟨_, -, q⟩ := m; cases q; exact ⟨a, e, .refl a⟩
  | reply c r p =>
    simp only [host, Up.fixed_map, PMF.mem_support_map_iff] at m
    obtain ⟨u, m, q⟩ := m
    cases q
    rcases hy : w.hears c r p with _ | x
    · rw [answer_reply_none _ _ _ hy] at m; obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact ⟨a, e, .refl a⟩
    obtain ⟨b, hb⟩ : ∃ a, w.runs[c]? = some a := by
      cases ha : w.runs[c]? with
      | none => simp [World.hears, ha] at hy
      | some a => exact ⟨a, rfl⟩
    rcases x with x | k
    · rw [answer_reply_word _ _ _ hb hy] at m; obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact went_set hb (stop hb) e
    have wt := hears_wait hb hy
    have go (x : PrepRun G) (h₁ : x.party = b.party) (h₂ : b.log <:+ x.log) (h₃ : x.transcript = ⟨b.transcript.task, r :: b.transcript.past⟩) : Went b x :=
      ⟨h₁, h₂, fun I h => h₃ ▸ (sid_cons h r).1, fun h => by rw [h] at wt; cases wt⟩
    rw [answer_reply _ _ _ hb hy] at m
    have : Leaves (fun y : (Response G × World G) × State G => ∃ x, y.1.2.runs = w.runs.set c x ∧ Went b x) ((w.drawn real ⟨b.transcript.task, r :: b.transcript.past⟩ >>= fun w₁ =>
        (if Draws b then real.dither w₁ (took b r) else pure b.own.2) >>= fun v => w₁.settle real c (heard b r p v) k).run s) := by
      refine leaves_bind (P := fun y : World G × State G => y.1.runs = w.runs) (fun y hw => leaves_bind (fun v _ => ?_) (leaves_any _)) ?_
      · cases k with
        | ask x _ => exact x.elim
        | fail => exact ⟨_, congrArg (List.set · c _) hw, go _ rfl (List.suffix_refl _) rfl⟩
        | send o q => exact ⟨_, congrArg (List.set · c _) hw, go _ rfl (List.suffix_cons _ _) rfl⟩
        | done κ => exact leaves_mono (fun _ h => ⟨_, h.trans (congrArg (List.set · c _) hw), go _ rfl (List.suffix_refl _) rfl⟩) (commit_runs _ _ _ _)
      · unfold World.drawn
        cases (⟨b.transcript.task, r :: b.transcript.past⟩ : Transcript G).sid with
        | none => rfl
        | some I =>
          dsimp only
          by_cases u : (w.tables.lookup I).isSome
          · rw [if_pos u]; rfl
          · rw [if_neg u]
            show Leaves _ (real.table w s >>= _)
            refine leaves_bind (fun _ _ => ?_) (leaves_any _)
            rfl
    obtain ⟨x, q, h⟩ := leaves_fixed g this _ m
    exact q ▸ went_set hb h e
theorem went_path [Bad] {y y₂ : GameState G} {xs} (h : Still g y xs y₂) {i : ℕ} : ∀ {a}, y.1.runs[i]? = some a → ∃ b, y₂.1.runs[i]? = some b ∧ Went a b := by
  induction h with
  | nil => exact fun e => ⟨_, e, .refl _⟩
  | cons x y r y' xs y'' m _ ih =>
    intro a e
    obtain ⟨b, e₁, h₁⟩ := went_move (w := y.1) (s := y.2) m e
    obtain ⟨c, e₂, h₂⟩ := ih e₁
    exact ⟨c, e₂, h₂.1.trans h₁.1, h₁.2.1.trans h₂.2.1, fun I u => h₂.2.2.1 I (h₁.2.2.1 I u), fun u => by
      obtain rfl := h₁.2.2.2 u; exact h₂.2.2.2 u⟩
end MoulinHelped.Adaptive.Witness.Early
