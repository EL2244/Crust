import Refine.Yedoma.Proof.Net
/-! # The engine's calls, in the reading of a program -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Builder
open _root_.seed_engine.program (Wire Public Place Tie Picks Early Check Ring Family Parties)
theorem room_lt : room + 64 ≤ 64 * lanes := by decide
theorem late_big : room + 512 < 8 * late := by decide
variable [X : Engine] {E : Sight} {V : Values} {u u' : Built} {α : Type} {k : ℕ}

theorem Built.Cuts.grow {w l} (h : u.Cuts V w l) (c : u.net.Closed) (a : u.net.Within u'.net) (e : u'.state.runs = u.state.runs) :
    u'.Cuts V w l := by
  unfold Built.Cuts at *
  rw [e]
  refine h.imp fun y run ⟨⟨x, h1, h2, h3⟩, h4, h5⟩ => ⟨?_, a.bits h4, fun g => h5 (g.within c a)⟩
  obtain ⟨o, h6, h7⟩ := a.node h1
  exact ⟨_, h6, h2, h7 h3⟩
/-- The next world, after a call that changes the state to b. -/
theorem holds_step {b b' : Builder} {n' : Net} {r k : ℕ} (h : (reading E V).Holds b u) (hr : 64 + k ≤ (reading E V).room u)
    (s : u.net.Step r n') (er : r ≤ 8 * u.net.calls + 8) (sees : E.Sees b'.program n' (u.size + (64 + k)))
    (e : b'.preparers = b.preparers ∧ b'.narrow = b.narrow ∧ b'.slots = b.slots ∧ b'.runs = b.runs ∧ b'.tops = b.tops)
    (et : b'.turn ≤ b.turn + 32) (el : b'.lists = b.lists ∨ ∃ x, b'.lists = b.lists ++ [x] ∧
      n'.shown x.1 = some ⟨.Residue, x.2.length, 0, false, .free⟩ ∧ Play.Fit32 x.2) :
    (reading E V).Holds b' ⟨b', n', u.tops, u.size + (64 + k)⟩ ∧ (reading E V).Later (64 + k) [] u ⟨b', n', u.tops, u.size + (64 + k)⟩ := by
  obtain ⟨rfl, -, ⟨⟨s1, s2, s3, s4, s5⟩, ⟨t1, t2, t3, t4, t5⟩, c, ls⟩, cuts⟩ := h
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  have hr : 64 + k ≤ room - u.size := hr
  have a := s.within
  have := s.calls
  have := s.last
  refine ⟨⟨rfl, sees, ⟨⟨by simp [e1, s1, a.parties], by simpa [e1] using s2, by simpa [e2] using s3, by simp [e3, s4, a.terms],
    by simpa [e3] using s5⟩, ⟨by simp; omega, by simp; omega, by simp; omega, ?_, by simp [e5]; omega⟩, s.closed c, ?_⟩, ?_⟩,
    by show room - _ ≤ room - (u.size + (64 + k)) + _; omega, by simp [reading], ⟨a, ?_, e4, e2, by simp; omega⟩, fun g => g.within c a, fun _ _ h => a.bits h,
    fun p c ⟨x, h1, h2, h3, h4, h5, h6, h7⟩ => ⟨x, a.shown h1, h2, h3, h4, h5, h6.trans a.last, h7⟩, fun c h => by simpa [reading, e4] using h⟩
  · rcases el with e | ⟨x, e, -⟩ <;> simp [e] <;> omega
  · intro x m
    rcases el with e | ⟨z, e, h⟩
    · exact ⟨a.shown (ls x (e ▸ m)).1, (ls x (e ▸ m)).2⟩
    · rcases List.mem_append.1 (e ▸ m) with m | m
      · exact ⟨a.shown (ls x m).1, (ls x m).2⟩
      · cases List.mem_singleton.1 m; exact h
  · rw [e5]; exact cuts.imp fun _ _ h => h.grow c a e4
  · rcases el with e | ⟨x, e, -⟩ <;> simp [e]
/-- The state beside the program is that of u. -/
def Built.Beside (u u' : Built) : Prop := u'.state = { u.state with program := u'.state.program }
theorem sound_of (h : (reading E V).Holds u.state u) : u.Sound := h.2.2.1
theorem Built.Sound.calls_lt (h : u.Sound) : u.net.calls < lanes := by have := h.small; have := room_lt; omega
/-- What a step may assume of its first world. -/
theorem gives_sound {x : Makes α} {p : α → Built → Prop} {t} (h : u.Sound → u.size + k ≤ room → (reading E V).Gives k u x p t) :
    (reading E V).Gives k u x p t := fun s hs hr => h hs.2.2.1 (by have := hs.2.2.1.small.1; change k ≤ room - _ at hr; omega) s hs hr
/-- A call under a law. -/
theorem gives_on {x : Build.Makes α} {post : α → Net → Prop} (law : E.Makes u.net k x post)
    (step : ∀ a n', post a n' → ∃ r ≤ 8 * u.net.calls + 8, u.net.Step r n') :
    (reading E V).Gives (64 + k) u (on x) fun a u' => post a u'.net ∧ u.Beside u' := by
  intro b hb hr
  obtain ⟨a, p', n', e, sees, h⟩ := law b.program _ hb.2.1 (by change _ ≤ room - _ at hr; omega)
  obtain ⟨r, er, s⟩ := step a n' h
  obtain ⟨h1, h2⟩ := holds_step (b' := { b with program := p' }) hb hr s er sees ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simp) (.inl rfl)
  exact ⟨a, _, _, by simp [on, e], h1, h2, h, by simp [Built.Beside, hb.1]⟩
/-- A call that reads. -/
theorem gives_read {x : Build.Makes α} {p : α → Prop} (law : ∀ c, E.Sees c u.net u.size → Reads x c p) :
    (reading E V).Gives k u (on x) fun a u' => p a ∧ u' = u := by
  intro b hb _
  obtain ⟨a, e, h⟩ := law _ hb.2.1
  exact ⟨a, b, u, by simp [on, e], hb, ⟨by omega, by simp, ⟨.refl _, List.prefix_rfl, rfl, rfl, le_rfl⟩, id, fun _ _ => id, fun _ _ => id,
    fun _ => id⟩, h, rfl⟩
theorem gives_get : (reading E V).Gives k u get fun a u' => a = u.state ∧ u' = u := fun b hb _ =>
  ⟨b, b, u, rfl, hb, ⟨by omega, by simp, ⟨.refl _, List.prefix_rfl, rfl, rfl, le_rfl⟩, id, fun _ _ => id, fun _ _ => id, fun _ => id⟩, hb.1.symm, rfl⟩

variable (B : Builds E)
include B
theorem gives_count {w x} (h : u.net.node w = some x) (hc : x.count < lanes) :
    (reading E V).Gives k u (on (Build.count w)) fun a u' => a = x.count ∧ u' = u := gives_read fun c s => (B.node c _ _ w x s h).1 hc
theorem gives_ready {w x} (h : u.net.node w = some x) (hc : x.ready < late) :
    (reading E V).Gives k u (on (Build.ready w)) fun a u' => a = x.ready ∧ u' = u := gives_read fun c s => (B.node c _ _ w x s h).2 hc
theorem gives_readyPublic {p x} (h : u.net.shown p = some x) (hc : x.ready < late) :
    (reading E V).Gives k u (on (Build.readyPublic p)) fun a u' => a = x.ready ∧ u' = u := gives_read fun c s => B.shown c _ _ p x s h hc
theorem gives_turnTo {s} (h : s < u.net.terms.slots.val) : (reading E V).Gives 64 u (turnTo s) fun _ u' =>
    u'.net = u.net.tick ∧ u'.state = { u.state with program := u'.state.program, slot := s } := by
  intro b hb hr
  obtain ⟨a, p', n', e, sees, rfl⟩ := B.turnTo _ s h b.program _ hb.2.1 (by change _ ≤ room - _ at hr; omega)
  obtain ⟨h1, h2⟩ := holds_step (b' := { b with program := p', slot := s }) hb hr u.net.tick_step (by omega) sees
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simp) (.inl rfl)
  exact ⟨(), _, _, run_bind.2 ⟨(), { b with program := p' }, by simp [on, e], rfl⟩, h1, h2, rfl, by simp [hb.1]⟩
theorem gives_fixed {l : List ℕ} (h : Play.Fit32 l) : (reading E V).Gives 64 u (fixed l) fun p u' =>
    u.net.Shows p ⟨.Residue, l.length, 0, false, .free⟩ u'.net ∧ (p, l) ∈ u'.state.lists ∧
      u'.state = { u.state with program := u'.state.program, lists := u.state.lists ++ [(p, l)] } := by
  intro b hb hr
  have := hb.2.2.1.small
  have := room_lt
  obtain ⟨p, p', n', e, sees, s⟩ := B.picks _ l.length 0 h.1 (by decide) b.program _ hb.2.1 (by change _ ≤ room - _ at hr; omega)
  obtain ⟨h1, h2⟩ := holds_step (b' := { b with program := p', lists := b.lists ++ [(p, l)] }) hb hr (s.step0 nofun) (by omega) sees
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simp) (.inr ⟨_, rfl, s.shown, h⟩)
  refine ⟨p, _, _, run_bind.2 ⟨p, { b with program := p' }, by simp [on, e], run_bind.2 ⟨_, _, rfl, run_bind.2 ⟨(), { b with program := p' }, ?_, rfl⟩⟩⟩,
    h1, h2, s, by simp, by simp [hb.1]⟩
  rw [run_need]; exact ⟨by rw [← hb.1]; change _ ≤ room - _ at hr; simp; omega, rfl⟩
theorem gives_source {family ring c} (h : c < lanes) (hr : ring = .Bit ∨ ring = .Residue ∨ ring = .Short) :
    (reading E V).Gives (64 + span ring c) u (on (Build.source family ring c)) fun w u' =>
      u.net.Adds w ⟨ring, c, 0, .drawn, .free, u.net.knows family, false⟩ u'.net ∧ u.Beside u' :=
  gives_on (B.source _ family ring c h hr) fun _ _ s => ⟨0, by omega, s.step0 nofun⟩
theorem gives_given {ring c r} (h : c < lanes) (hl : r < late) (hr : ring = .Bit ∨ ring = .Residue ∨ ring = .Short) :
    (reading E V).Gives 64 u (on (Build.given ring c r)) fun w u' =>
      u.net.Adds w ⟨ring, c, r, .given, .free, 0#u32, false⟩ u'.net ∧ u.Beside u' :=
  gives_on (B.given _ ring c r h hl hr) fun _ _ s => ⟨0, by omega, s.step0 nofun⟩
theorem gives_ofSet {U c r} (h : c < lanes) (hl : r < late) : (reading E V).Gives 64 u (on (Build.ofSet U c r)) fun w u' =>
      u.net.Adds w ⟨.Bit, c, r, .ofSet, .free, u.net.knows (.One U), false⟩ u'.net ∧ u.Beside u' :=
  gives_on (B.ofSet _ U c r h hl) fun _ _ s => ⟨0, by omega, s.step0 nofun⟩
theorem gives_givenPublic {c r} (h : c < lanes) (hl : r < late) : (reading E V).Gives 64 u (on (Build.givenPublic c r)) fun p u' =>
      u.net.Shows p ⟨.Bit, c, r, false, .free⟩ u'.net ∧ u.Beside u' :=
  gives_on (B.givenPublic _ c r h hl) fun _ _ s => ⟨0, by omega, s.step0 nofun⟩
theorem gives_picks {c r} (h : c < lanes) (hl : r < late) : (reading E V).Gives 64 u (on (Build.picks c r)) fun p u' =>
      u.net.Shows p ⟨.Residue, c, r, false, .free⟩ u'.net ∧ u.Beside u' :=
  gives_on (B.picks _ c r h hl) fun _ _ s => ⟨0, by omega, s.step0 nofun⟩
theorem gives_pick {l p x} (h : l.length ≤ 16) (hl : ∀ w ∈ l, u.net.Has w) (hp : u.net.shown p = some x) (hr : x.ring = .Residue)
    (hx : x.reply = false) : (reading E V).Gives 64 u (on (Build.pick l p)) fun w u' =>
      u.net.Adds w ⟨.Bit, x.count, max (u.net.ready l) x.ready, .formed, .pick l p, 0#u32, false⟩ u'.net ∧ u.Beside u' :=
  gives_on (B.pick _ l p x h hl hp hr hx) fun _ _ s => ⟨0, by omega, s.step0 hl⟩
theorem gives_and {a p x} (h : u.net.Has a) (hp : u.net.shown p = some x) : (reading E V).Gives 64 u (on (Build.and a p)) fun w u' =>
      u.net.Adds w ⟨.Bit, x.count, max (u.net.ready [a]) x.ready, .formed, .and a p, 0#u32, false⟩ u'.net ∧ u.Beside u' :=
  gives_on (B.and _ a p x h hp) fun _ _ s => ⟨0, by omega, s.step0 nofun⟩
theorem gives_input {j c r} (hj : j < 32) (h : c < lanes) (hl : r ≤ 8 * u.net.calls + 8) :
    (reading E V).Gives (64 + (c + c / 64)) u (on (Build.input j .Bit c r)) fun w u' =>
      (u.net.sends r).Adds w ⟨.Bit, c, r, .input, .free, word32 (2 ^ j), false⟩ u'.net ∧ u.Beside u' := gives_sound fun s _ =>
  gives_on (B.input _ j c r hj h (by have := late_big; have := s.small; omega)) fun _ _ s => ⟨r, hl, s.step nofun⟩
theorem gives_keep {l a U} (h : u.net.Names l a) (hl : (u.net.kept l a).ready ≤ 8 * u.net.calls + 8) :
    (reading E V).Gives (64 + (u.net.kept l a).price l.length) u (on (Build.keep l a U)) fun w u' =>
      (u.net.sends (u.net.kept l a).ready).Adds w (u.net.kept l a) u'.net ∧ u.Beside u' :=
  gives_on (B.keep _ l a U h) fun _ _ s => ⟨_, hl, s.step nofun⟩
theorem gives_keepIn {l a U slots} (h : u.net.Names l a) (hl : (u.net.kept l a).ready ≤ 8 * u.net.calls + 8) :
    (reading E V).Gives (64 + ((u.net.kept l a).price (l.length + 1) + 33 * span (u.net.kept l a).ring (u.net.kept l a).count + 128)) u
      (on (Build.keepIn l a U slots)) fun ws u' => (ws.length = 1 + card slots ∧
      (∀ w ∈ ws, u'.net.node w = some (u.net.kept l a)) ∧ u'.net.last = max u.net.last (u.net.kept l a).ready) ∧ u.Beside u' :=
  (gives_on (B.keepIn _ l a U slots h) fun _ _ s => ⟨_, hl, s.2.2.2 ▸ Net.many_step s.2.2.1 nofun⟩).imp fun ws u' _ s =>
    ⟨⟨s.1.1, fun w m => by rw [s.1.2.2.2]; simp [m], by rw [s.1.2.2.2]; rfl⟩, s.2⟩
theorem gives_open {l a U r} (h : u.net.Names l a) (hl : max (u.net.kept l a).ready (r + 1) ≤ 8 * u.net.calls + 8) :
    (reading E V).Gives (64 + (u.net.kept l a).price (l.length + 1)) u (on (Build.open l a U r)) fun p u' => (u.net.sends (max (u.net.kept l a).ready (r + 1))).Shows p
      ⟨(u.net.kept l a).ring, (u.net.kept l a).count, max (u.net.kept l a).ready (r + 1), true, .form l a⟩ u'.net ∧ u.Beside u' :=
  gives_sound fun s _ => gives_on (B.open _ l a U r h (by have := late_big; have := s.small; omega)) fun _ _ s => ⟨_, hl, s.sent nofun⟩
theorem gives_sum {U c r} (h : c < lanes) (hl : r ≤ 8 * u.net.calls + 8) : (reading E V).Gives (64 + c) u (on (Build.sum U c r)) fun y u' =>
    (u'.net.sum y.1 = some (c, r) ∧ u'.net.shown y.2 = some ⟨.Residue, c, r, true, .free⟩ ∧ u'.net.last = max u.net.last r) ∧ u.Beside u' :=
  gives_sound fun s _ => (gives_on (B.sum _ U c r h (by have := late_big; have := s.small; omega)) fun y _ s => ⟨r, hl, s.2.step
    ⟨rfl, rfl, rfl, le_max_left _ _, fun _ x h => ⟨x.output, h, id⟩, fun _ _ h => h, fun p z e => by
      have : p ≠ y.1 := by rintro rfl; simp [s.1] at e
      simpa [this] using e, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩ ⟨rfl, rfl, rfl, rfl⟩ nofun⟩).imp fun y u' _ s =>
    ⟨⟨by rw [s.1.2.2]; simp [Net.tick], s.1.2.shown, by rw [s.1.2.2]; rfl⟩, s.2⟩
/-- The numbers of one tie, on the program alone. -/
theorem numbers_run {t s} (all : List (ℕ × List Wire)) (n : Net) (b : Builder) (old) (z) (sees : E.Sees b.program n z) (ht : n.tie t = some (s, old))
    (hr : z + 576 * all.length ≤ room) (ha : ∀ y ∈ all, y.1 < 32 ∧ y.2 ≠ [] ∧ y.2.length ≤ 32 ∧ ∀ w ∈ y.2, n.Has w) :
    ∃ p z', (all.forM fun y => on (Build.numbers y.1 y.2 t)) b = some ((), { b with program := p }) ∧ z + 64 * all.length ≤ z' ∧ z' ≤ z + 576 * all.length ∧
      E.Sees p { n with calls := n.calls + all.length, tie := Function.update n.tie t (some (s, old ++ all)) } z' := by
  induction all generalizing n b old z with
  | nil => exact ⟨b.program, z, rfl, by simp, by simp, by simpa [← ht] using sees⟩
  | cons y all ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ha y (by simp)
    simp only [List.length_cons] at hr
    obtain ⟨_, p, _, e, sees', rfl⟩ := B.numbers n y.1 y.2 t _ h1 h2 h3 h4 ht b.program z sees (by omega)
    obtain ⟨p', z', e', k1, k2, k⟩ := ih _ { b with program := p } (old ++ [y]) _ sees' (by simp [Net.links]) (by omega)
      fun z m => ha z (by simp [m])
    refine ⟨p', z', run_bind.2 ⟨(), _, by simp [on, e], e'⟩, by simp; omega, by simp; omega, ?_⟩
    simpa [Net.links, Nat.add_assoc, Nat.add_comm 1] using k
/-- A tie with its numbers. -/
theorem gives_tied {x l} (hx : x = Build.tieParts l ∨ ∃ w, l = [w] ∧ x = Build.tie w) (h : l.length < lanes) (hl : ∀ w ∈ l, u.net.Has w)
    {all : List (ℕ × List Wire)} (ha : ∀ y ∈ all, y.1 < 32 ∧ y.2 ≠ [] ∧ y.2.length ≤ 32 ∧ ∀ w ∈ y.2, u.net.Has w) :
    (reading E V).Gives (64 + (l.length + (l.map u.net.count).sum) + 576 * all.length) u (on x >>= fun t => all.forM fun y => on (Build.numbers y.1 y.2 t)) fun _ u' =>
      ∃ t, u'.net.tie t = some (l, all) := by
  rintro b ⟨rfl, sees, ⟨s1, ⟨t1, t2, t3, t4, t5⟩, c, ls⟩, cuts⟩ hr
  have hr : _ ≤ room - u.size := hr
  obtain ⟨t, p, _, e, sees', h0, rfl⟩ := B.ties _ l h hl x hx _ _ sees (by omega)
  obtain ⟨p', z', e', k1, k2, k⟩ := numbers_run B (t := t) (s := l) all _ { u.state with program := p } [] _ sees' (by simp [Net.links]) (by omega) ha
  obtain ⟨n', en, k⟩ : ∃ n', ({ u.net with calls := u.net.calls + 1 + all.length, tie := Function.update u.net.tie t (some (l, all)) } : Net) = n' ∧
      E.Sees p' n' z' := ⟨_, rfl, by simpa [Net.links] using k⟩
  have a : u.net.Within n' := by
    subst en
    refine ⟨rfl, rfl, rfl, le_rfl, fun _ x h => ⟨x.output, h, id⟩, fun _ _ h => h, fun _ _ h => h, fun i z m => ?_, fun _ _ h => h, fun _ _ h => h⟩
    have : i ≠ t := by rintro rfl; simp [h0] at m
    simpa [Net.links, this] using m
  have calls : n'.calls = u.net.calls + 1 + all.length := by subst en; rfl
  have last : n'.last = u.net.last := by subst en; rfl
  refine ⟨(), { u.state with program := p' }, ⟨{ u.state with program := p' }, n', u.tops, z'⟩, run_bind.2 ⟨t, _, by simp [on, e], e'⟩,
    ⟨rfl, k, ⟨by rw [a.terms, a.parties]; exact s1, by dsimp only; omega, by subst en; exact c,
      fun x m => ⟨a.shown (ls x m).1, (ls x m).2⟩⟩, cuts.imp fun _ _ h => h.grow c a rfl⟩,
    ⟨by show room - _ ≤ room - z' + _; omega, by simp [reading], ⟨a, List.prefix_rfl, rfl, rfl, by dsimp only; omega⟩, fun g => g.within c a,
      fun _ _ h => a.bits h, fun p c ⟨x, h1, h2, h3, h4, h5, h6, h7⟩ => ⟨x, a.shown h1, h2, h3, h4, h5, h6.trans a.last, h7⟩, fun _ h => h⟩,
    t, by subst en; simp⟩
theorem gives_output {w x} (h : u.net.node w = some x) : (reading E V).Gives 64 u (on (Build.output w)) fun _ u' =>
    (u'.net.node w = some { x with output := true } ∧ u'.net.last = u.net.last) ∧ u.Beside u' :=
  (gives_on (B.output _ w x h) fun _ _ s => ⟨0, by omega, s ▸ Net.output_step h⟩).imp fun _ u' _ s => ⟨by rw [s.1]; simp [Net.tick], s.2⟩
/-- An open place on one vector, from the next panel or the guards. -/
theorem gives_opens {a x r} (h : u.net.node a = some x) (hl : max x.ready r + 1 ≤ 8 * u.net.calls + 8) (hc : x.count < lanes) :
    (reading E V).Gives (64 + (2 * (x.count + 1) + span x.ring x.count)) u (Builder.open a r) fun p u' =>
      (u.net.sends (max x.ready r + 1)).Shows p ⟨x.ring, x.count, max x.ready r + 1, true, .form [] (some a)⟩ u'.net := by
  intro b hb hr
  have := hb.2.2.1.small
  have s := hb.2.2.1.sets
  have := late_big
  have e0 : room = 2 ^ 30 - 64 := rfl
  have k : u.net.kept [] (some a) = ⟨x.ring, x.count, x.ready + 1, .kept, .form [] (some a), 0#u32, false⟩ := by
    simp [Net.kept, Net.wires, Net.ring, Net.count, Net.ready, h]
  obtain ⟨U, eU⟩ : ∃ U, senders a b = some (U, { b with turn := b.turn + b.narrow }) := by
    obtain ⟨_, ec, rfl⟩ := (B.node _ _ _ a x hb.2.1 h).1 hc
    have : nextPanel b = some (panel b.preparers b.turn b.narrow, { b with turn := b.turn + b.narrow }) := by
      refine run_bind.2 ⟨_, _, rfl, run_bind.2 ⟨(), b, ?_, rfl⟩⟩
      rw [run_need, ← hb.1]; exact ⟨⟨s.2.1, by omega, s.2.2.1⟩, rfl⟩
    by_cases g : b.guards = 0#u32
    · exact ⟨_, run_bind.2 ⟨_, _, this, run_bind.2 ⟨_, _, rfl, by rw [run_ite, if_pos g]; rfl⟩⟩⟩
    · exact ⟨_, run_bind.2 ⟨_, _, this, run_bind.2 ⟨_, _, rfl, by
        rw [run_ite, if_neg g]; exact run_bind.2 ⟨x.count, _, by simp [on, ec], rfl⟩⟩⟩⟩
  obtain ⟨p, p', n', e, sees, t⟩ := B.open _ [] (some a) U r
    ⟨by simp [Net.wires], by simp, by simpa [Net.wires] using Net.has_of h⟩ (by omega) b.program _ hb.2.1 (by change _ ≤ room - _ at hr; simp only [k, Node.price, List.length_nil]; omega)
  simp only [k, Node.price, List.length_nil, Nat.zero_add, Nat.reduceAdd] at sees
  simp only [k, show max (x.ready + 1) (r + 1) = max x.ready r + 1 by omega] at t
  obtain ⟨h1, h2⟩ := holds_step (b' := { b with program := p', turn := b.turn + b.narrow }) hb hr (t.sent nofun) hl sees
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by rw [← hb.1]; simp; omega) (.inl rfl)
  exact ⟨p, _, _, run_bind.2 ⟨_, _, eU, by simp [on, e]⟩, h1, h2, t⟩

end Refine.Yedoma
