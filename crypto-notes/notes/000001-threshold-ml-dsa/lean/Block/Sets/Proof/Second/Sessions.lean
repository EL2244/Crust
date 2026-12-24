import Block.Proof.Second.Sessions
import Block.Sets.Statement
import Block.Sets.Proof.Second.Sound
/-! # The steps of key generation, resharing and a batch are safe -/
noncomputable section
namespace Block.Sets.Middle.OnCore
open Block.Middle Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {g : Table} {bad : ℕ → Prop} {Q : Caps} {J J' : Joint} {s : Said} {i n : ℕ} {m : Machine} {cmd : ℕ → Command τ → Prop} {α : Type}

theorem Sound.send (h : Sound g bad J s i m cmd) {sid t L x} {P : α → Joint → Prop} {k : Unit → Party α}
    (sd : J.Sends g bad s i ⟨sid, t, none, L⟩)
    (hk : ∀ J', J.Grows g bad (some i) J' → Sound g bad J' s i m cmd → Safe g bad Q s i P (k ()) J') :
    Safe g bad Q s i P (act (.send (Place.at ⟨sid, t, none, L⟩) x) >>= k) J := by
  refine ⟨fun _ e => .inr (by cases e; exact ⟨rfl, sd, nofun⟩), fun r J' q => hk J' q.2.1 (h.mono q.2.1 (.refl s) (fun _ _ => id) ?_)⟩
  rintro _ _ _ _ ⟨t', S, w⟩
  exact ⟨t', S, (q.2.2 _ _ w).resolve_left nofun⟩
theorem Sound.commit (h : Sound g bad J s i m cmd) {a : Place} {δ} {P : α → Joint → Prop} {k : Unit → Party α} (v : J.Vows g bad s i a)
    (hk : ∀ J', J.Grows g bad (some i) J' → Sound g bad J' s i m cmd → Safe g bad Q s i P (k ()) J') :
    Safe g bad Q s i P (act (.commit a.at δ) >>= k) J :=
  ⟨fun _ e => .inr (by cases e; exact ⟨rfl, v⟩), fun _ J' q => hk J' q.2.1 (h.same q.2.1 q.2.2)⟩
theorem Sound.store (h : Sound g bad J s i m cmd) {sid x} (hx : s.lined x.hold ∧ J.p.key = some x.hold.key ∧ J.p.Kept sid) :
    Sound g bad J s i (m.store n sid x) cmd := by
  have b := h.set (n := n) (r := none) nofun nofun
  refine ⟨fun o y q => ?_, b.loaded, fun n' r q => (b.runs n' r q).mono (.refl none) (.refl s) (fun _ => id) subset_rfl (fun _ _ _ => id)
    fun _ _ _ _ _ _ _ _ => id, b.apart, b.spent⟩
  by_cases e : o = sid
  · subst e; cases (update_self ..).symm.trans q; exact hx
  · exact h.stored o y ((update_of_ne e ..).symm.trans q)
/-- The last check of a key generation or resharing passed, so the core keeps the shares. -/
theorem Joint.Inv.last (F : J.Inv g bad Q s) {sid t Xi bits t' x y sd D a db}
    (q : J.Passed g bad ⟨sid, t, none, [.opened Xi bits t', x, y, .seed sd, .sums D a db]⟩) (acc : t.gen → Accepted bits t') :
    J.p.Kept sid ∧ (t.gen → J.p.key = some (keyOf sd t')) := by
  obtain ⟨-, ⟨d, -, -, sh⟩, -⟩ := F.board.vowed _ _ (F.board.vowed_of q.1.2.1 (Task.Fit.honest (F.started.fit _ _ q.1.1.1)))
  rcases sh with ⟨r, ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e, -⟩⟩ | ⟨-, _, _, e⟩ <;> cases e
  rcases (F.keyed _ _ d r).stage with c | ⟨_, _, _, _, k, w⟩
  · exact nomatch c.2.1.symm.trans q.1.2.2
  · rename_i p
    obtain ⟨-, ⟨-, -, -, sh⟩, -⟩ := F.board.vowed _ _ (F.board.vowed_of q.1.2.1 (Task.Fit.honest (F.started.fit _ _ q.1.1.1)))
    rcases sh with ⟨-, ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e, p⟩⟩ | ⟨-, _, _, e⟩ <;> cases e
    cases F.place_eq p.1.1.1 k.1.1 p.1.2.1 k.2.1 rfl rfl
    rcases (w.resolve_left (not_not.2 p.2)).2 with c | ⟨_, _, _, _, k', w⟩
    · exact nomatch c.1.symm.trans q.1.2.2
    · cases F.place_eq q.1.1.1 k'.1.1 q.1.2.1 k'.2.1 rfl rfl
      exact w q.2 acc

theorem Sound.keying (h : Sound g bad J s i m cmd) {sid t} (L : List In) (ok : RunOk g bad J s i m (cmd n) (.keying sid t L.tail)) :
    Safe g bad Q s i (Done g bad s i n cmd False) (m.keying i n sid t L) J := by
  have next {J'} (e : J.Grows g bad (some i) J') (h' : Sound g bad J' s i m cmd) {L'}
      (q : ∀ y sd x, L' = [.go, y, .seed sd, x] → J'.Passed g bad ⟨sid, t, none, [.seed sd, x]⟩) :
      Sound g bad J' s i (m.set n (Run.keying sid t L')) cmd :=
    h'.set (fun _ w => by cases w; exact ⟨e.keeps ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, q⟩) nofun
  unfold Machine.keying
  dsimp only
  split
  · exact h.send ⟨ok.1, .inl rfl⟩ fun J' e h' => Sound.quiet (next e h' (by nofun))
  · exact h.send ⟨ok.1, .inr ⟨ok.2.1, .inl ⟨_, _, _, rfl⟩⟩⟩ fun J' e h' => Sound.quiet (next e h' (by nofun))
  · exact h.commit (a := ⟨sid, t, none, _⟩) ⟨ok.1, rfl, ok.2.2.2.1, .inl ⟨ok.2.1, .inl ⟨_, _, _, _, rfl⟩⟩⟩ fun J' e h' => Sound.quiet (next e h' (by nofun))
  · exact h.given (.inl ⟨_, rfl⟩) fun J' _ h' e _ => Sound.quiet (next e h' (by nofun))
  · refine h.given (.inr ⟨_, rfl⟩) fun J' _ h' e p => ?_
    have q := p ⟨sid, t, none, _⟩ rfl (e.keeps ok.1).1
    refine h'.send ⟨e.keeps ok.1, .inr ⟨ok.2.1, .inr ⟨_, _, _, _, _, rfl, q⟩⟩⟩ fun J'' e' h'' => ?_
    refine ⟨fun _ x => (next (e.trans e') h'' fun _ _ _ w => by cases w; exact e'.passed _ q).later x.le, fun _ _ _ w => ?_, nofun, by simp⟩
    split_ifs at w
    cases w; exact ⟨t, _, _, _, ok.2.1, e'.passed _ q⟩
  · exact h.commit (a := ⟨sid, t, none, _⟩) ⟨ok.1, rfl, ok.2.2.2.1, .inl ⟨ok.2.1, .inr ⟨_, _, _, _, _, _, _, _, rfl, ok.2.2.2.2 _ _ _ rfl⟩⟩⟩
      fun J' e h' => Sound.quiet (next e h' (by nofun))
  · split
    swap; · exact h.given (.inr ⟨_, rfl⟩) fun J' _ h' _ _ => Sound.quiet (h'.set (r := none) nofun nofun)
    rename_i l Xi b t' x y sd D a db _ c
    refine h.given (.inr ⟨_, rfl⟩) fun J' F' h' e p => ?_
    have q := p ⟨sid, _, none, _⟩ rfl (e.keeps ok.1).1
    show Safe _ _ _ _ _ _ (if Accepted b t' ∧ Conforms c (g (.weights (label sid) sd)) Xi (dqOf 0 a) l then _ else _) J'
    split_ifs with acc
    swap; · exact h'.quiet
    obtain ⟨kept, key⟩ := F'.last q fun _ => acc.1
    refine ⟨fun s' x => (h'.later x.le).store ⟨x.born _ c _ List.mem_cons_self (ok.2.2.1 c rfl), key rfl, kept⟩, nofun,
      fun k hk => ?_, by simp⟩
    cases List.mem_singleton.1 hk
    exact ⟨key rfl, .inl ⟨sid, c, ok.2.2.1 c rfl, q.1.1.1⟩⟩
  · exact h.quiet

theorem Sound.fetch (h : Sound g bad J s i m cmd) {sid t new} {P : α → Joint → Prop} {k : Option Machine → Party α}
    (legal : J.Named sid t → J.b.drawn sid = none → J.Reads s t)
    (no : ∀ J', Sound g bad J' s i m cmd → Safe g bad Q s i P (k none) J')
    (yes : ∀ J' f, let m' : Machine := { m with got := update m.got sid (update (m.got sid) new f) }
      J.Grows g bad (some i) J' → Sound g bad J' s i m' cmd → J.Named sid t ∧ J'.Drawn sid t → (new = false → J'.Pubs bad m' sid t) →
      (if new then ∃ c ∈ t.receivers, i ∈ c.parties else i ∈ t.S) → Safe g bad Q s i P (k (some m')) J') :
    Safe g bad Q s i P (m.fetch sid t new >>= k) J := by
  refine ⟨.inr legal, fun r J' q => ?_⟩
  have h' := h.same q.2.1 q.2.2.1
  cases r with
  | none => exact no J' h'
  | some f =>
    obtain ⟨d, pub, mem⟩ := q.2.2.2 f rfl
    exact yes J' f q.2.1 (h'.fetched d.2 pub).1 d (h'.fetched d.2 pub).2 (mem i rfl)

theorem Sound.join (h : Sound g bad J s i m cmd) {sid t x listed} (L : List In) (ok : RunOk g bad J s i m (cmd n) (.joining sid t x listed)) :
    Safe g bad Q s i (Done g bad s i n cmd False) (m.join n sid t x listed L) J := by
  obtain ⟨old, h₀, S, c, rfl, rfl, st, mem⟩ := ok
  unfold Machine.join
  split
  · refine h.given (.inr ⟨_, rfl⟩) fun J' F' h' e p => ?_
    refine h'.fetch (fun nm dr => ?_) (fun _ w => w.quiet) fun J'' f e' h'' d _ mem => ?_
    · have := (p ⟨sid, _, none, _⟩ rfl nm).1.1.2; rw [show J'.b.drawn _ = none from dr] at this; cases this
    · obtain ⟨_, ⟨⟩, mem⟩ := mem
      refine ⟨fun _ w => Sound.later (h''.set (fun _ v => by cases v; exact ⟨old, h₀, S, c, rfl, rfl, st, fun _ => ⟨mem, d.2.1⟩⟩) (by nofun)) w.le,
        fun _ _ _ w => ?_, nofun, by simp⟩
      cases w
      have q := p ⟨sid, _, none, _⟩ rfl d.1
      obtain ⟨-, ⟨-, -, -, sh⟩, -⟩ := F'.board.vowed _ _ (F'.board.vowed_of q.1.2.1 (Task.Fit.honest (F'.started.fit _ _ d.1)))
      rcases sh with ⟨-, ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e, -⟩⟩ | ⟨-, _, _, e⟩ <;> cases e
      exact ⟨_, _, _, _, rfl, e'.passed _ q⟩
  · rename_i l Xi b t' y z sd D a db
    refine h.given (.inr ⟨_, rfl⟩) fun J' F' h' e p => ?_
    show Safe _ _ _ _ _ _ (if Conforms c (g (.weights (label sid) sd)) Xi (dqOf D a) l then _ else _) J'
    split_ifs
    swap; · exact h'.quiet
    have q := p ⟨sid, _, none, _⟩ rfl ((mem rfl).2.imp fun _ => e.named _ _)
    obtain ⟨lined, key, -⟩ := F'.started.old _ _ q.1.1 old h₀ (.inl ⟨_, _, rfl⟩)
    have fit := F'.started.fit _ _ q.1.1.1
    have ag : s.Agreed bad h₀ c := ⟨sid, old, S, fit.2.1, fit.2.2.1, fun j hj n =>
      (F'.board.vowed _ _ (F'.board.vowed_of q.1.2.1 (mem_filter.2 ⟨hj, n⟩))).2.1.2.2.1 _ _ _ _ rfl⟩
    refine ⟨fun s' x => (h'.later x.le).store ⟨x.moved h₀ c _ List.mem_cons_self st (mem rfl).1 lined ag, key, (F'.last q nofun).1⟩, nofun,
      fun k hk => ?_, by simp⟩
    cases List.mem_singleton.1 hk
    exact ⟨key, .inr ⟨_, _, _, st⟩⟩
  · exact h.quiet

theorem Sound.batch (h : Sound g bad J s i m cmd) {sid t old x} (L : List In) (ok : RunOk g bad J s i m (cmd n) (.batch sid t old x L.tail)) :
    Safe g bad Q s i (Done g bad s i n cmd False) (Sets.batch i n m sid t old x L) J := by
  obtain ⟨S, k, rfl, d, mem, pub⟩ := ok
  have next {J'} (e : J.Grows g bad (some i) J') (h' : Sound g bad J' s i m cmd) {L'} :
      Sound g bad J' s i (m.set n (Run.batch sid (.batch old x S k) old x L')) cmd :=
    h'.set (fun _ w => by cases w; exact ⟨S, k, rfl, e.keeps d, mem, pub.grows e d⟩) nofun
  unfold Sets.batch
  dsimp only
  split
  · exact h.send ⟨d, .inl rfl⟩ fun J' e h' => Sound.quiet (next e h')
  · exact h.commit (a := ⟨sid, _, none, _⟩) ⟨d, rfl, nofun, .inr ⟨rfl, _, _, rfl⟩⟩ fun J' e h' => Sound.quiet (next e h')
  · exact h.given (.inl ⟨_, rfl⟩) fun J' _ h' e _ => Sound.quiet (next e h')
  · refine h.given (.inr ⟨_, rfl⟩) fun J' _ h' e p => Sound.quiet ?_
    have b := h'.set (n := n) (r := none) nofun nofun
    refine ⟨b.stored, fun o y q => ?_, fun n' r q => (b.runs n' r q).mono (.refl none) (.refl s) (fun _ => id) subset_rfl (fun _ _ _ => id)
      fun _ _ _ _ _ _ _ _ => id, b.apart, b.spent⟩
    by_cases c : o = sid
    · subst c; cases (update_self ..).symm.trans q
      exact ⟨S, k, rfl, mem, p ⟨o, _, none, _⟩ rfl (e.keeps d).1, pub.grows e d⟩
    · exact h'.loaded o y ((update_of_ne c ..).symm.trans q)
  · exact h.quiet
end Block.Sets.Middle.OnCore
