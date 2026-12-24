import Graupel.Turns.Whole.Proof.JoinWave
/-! Graupel with tokens, from ideal pads to stored shares: the test of a reply and the share of z keep the invariant. -/
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Ground
open Classical Finset Function Graupel.Proof.Games Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
variable {E : Engine} {S : Setup E} {C : Caps} {G : Ground C S} {s : Memory S} {w w' : World C S} {r : ℕ} {i : Fin 56}
  {W : Content S} {a a' : At S} {o o' : Pick} {h : Up.Tokens.Kept (Value S)} {x : Input S} {k : Graupel.Party}

variable {ρ : Seeds} {ls : Ls} {y : ℕ → ZMod 128}
theorem tried_keeps : let t := (G.tried w a W y).1
    t.stage = w.t.stage ∧ t.used = w.t.used ∧ t.mus = w.t.mus ∧ t.crew = w.t.crew ∧ t.blocks = w.t.blocks ∧
    (∀ τ, τ ≠ (W.rid G.N, a.i) → t.cleared τ = w.t.cleared τ) ∧
    (∀ c ∈ t.tested, c ∈ w.t.tested ∨ c = ((W.rid G.N, a.i), a.party)) ∧
    (¬ IsLeast (W.hon G.R : Set Graupel.Party) a.party → t.cleared = w.t.cleared) ∧
    (G.Full w W a.i → IsLeast (W.hon G.R : Set Graupel.Party) a.party → G.Passes a W y → (t.cleared (W.rid G.N, a.i)).isSome) := by
  unfold tried
  by_cases f : G.Full w W a.i
  swap; · rw [if_neg f]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => .inl, fun _ => rfl, fun u => (f u).elim⟩
  rw [if_pos f]
  by_cases l : IsLeast (W.hon G.R : Set Graupel.Party) a.party
  · rw [if_pos l]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ u => update_of_ne u .., fun _ u => (List.mem_cons.1 u).symm, fun u => (u l).elim,
      fun _ _ p => by simp [Up.Tokens.Tries.clear, p]⟩
  · rw [if_neg l]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ u => (List.mem_cons.1 u).symm, fun _ => rfl, fun _ u => (l u).elim⟩
variable (nm : Names) (z : G.Inv s w)
include nm z
/-- The state below after a test, with or without a share of z. -/
theorem Inv.tried (T : s.tries a.run a.i = .locked a W ρ o ls) (g : G.Grow none s (s.put a.run a.i .over) w w')
    (e1 : w'.content = w.content) (e2 : w'.base = w.base)
    (sent : ∀ x k, (w'.sent x k).isSome → (w.sent x k).isSome ∨ x = a.onZ G.T W ρ o ls ∧ k = a.party ∧ G.Passes a W y)
    (h : (w'.t = (G.tried w a W y).1 ∧ w'.read = (G.tried w a W y).2) ∨ G.Full w W a.i ∧
      (s.put a.run a.i .over).All G.R W.toFixed a.i 7 ∧ ∃ k, G.Matches w W a.i k ∧
      w'.t = (G.tried w a W y).1.set (W.rid G.N, a.i) .over ∧ w'.read = G.lastCells k ++ (G.tried w a W y).2) :
    G.Boxed (s.put a.run a.i .over) w' ∧ G.Drawn (s.put a.run a.i .over) w' := by
  obtain ⟨-, -, sh, st, -⟩ := show G.Trying s w a.run a.i (.locked ..) from T ▸ z.ran.tries a.run a.i
  have hold := z.holds sh
  have low : (s.tries a.run a.i).rank < 7 := by rw [T]; exact (by decide : 6 < 7)
  have mem : a.party ∈ W.hon G.R := (z.ran.coined hold).1.1
  have rank : 7 ≤ ((s.put a.run a.i .over).tries a.run a.i).rank := by rw [put_self]; exact le_rfl
  have told (W' ρ' i' ct) (u : ∀ k ∈ (Content.toFixed W').hon G.R, (w'.sent (.l W' ρ' i' ct) k).isSome) :
      ∀ k ∈ W'.hon G.R, (w.sent (.l W' ρ' i' ct) k).isSome := fun k m => (sent _ _ (u k m)).resolve_right fun v =>
    absurd ((congrArg Input.rank v.1).trans onZ_rank) (by decide : ¬ 5 = 7)
  obtain ⟨t1, t2, t3, t4, -, t6, t7, t8, t9⟩ := tried_keeps (G := G) (w := w) (a := a) (W := W) (y := y)
  by_cases f : G.Full w W a.i
  swap
  · obtain ⟨h1, h2⟩ := h.resolve_right fun u => f u.1
    rw [Ground.tried, if_neg f] at h1 h2
    refine ⟨g.boxed' z.boxed (h1 ▸ rfl) (h1 ▸ rfl) (h1 ▸ rfl) (fun _ _ _ => e2 ▸ rfl) (fun _ _ _ u => by simpa only [Full, e1] using u)
      told fun a' W' _ _ _ k f' u => (sent _ _ u).resolve_right fun v => f ?_, g.more z.drawn (l := [_]) h2 (by simp) fun c u => ?_⟩
    · obtain ⟨rfl, t⟩ := onZ_same v.1; exact t ▸ f'
    obtain rfl := List.mem_singleton.1 u
    refine ⟨fun ⟨k, W', h3, h4, h5⟩ => ?_, a.party, W, g.holds _ _ _ hold, g.content _ _ _ _ sh.2.1, .inr ⟨⟨_, g.lots.steers st⟩, rank⟩⟩
    obtain ⟨rfl, t⟩ := holds_same hold h3
    obtain rfl : W = W' := Option.some.inj (sh.2.1.symm.trans (t ▸ h4))
    exact h5.elim f fun u => by omega
  have read : (G.tried w a W y).2 = w.read := by rw [Ground.tried, if_pos f]
  have c := z.boxed.crewed W a.i ⟨_, mem⟩ f
  have move {x} (e : w'.t = (G.tried w a W y).1.set (W.rid G.N, a.i) x) (p : G.Staged (s.put a.run a.i .over) w' W a.i x) :
      G.Boxed (s.put a.run a.i .over) w' := by
    refine z.moved nm g f ⟨_, mem⟩ (by rw [e, ← t1]; rfl) (e ▸ t2) (e ▸ t3) (e ▸ t4) (e ▸ t6) (fun τ k m => ?_) e1 e2 p
      ⟨g.crew c (by rw [e, ← t4]; rfl), fun k a' ρ' o' ls' u l v => ?_⟩ (fun W' ρ' i' ct u => .inl (told _ _ _ _ u))
      fun a' W' _ _ _ k u => (sent _ _ u).imp id fun v => onZ_same v.1
    · refine (t7 _ (by rwa [e] at m)).imp id fun v => ?_
      cases v; exact ⟨rfl, a.run, g.holds _ _ _ hold, rank⟩
    rw [e]
    by_cases t : k = a.party
    · subst t
      refine t9 f l ((sent _ _ v).elim (fun v => ?_) (·.2.2))
      rw [z.unsent (onZ_batch ▸ hold) (by rwa [onZ_i, onZ_rank, u])] at v
      nomatch v
    · show ((G.tried w a W y).1.cleared _).isSome
      rw [t8 fun l' => t (l.unique l')]
      exact c.2 k a' ρ' o' ls' u l ((sent _ _ v).resolve_right fun v => t v.2.1)
  rcases h with ⟨h1, h2⟩ | ⟨-, all, k, mt, h1, h2⟩
  · refine ⟨move (x := w.t.stage (W.rid G.N, a.i)) ?_ (g.staged (z.boxed.staged W a.i ⟨_, mem⟩ f) (told W · a.i)),
      g.drawn z.drawn (h2.trans read)⟩
    rw [h1, Up.Tokens.Tries.set, ← t1, update_eq_self]
  · refine ⟨move h1 (.inr all), ?_⟩
    rw [read, lastCells] at h2
    split_ifs at h2
    exacts [g.drawn z.drawn h2, g.draws z.drawn h2 (mt.holds z) (congrArg (·.2) mt.2.1) (z.not_all hold low) all]
theorem kept_respond : G.Kept w s (.respond r i y) := by
  rw [Kept, answer]; split
  swap; · exact .pure fun _ => z
  next a W ρ o ls T =>
  obtain ⟨rfl, rfl, sh, st, tl⟩ := show G.Trying s w r i (.locked ..) from T ▸ z.ran.tries r i
  have hold := z.holds sh
  have low : (s.tries a.run a.i).rank < 7 := by rw [T]; exact (by decide : 6 < 7)
  have mem : a.party ∈ W.hon G.R := (z.ran.coined hold).1.1
  have hold' : s.Holds a.run a.party (a.onZ G.T W ρ o ls).batch := onZ_batch ▸ hold
  have d := z.due hold' (by rwa [onZ_i, onZ_rank])
  have none := z.unsent hold' (by rwa [onZ_i, onZ_rank])
  have other (l : w.Last G.R (a.onZ G.T W ρ o ls) a.party) (k) (u : k ∈ (W.hon G.R).erase a.party) : ∃ r y v,
      w.sent (a.onZ G.T W ρ o ls) k = some (r, y) ∧ w.memo (a.onZ G.T W ρ o ls) k = some (y - v) ∧
      G.Responded w k r (w.share W.task k) v (a.onZ G.T W ρ o ls) W ρ ls a.i := by
    obtain ⟨r, y, v, h1, h2, h3⟩ := z.other l (onZ_hon ▸ u)
    rw [onZ_batch] at h3
    exact ⟨r, y, v, h1, h2, formed_onZ.1 h3⟩
  have box (l : w.Last G.R (a.onZ G.T W ρ o ls) a.party) : G.Full w W a.i ∧ ∃ h,
      (w.t.stage (W.rid G.N, a.i) = .picked h ∨ w.t.stage (W.rid G.N, a.i) = .told h ∨ w.t.stage (W.rid G.N, a.i) = .locked h) ∧
      G.Matches w W a.i h := by
    have f (k) (u : k ∈ W.hon G.R) : w.content W.toFixed a.i k = some W := by
      by_cases t : k = a.party
      · exact t ▸ sh.2.1
      · obtain ⟨_, _, _, -, -, b', o', h1, -⟩ := other l k (mem_erase.2 ⟨t, u⟩)
        exact h1.2.1
    have := z.boxed.staged W a.i ⟨_, mem⟩ f
    rcases e : w.t.stage (W.rid G.N, a.i) with _ | h | h | h | _ <;> rw [e] at this
    exacts [this.elim, ⟨f, h, .inl rfl, this.1⟩, ⟨f, h, .inr (.inl rfl), this.1⟩,
      ⟨f, h, .inr (.inr rfl), this.1⟩, this.elim (fun u => nomatch u.same st) fun u => (z.not_all hold low u).elim]
  obtain ⟨t1, -, -, -, t5, -, -, t8, t9⟩ := tried_keeps (G := G) (w := w) (a := a) (W := W) (y := y)
  refine (sim_respond z.stored.1 d (fun f => ?_) fun p l => ?_).map ?_
  · obtain ⟨tk, c1, c2⟩ := (z.boxed.crewed W a.i ⟨_, mem⟩ f).1
    obtain ⟨r, u, c3, c4⟩ := c2 _ mem
    obtain ⟨u', c5⟩ := sh.2.2
    cases c3.symm.trans c5
    refine ⟨tk, ⟨c1, mem, fun m => ?_⟩, c4⟩
    obtain ⟨W', r', e1, f', h', l⟩ := z.boxed.tested _ _ m
    obtain rfl := z.full nm f f' ⟨_, mem⟩ ⟨_, (z.ran.coined h').1.1⟩ e1
    obtain rfl := z.one hold h' rfl
    exact absurd l low.not_ge
  · obtain ⟨f, h, e, m⟩ := box l
    obtain ⟨e1, e2, e0⟩ := m.member sh mem st
    have clear : ((G.tried w a W y).1.cleared (W.rid G.N, a.i)).isSome := by
      by_cases lead : IsLeast (W.hon G.R : Set Graupel.Party) a.party
      · exact t9 f lead p
      have least := (W.hon G.R).isLeast_min' ⟨_, mem⟩
      obtain ⟨_, _, _, u, -⟩ := other l _ (mem_erase.2 ⟨fun t => lead (t ▸ least), least.1⟩)
      rw [t8 lead]
      exact (z.boxed.crewed W a.i ⟨_, mem⟩ f).2 _ a ρ o ls rfl least (by rw [u]; rfl)
    obtain ⟨x, clear⟩ := Option.isSome_iff_exists.1 clear
    refine ⟨h, x, ⟨t1 ▸ e, clear⟩, ?_⟩
    rw [responded_eq h m, ← e2, ← onZ_hon (a := a) (T := G.T) (ρ := ρ) (o := o) (ls := ls)]
    refine (last_value _ d.1 fun k u => ?_).trans (by rw [← e1, ← e0]; rfl)
    rw [onZ_hon] at u
    obtain ⟨r', y, v, h1, h2, b', o', h3, h4, -, rfl, -⟩ := other l k u
    obtain ⟨e3, e4, e5⟩ := m.member h3 (mem_of_mem_erase u) h4
    exact ⟨r', y, h1, by rw [h2, e3, e4, e2, ← e5]⟩
  have m := later_put (s := s) (r := a.run) (i := a.i) (y := .over) (by simp [T, Try.rank])
  rintro _ w' (⟨p, rfl⟩ | ⟨p, v, hw⟩) al
  · have g : G.Grow Option.none s _ w { w with t := (G.tried w a W y).1, read := (G.tried w a W y).2 } :=
      ⟨m, .refl, List.Subset.refl _, List.Subset.refl _, fun _ _ _ e => ⟨e, rfl⟩, fun _ _ _ _ => id,
        fun _ _ _ e _ => ⟨e, rfl, rfl⟩, fun _ _ _ => id⟩
    have b := z.tried nm (y := y) T g rfl rfl (fun _ _ => .inl) (.inl ⟨rfl, rfl⟩)
    exact ⟨al, g.sealed z.sealed z.sealed.apart (fun _ _ _ => .inl) rfl, z.ran.put g trivial nofun rfl nofun,
      g.based z.sealed z.based rfl rfl t5 fun _ _ => id, g.padded z.padded rfl rfl rfl, b.1, b.2, z.stored⟩
  let V := G.onZ a W o (w.share W.task a.party)
  obtain ⟨t, l, rfl⟩ : ∃ t l, w' = { w.send (a.onZ G.T W ρ o ls) a v V with t := t, read := l } := by
    rcases hw with ⟨-, rfl⟩ | ⟨-, _, _, -, rfl⟩ <;> exact ⟨_, _, rfl⟩
  have g := grow_send (G := G) (u := v) (v := V) m none t l
  have mine : (w.send (a.onZ G.T W ρ o ls) a v V).sent (a.onZ G.T W ρ o ls) a.party = some (a.run, v) := by simp [send_sent]
  have blocks : t.blocks = w.t.blocks := by
    rcases hw with ⟨-, e⟩ | ⟨-, _, _, -, e⟩ <;> exact (congrArg (·.t.blocks) e).trans t5
  have rank : (a.onZ G.T W ρ o ls).rank ≤ ((s.put a.run a.i .over).tries a.run (a.onZ G.T W ρ o ls).i).rank := by
    rw [onZ_i, onZ_rank, put_self]; exact le_rfl
  have b := z.tried nm (y := y) T g rfl rfl (fun x k u => by
    by_cases e : x = a.onZ G.T W ρ o ls ∧ k = a.party
    exacts [.inr ⟨e.1, e.2, p⟩, .inl ((send_other (v := V) e).1 ▸ u)]) (by
    rcases hw with ⟨-, e⟩ | ⟨n, k, x, u, e⟩
    · exact .inl ⟨congrArg (·.t) e, congrArg (·.read) e⟩
    obtain ⟨f, k', e', mt⟩ := box n
    have all := z.all m n hold' rank
    rw [onZ_batch, onZ_i, onZ_rank] at all
    obtain rfl : k = k' := by
      have u := t1 ▸ u.1
      rcases u with u | u | u <;> rcases e' with e' | e' | e' <;> cases u.symm.trans e' <;> rfl
    exact .inr ⟨f, all, k, mt, congrArg (·.t) e, congrArg (·.read) e⟩)
  refine ⟨al, g.sealed z.sealed z.sealed.apart (fun _ _ _ => .inl) rfl, z.ran.put g trivial nofun rfl nofun,
    g.based z.sealed z.based rfl rfl blocks fun _ _ => id, g.pad z.padded (fun x k => ?_) fun _ _ _ _ => .inl, b.1, b.2, z.stored⟩
  by_cases e : x = a.onZ G.T W ρ o ls ∧ k = a.party
  · obtain ⟨rfl, rfl⟩ := e
    exact .inr ⟨_, _, mine, List.mem_cons_self, d.1, hold', rank, V, (send_memo ..).trans (if_pos ⟨rfl, rfl⟩), _,
      (by rw [onZ_batch]; exact z.has hold), formed_onZ.2 ⟨a.b, o, g.shows sh, st, rfl, rfl, g.some tl⟩⟩
  · exact .inl (send_other (v := V) e)
end Graupel.Proof.Two.Whole.Wide.Tokens.Ground
