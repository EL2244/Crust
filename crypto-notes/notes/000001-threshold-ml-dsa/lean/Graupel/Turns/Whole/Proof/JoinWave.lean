import Graupel.Turns.Whole.Proof.JoinMore
/-! Graupel with tokens, from ideal pads to stored shares: the share of v keeps the invariant. -/
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Ground
open Classical Finset Function Graupel.Proof.Games Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
variable {E : Engine} {S : Setup E} {C : Caps} {G : Ground C S} {s : Memory S} {w w' : World C S} {r : ℕ} {i : Fin 56}
  {W : Content S} {a a' : At S} {o o' : Pick} {h : Up.Tokens.Kept (Value S)} {x : Input S} {k : Graupel.Party}

theorem Matches.member {b f} (m : G.Matches w W i h) (e : Shown w W ⟨r, k, i, b, f⟩) (u : k ∈ W.hon G.R)
    (t : G.Steers w.lots W i (some o)) : ⟨r, k, i, b, 0⟩ = Ground.member h.x (S.eval G.T h.α) k ∧ o = (h.name, h.c) ∧
      w.share W.task k = h.y.2.2 k := by
  obtain ⟨_, e1⟩ := e.2.2
  obtain ⟨_, e2⟩ := m.2.2.2.2.2.1 k u
  cases e1.symm.trans e2
  cases e.1.symm.trans m.2.2.2.1
  exact ⟨by rw [Ground.member, m.2.1], Option.some.inj (t.same m.2.2.2.2.1), share_eq (m.2.2.2.2.2.2.2.2.1 k u)⟩
theorem same_try (e : Shown w W a) (e' : Shown w W a') (u : a'.i = a.i) (t : G.Steers w.lots W a.i (some o))
    (t' : G.Steers w.lots W a.i (some o')) : a'.b = a.b ∧ o' = o :=
  ⟨Option.some.inj ((u ▸ e'.1).symm.trans e.1), Option.some.inj (t'.same t)⟩
theorem Inv.other (z : G.Inv s w) {j} (l : w.Last G.R x j) (u : k ∈ (x.hon G.R).erase j) : ∃ r y v, w.sent x k = some (r, y) ∧
    w.memo x k = some (y - v) ∧ G.Formed w k r (w.share x.batch.task k) v x := by
  obtain ⟨⟨r, y⟩, e⟩ := Option.isSome_iff_exists.1 (l k u)
  obtain ⟨-, -, -, -, v, h1, x, h2, h3⟩ := z.padded.sent _ _ _ _ e
  exact ⟨r, y, v, e, h1, (share_eq h2).symm ▸ h3⟩
theorem Matches.holds (z : G.Inv s w) (m : G.Matches w W i h) :
    ∀ k ∈ h.x.set \ G.R.bad h.y.2.1, s.Holds (h.x.who k) k W.toFixed :=
  fun k u => let ⟨_, e⟩ := m.2.2.2.2.2.1 k (by rwa [m.1, m.2.2.2.2.2.2.2.1] at u); (z.padded.sent _ _ _ _ e).2.2.1
variable (nm : Names) (z : G.Inv s w)
include nm z
theorem kept_tell : G.Kept w s (.tell r i) := by
  rw [Kept, answer]; split
  swap; · exact .pure fun _ => z
  next a W ρ o T =>
  obtain ⟨rfl, rfl, sh, st⟩ := show G.Trying s w r i (.steered ..) from T ▸ z.ran.tries r i
  have hold := z.holds sh
  have low {n} (l : 4 < n) : (s.tries a.run a.i).rank < n := by rw [T]; exact l
  have d := z.due (x := a.onL G.T W ρ o) hold (low (by decide : 4 < 5))
  have none := z.unsent (x := a.onL G.T W ρ o) hold (low (by decide : 4 < 5))
  have box (l : w.Last G.R (a.onL G.T W ρ o) a.party) : G.Full w W a.i ∧ ∃ h, w.t.stage (W.rid G.N, a.i) = .picked h ∧ G.Matches w W a.i h := by
    have f : G.Full w W a.i := fun k u => by
      by_cases t : k = a.party
      · exact t ▸ sh.2.1
      · obtain ⟨_, _, _, -, -, _, _, e, -⟩ := z.other l (mem_erase.2 ⟨t, u⟩); exact e.2.1
    have := z.boxed.staged W a.i ⟨_, d.1⟩ f
    rcases e : w.t.stage (W.rid G.N, a.i) with _ | h | h | h | _ <;> rw [e] at this
    exacts [this.elim, ⟨f, h, rfl, this.1⟩, (z.not_all hold (low (by decide)) this.2).elim,
      (z.not_all hold (low (by decide)) this.2).elim,
      this.elim (fun u => nomatch u.same st) fun u => (z.not_all hold (low (by decide)) u).elim]
  refine (sim_tell z.stored.1 d fun l => ?_).map ?_
  · obtain ⟨-, h, e, m⟩ := box l
    obtain ⟨e1, e2, e0⟩ := m.member sh d.1 st
    refine ⟨h, e, ?_⟩
    have own (j) (u : j ∈ W.hon G.R) : (member h.x (S.eval G.T h.α) j).ctL G.T (h.name, h.c) = a.ctL G.T o := by
      by_cases t : j = a.party
      · rw [t, ← e1, ← e2]; rfl
      obtain ⟨r', y, v, -, -, b', o', h3, h4, h5, -⟩ := z.other l (mem_erase.2 ⟨t, u⟩)
      obtain ⟨e3, e4, -⟩ := m.member h3 u h4
      rw [← e3, ← e4]
      exact (Input.l.inj h5).2.2.2.symm
    rw [told_eq h m fun j u j' u' => (own j u).trans (own j' u').symm, ← e2]
    refine (last_value _ d.1 fun k u => ?_).trans (by rw [← e1, ← e0]; rfl)
    obtain ⟨r', y, v, h1, h2, b', o', h3, h4, -, rfl⟩ := z.other l u
    obtain ⟨e3, e4, e5⟩ := m.member h3 (mem_of_mem_erase u) h4
    exact ⟨r', y, h1, by rw [h2, e3, e4, e2, ← e5]; rfl⟩
  rintro y w' ⟨v, hw⟩ al
  have m := later_put (s := s) (r := a.run) (i := a.i) (y := .told a W ρ o) (by simp [T, Try.rank])
  let V := G.onL a W o (w.share W.task a.party)
  obtain ⟨t, l, rfl⟩ : ∃ t l, w' = { w.send (a.onL G.T W ρ o) a v V with t := t, read := l } := by
    rcases hw with ⟨-, rfl⟩ | ⟨-, _, -, rfl⟩ <;> exact ⟨_, _, rfl⟩
  have g := grow_send (G := G) (u := v) (v := V) m none t l
  have mine : (w.send (a.onL G.T W ρ o) a v V).sent (a.onL G.T W ρ o) a.party = some (a.run, v) := by simp [send_sent]
  have blocks : t.blocks = w.t.blocks := by
    rcases hw with ⟨-, e⟩ | ⟨-, _, -, e⟩ <;> exact congrArg (·.t.blocks) e
  have rank : (a.onL G.T W ρ o).rank ≤ ((s.put a.run a.i (.told a W ρ o)).tries a.run a.i).rank := by rw [put_self]; exact le_rfl
  refine (fun p (b : _ ∧ _) => ⟨al, g.sealed z.sealed z.sealed.apart (fun _ _ _ => .inl) rfl, z.ran.put g ⟨rfl, rfl, g.shows sh, st,
    by simp [mine]⟩ nofun rfl nofun, g.based z.sealed z.based rfl rfl blocks fun _ _ => id,
    g.pad z.padded p fun _ _ _ _ => .inl, b.1, b.2, z.stored⟩) (fun y k => ?_) ?_
  · by_cases e : y = a.onL G.T W ρ o ∧ k = a.party
    · obtain ⟨rfl, rfl⟩ := e
      exact .inr ⟨_, _, mine, List.mem_cons_self, d.1, hold, rank, _, (send_memo ..).trans (if_pos ⟨rfl, rfl⟩), _, z.has hold,
        a.b, o, g.shows sh, st, rfl, rfl⟩
    · exact .inl (send_other (v := V) e)
  rcases hw with ⟨n, e⟩ | ⟨n, h, e, e'⟩
  · cases e
    exact ⟨g.boxed z.boxed rfl rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => id) (fun W' ρ' i' ct u =>
      (all_sent (G := G) (v := V) (y := .l W' ρ' i' ct) u).resolve_right fun u => n u.2)
      (send_low (v := V) (by decide : 5 < 7)), g.drawn z.drawn rfl⟩
  · cases e'
    obtain ⟨f, h', e'', mt⟩ := box n
    cases e.symm.trans e''
    have all := z.all m n hold rank
    exact ⟨z.moves nm g f ⟨_, d.1⟩ rfl rfl rfl ⟨g.fits mt, all⟩ (fun W' ρ' i' ct u =>
      (all_sent (G := G) (v := V) (y := .l W' ρ' i' ct) u).imp id fun u => by cases u.1; exact ⟨rfl, rfl⟩)
      (send_low (v := V) (by decide : 5 < 7)), g.draws z.drawn rfl (mt.holds z) (congrArg (·.2) mt.2.1)
      (z.not_all hold (low (by decide : 4 < 5))) all⟩
end Graupel.Proof.Two.Whole.Wide.Tokens.Ground
