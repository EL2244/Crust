import Graupel.Turns.Whole.Proof.JoinWave
/-! Graupel with tokens, from ideal pads to stored shares: the lock keeps the invariant. -/
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Ground
open Classical Finset Function Graupel.Proof.Games Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
variable {E : Engine} {S : Setup E} {C : Caps} {G : Ground C S} {s : Memory S} {w w' : World C S} {r : ℕ} {i : Fin 56}
  {W : Content S} {a a' : At S} {o o' : Pick} {h : Up.Tokens.Kept (Value S)} {x : Input S} {k : Graupel.Party}

variable (nm : Names) (z : G.Inv s w)
include nm z
theorem kept_close {ls} : G.Kept w s (.close r i ls) := by
  rw [Kept, answer]; split
  swap; · exact .pure fun _ => z
  next a W ρ o l' T L =>
  obtain ⟨rfl, rfl, sh, st, tl⟩ := show G.Trying s w r i (.told ..) from T ▸ z.ran.tries r i
  have hold := z.holds sh
  have low {n} (l : 5 < n) : (s.tries a.run a.i).rank < n := by rw [T]; exact l
  have d := z.due (x := a.onLock G.T W ρ o ls l') hold (low (by decide : 5 < 6))
  have none := z.unsent (x := a.onLock G.T W ρ o ls l') hold (low (by decide : 5 < 6))
  have box (l : w.Last G.R (a.onLock G.T W ρ o ls l') a.party) :
      G.Full w W a.i ∧ ∃ h, w.t.stage (W.rid G.N, a.i) = .told h ∧ G.Matches w W a.i h := by
    have f (k) (u : k ∈ W.hon G.R) : w.content W.toFixed a.i k = some W ∧ (w.sent (a.onL G.T W ρ o) k).isSome := by
      by_cases t : k = a.party
      · exact t ▸ ⟨sh.2.1, tl⟩
      · obtain ⟨_, _, _, -, -, b', o', _, h1, h2, -, h3, -, h4⟩ := z.other l (mem_erase.2 ⟨t, u⟩)
        obtain ⟨rfl, rfl⟩ := same_try sh h1 rfl st h2
        exact ⟨h1.2.1, by rw [At.onL, (Input.lock.inj h3).2.2.2.2.1]; exact h4⟩
    have := z.boxed.staged W a.i ⟨_, d.1⟩ fun k u => (f k u).1
    rcases e : w.t.stage (W.rid G.N, a.i) with _ | h | h | h | _ <;> rw [e] at this
    exacts [this.elim, (this.2 _ _ fun k u => (f k u).2).elim, ⟨fun k u => (f k u).1, h, rfl, this.1⟩,
      (z.not_all hold (low (by decide)) this.2).elim,
      this.elim (fun u => nomatch u.same st) fun u => (z.not_all hold (low (by decide)) u).elim]
  refine (sim_close z.stored.1 d fun l => ?_).map ?_
  · obtain ⟨-, h, e, m⟩ := box l
    obtain ⟨e1, e2, e0⟩ := m.member sh d.1 st
    refine ⟨h, e, ?_⟩
    have half (j) (u : j ∈ W.hon G.R) (k) : ((member h.x (S.eval G.T h.α) j).switched G.T (h.name, h.c) l' k).2 =
        (a.switched G.T o l' k).2 := by
      by_cases t : j = a.party
      · rw [t, ← e1, ← e2]; rfl
      obtain ⟨r', y, v, -, -, b', o', _, h3, h4, h5, h6, -⟩ := z.other l (mem_erase.2 ⟨t, u⟩)
      obtain ⟨e3, e4, -⟩ := m.member h3 u h4
      cases L.symm.trans h5
      rw [← e3, ← e4]
      exact (congrFun (Input.lock.inj h6).2.2.2.2.2 k).symm
    rw [closed_eq h m l' fun j u j' u' k => (half j u k).trans (half j' u' k).symm, ← e2]
    refine (last_value _ d.1 fun k u => ?_).trans (by rw [← e1, ← e0]; rfl)
    obtain ⟨r', y, v, h1, h2, b', o', _, h3, h4, h5, -, rfl, -⟩ := z.other l u
    obtain ⟨e3, e4, e5⟩ := m.member h3 (mem_of_mem_erase u) h4
    cases L.symm.trans h5
    exact ⟨r', y, h1, by rw [h2, e3, e4, e2, ← e5]; rfl⟩
  rintro y w' ⟨v, hw⟩ al
  have m := later_put (s := s) (r := a.run) (i := a.i) (y := .locked a W ρ o ls) (by simp [T, Try.rank])
  let V := G.onLock a W o l' (w.share W.task a.party)
  obtain ⟨t, l, rfl⟩ : ∃ t l, w' = { w.send (a.onLock G.T W ρ o ls l') a v V with t := t, read := l } := by
    rcases hw with ⟨-, rfl⟩ | ⟨-, _, -, rfl⟩ <;> exact ⟨_, _, rfl⟩
  have g := grow_send (G := G) (u := v) (v := V) m none t l
  have mine : (w.send (a.onLock G.T W ρ o ls l') a v V).sent (a.onLock G.T W ρ o ls l') a.party = some (a.run, v) := by
    simp [send_sent]
  have blocks : t.blocks = w.t.blocks := by
    rcases hw with ⟨-, e⟩ | ⟨-, _, -, e⟩ <;> exact congrArg (·.t.blocks) e
  have rank : 6 ≤ ((s.put a.run a.i (.locked a W ρ o ls)).tries a.run a.i).rank := by rw [put_self]; exact le_rfl
  have told (W' ρ' i' ct) (u : ∀ k ∈ (Content.toFixed W').hon G.R, ((w.send (a.onLock G.T W ρ o ls l') a v V).sent
      (.l W' ρ' i' ct) k).isSome) : ∀ k ∈ W'.hon G.R, (w.sent (.l W' ρ' i' ct) k).isSome :=
    (all_sent (y := .l W' ρ' i' ct) u).resolve_right nofun
  refine (fun p (b : _ ∧ _) => ⟨al, g.sealed z.sealed z.sealed.apart (fun _ _ _ => .inl) rfl,
    z.ran.put g ⟨rfl, rfl, g.shows sh, st, g.some tl⟩ nofun rfl nofun,
    g.based z.sealed z.based rfl rfl blocks fun _ _ => id, g.pad z.padded p fun _ _ _ _ => .inl, b.1, b.2, z.stored⟩) (fun y k => ?_) ?_
  · by_cases e : y = a.onLock G.T W ρ o ls l' ∧ k = a.party
    · obtain ⟨rfl, rfl⟩ := e
      exact .inr ⟨_, _, mine, List.mem_cons_self, d.1, hold, rank, V, (send_memo ..).trans (if_pos ⟨rfl, rfl⟩),
        _, z.has hold, a.b, o, l', g.shows sh, st, L, rfl, rfl, g.some tl⟩
    · exact .inl (send_other (v := V) e)
  rcases hw with ⟨n, e⟩ | ⟨n, h, e, e'⟩
  · cases e
    exact ⟨g.boxed z.boxed rfl rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => id) told (send_low (v := V) (by decide : 6 < 7)),
      g.drawn z.drawn rfl⟩
  · cases e'
    obtain ⟨f, h', e'', mt⟩ := box n
    cases e.symm.trans e''
    have all := z.all m n hold rank
    exact ⟨z.moves nm g f ⟨_, d.1⟩ rfl rfl rfl ⟨g.fits mt, all⟩ (fun W' ρ' i' ct u => .inl (told _ _ _ _ u))
      (send_low (v := V) (by decide : 6 < 7)), g.draws z.drawn rfl (mt.holds z) (congrArg (·.2) mt.2.1)
      (z.not_all hold (low (by decide : 5 < 6))) all⟩
end Graupel.Proof.Two.Whole.Wide.Tokens.Ground
