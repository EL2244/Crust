import Graupel.Proof.TwoWholeWideJoinWave
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Pick Use cells)
export Graupel (Party)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Ground
open Classical Finset Function Graupel.Proof.Games Graupel.Proof.Two.Up
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Ground (mem_cells drawnAt)
variable {E : Engine} {S : Setup E} {C : Caps} {G : Ground C S} {s : Memory S} {w w' : World C S} {r : ℕ} {i : Fin 56}
  {W : Content S} {a a' : At S} {o o' : Pick} {h : Up.Kept (Value S)} {x : Input S} {k : Graupel.Party}

variable (nm : Names) (z : G.Inv s w)
include nm z
theorem kept_close {ls} : G.Kept w s (.close r i ls) := by
  rw [Kept, answer]; split
  swap; · exact .pure fun _ => z
  next a W ρ o l' T L =>
  obtain ⟨rfl, rfl, sh, st, tl⟩ := show G.Trying s w r i (.told ..) from T ▸ z.ran.tries r i
  have hold := z.holds sh
  have low : (s.tries a.run a.i).rank < 6 := by rw [T]; exact (by decide : 5 < 6)
  have d := z.due (x := a.onLock G.T W ρ o ls l') hold low
  have d' := z.due (x := a.onZ G.T W ρ o ls) hold low
  have none := z.unsent (x := a.onLock G.T W ρ o ls l') hold low
  have none' := z.unsent (x := a.onZ G.T W ρ o ls) hold low
  have same (l : w.Last G.R (a.onLock G.T W ρ o ls l') a.party) : w.Last G.R (a.onZ G.T W ρ o ls) a.party := fun k u => by
    obtain ⟨_, _, _, -, -, b', o', _, h1, h2, -, -, -, -, h4⟩ := z.other l u
    obtain ⟨rfl, rfl⟩ := same_try sh h1 rfl st h2
    exact h4
  have box (l : w.Last G.R (a.onZ G.T W ρ o ls) a.party) :
      G.Full w W a.i ∧ ∃ h, (w.t.stage (W.rid G.N, a.i) = .picked h ∨ w.t.stage (W.rid G.N, a.i) = .told h) ∧ G.Matches w W a.i h := by
    have f (k) (u : k ∈ W.hon G.R) : w.content W.toFixed a.i k = some W := by
      by_cases t : k = a.party
      · exact t ▸ sh.2.1
      · obtain ⟨_, _, _, -, -, b', o', _, h1, -⟩ := z.other l (mem_erase.2 ⟨t, u⟩)
        exact h1.2.1
    have := z.boxed.staged W a.i ⟨_, d.1⟩ f
    rcases e : w.t.stage (W.rid G.N, a.i) with _ | h | h | _ <;> rw [e] at this
    exacts [this.elim, ⟨f, h, .inl rfl, this.1⟩, ⟨f, h, .inr rfl, this.1⟩,
      this.elim (fun u => nomatch u.same st) fun u => (z.not_all hold low u).elim]
  refine (sim_close z.stored.1 d d' same fun l => ?_).map ?_
  · obtain ⟨-, h, e, m⟩ := box l
    obtain ⟨e1, e2, e0⟩ := m.member sh d.1 st
    refine ⟨h, e, fun l₁ => ?_, ?_⟩
    · have half (j) (u : j ∈ W.hon G.R) (k) : ((member h.x (S.eval G.T h.α) j).switched G.T (h.name, h.c) l' k).2 =
          (a.switched G.T o l' k).2 := by
        by_cases t : j = a.party
        · rw [t, ← e1, ← e2]; rfl
        obtain ⟨r', y, v, -, -, b', o', _, h3, h4, h5, h6, -⟩ := z.other l₁ (mem_erase.2 ⟨t, u⟩)
        obtain ⟨e3, e4, -⟩ := m.member h3 u h4
        cases L.symm.trans h5
        rw [← e3, ← e4]
        exact (congrFun (Input.lock.inj h6).2.2.2.2.2 k).symm
      rw [(closed_eq h m l').1 fun j u j' u' k => (half j u k).trans (half j' u' k).symm, ← e2]
      refine (last_value _ d.1 fun k u => ?_).trans (by rw [← e1, ← e0]; rfl)
      obtain ⟨r', y, v, h1, h2, b', o', _, h3, h4, h5, -, rfl, -⟩ := z.other l₁ u
      obtain ⟨e3, e4, e5⟩ := m.member h3 (mem_of_mem_erase u) h4
      cases L.symm.trans h5
      exact ⟨r', y, h1, by rw [h2, e3, e4, e2, ← e5]; rfl⟩
    · rw [(closed_eq h m l').2, ← e2]
      refine (last_value _ d'.1 fun k u => ?_).trans (by rw [← e1, ← e0]; rfl)
      obtain ⟨r', y, v, h1, h2, b', o', _, h3, h4, -, -, rfl, -⟩ := z.other l u
      obtain ⟨e3, e4, e5⟩ := m.member h3 (mem_of_mem_erase u) h4
      exact ⟨r', y, h1, by rw [h2, e3, e4, e2, ← e5]; rfl⟩
  rintro y w' ⟨v, v', hw⟩ al
  have m := later_put (s := s) (r := a.run) (i := a.i) (y := .over) (by simp [T, Try.rank])
  let V := G.onLock a W o l' (w.share W.task a.party)
  let V' := G.onZ a W o (w.share W.task a.party)
  set w₁ := w.send (a.onLock G.T W ρ o ls l') a v V
  obtain ⟨t, l, rfl⟩ : ∃ t l, w' = { w₁.send (a.onZ G.T W ρ o ls) a v' V' with t := t, read := l } := by
    rcases hw with ⟨-, rfl⟩ | ⟨-, _, -, rfl⟩ <;> exact ⟨_, _, rfl⟩
  have g := (grow_send (G := G) (u := v) (v := V) m none w.t w.read).trans (grow_send (w := w₁) (u := v') (a := a)
    (x := a.onZ G.T W ρ o ls) (v := V') .refl (by simp [w₁, send_sent, lock_ne_z, none']) t l) rfl
  have mine : (w₁.send (a.onZ G.T W ρ o ls) a v' V').sent (a.onLock G.T W ρ o ls l') a.party = some (a.run, v) := by
    simp [w₁, send_sent, lock_ne_z.symm]
  have mine' : (w₁.send (a.onZ G.T W ρ o ls) a v' V').sent (a.onZ G.T W ρ o ls) a.party = some (a.run, v') := by
    simp [send_sent]
  have blocks : t.blocks = w.t.blocks := by
    rcases hw with ⟨-, e⟩ | ⟨-, _, -, e⟩ <;> exact congrArg (·.t.blocks) e
  have rank : 6 ≤ ((s.put a.run a.i .over).tries a.run a.i).rank := by rw [put_self]; exact le_rfl
  have told (W' ρ' i' ct) (u : ∀ k ∈ (Content.toFixed W').hon G.R, ((w₁.send (a.onZ G.T W ρ o ls) a v' V').sent
      (.l W' ρ' i' ct) k).isSome) : ∀ k ∈ W'.hon G.R, (w.sent (.l W' ρ' i' ct) k).isSome :=
    (all_sent (y := .l W' ρ' i' ct) ((all_sent (y := .l W' ρ' i' ct) u).resolve_right nofun)).resolve_right nofun
  refine (fun p (b : _ ∧ _) => ⟨al, g.sealed z.sealed z.sealed.apart (fun _ _ _ => .inl) rfl, z.ran.put g trivial nofun rfl nofun,
    g.based z.sealed z.based rfl rfl blocks fun _ _ => id, g.pad z.padded p fun _ _ _ _ => .inl, b.1, b.2, z.stored⟩) (fun y k => ?_) ?_
  · by_cases e : y = a.onZ G.T W ρ o ls ∧ k = a.party
    · obtain ⟨rfl, rfl⟩ := e
      exact .inr ⟨_, _, mine', List.mem_cons_self, d'.1, hold, rank, V', by simp [send_memo], _, z.has hold,
        a.b, o, l', g.shows sh, st, L, rfl, rfl, g.some tl⟩
    by_cases e' : y = a.onLock G.T W ρ o ls l' ∧ k = a.party
    · obtain ⟨rfl, rfl⟩ := e'
      exact .inr ⟨_, _, mine, List.mem_cons_of_mem _ List.mem_cons_self, d.1, hold, rank, V, by simp [w₁, send_memo, lock_ne_z.symm],
        _, z.has hold, a.b, o, l', g.shows sh, st, L, rfl, rfl, g.some tl, Option.isSome_iff_exists.2 ⟨_, mine'⟩⟩
    · have p := send_other (w := w₁) (u := v') (v := V') e
      have p' := send_other (w := w) (u := v) (v := V) e'
      exact .inl ⟨p.1.trans p'.1, p.2.trans p'.2⟩
  rcases hw with ⟨n, e⟩ | ⟨n, h, e, e'⟩
  · cases e
    exact ⟨g.boxed z.boxed rfl rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => id) told, g.drawn z.drawn rfl⟩
  · cases e'
    obtain ⟨f, h', e'', mt⟩ := box n
    cases (Up.Stage.live_iff.2 e).symm.trans (Up.Stage.live_iff.2 e'')
    have all := z.all m n hold rank
    clear same
    have apart {u u' : Use} (ne : u ≠ u') (c) (p : c ∈ cells (G.R.at h.y.2.1) h.x u) (c') (p' : c' ∈ cells (G.R.at h.y.2.1) h.x u') : c ≠ c' := by
      obtain ⟨_, -, rfl⟩ := mem_cells p; obtain ⟨_, -, rfl⟩ := mem_cells p'; exact fun e => ne (congrArg (·.2.2) e)
    have one (u) := cells_nodup (M := h.x) u (mt.holds z)
    refine ⟨z.moved nm g f ⟨_, d.1⟩ rfl rfl rfl (.inr all) fun W' ρ' i' ct u => .inl (told _ _ _ _ u), g.draws z.drawn rfl
      (List.nodup_append.2 ⟨one _, List.nodup_append.2 ⟨one _, one _, apart nofun⟩, fun c p c' p' => (List.mem_append.1 p').elim
        (apart (by simp) c p c') (apart (by simp) c p c')⟩) (fun c u => ?_) (z.not_all hold low) all⟩
    simp only [drawnAt, List.mem_append] at u
    rcases u with u | u | u <;> obtain ⟨k, u', rfl⟩ := mem_cells u <;> exact ⟨k, mt.holds z k u', congrArg (·.2) mt.2.1, rfl⟩
end Graupel.Proof.Two.Whole.Wide.Ground
