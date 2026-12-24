import MoulinUnaided.Proof.Consistent.Run
import MoulinUnaided.Proof.Many.Goal
/-! # The scheme's last state, read on the core -/
noncomputable section
namespace MoulinUnaided.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Core (Secrets fix_leaves)
variable {g : Table} {Q : Caps} {bad : ℕ → Prop} {α : Type}

/-- Each noted key was noted at the end of a key generation. -/
def Rooted (w : Log (middle g Q)) : Prop := ∀ i n k, w.Noted i n (.key k) → ∃ j l c aux, w.Started j l (.keygen c aux) ∧ w.Noted j l (.key k)
structure Whole (g : Table) (bad : ℕ → Prop) (z : Both Q) : Prop where
  fine : Fine g bad z
  holds : Holds bad (z.mid g)
  zeroed : Zeroed bad z.1.shared.1.1
  rooted : Rooted (down g z.1.log)
theorem whole_run (hQ : Q.names = 1) (p : Prog (Move (scheme Q)) Move.Reply α) : ∀ {z : Both Q}, Whole g bad z →
    ∀ r ∈ (srv g Q ((p.via (toShadow Q)).serve (capped (shadow Q) Q).answer z.1) z.2).support, Whole g bad (r.1.2, r.2) := by
  simp only [serve_via]
  induction p with
  | ret a => intro z W r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact W
  | draw d k ih => intro z W r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b W r hr
  | ask x k ih =>
    intro z W r hr
    obtain ⟨a, b⟩ := match_move hQ W.fine x
    replace hr : r ∈ (srv g Q (_ >>= _) _).support := hr
    rw [srv_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine ih y.1.1 (z := (y.1.2, y.2)) ?_ r hr
    have m := a ▸ (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩
    have F := b y hy
    obtain ⟨zero, log⟩ := fix_leaves g (move_leaves W.holds.1 W.zeroed x) _ m
    refine ⟨F, (keeps W.holds x).2 _ m, zero, fun j l k e => ?_⟩
    change _ = _ ∨ ∃ i n x o notes, _ ∧ down g y.1.2.log = _ ∧ Backed notes (y.1.2.state i) at log
    rcases log with log | ⟨i, n, x, o, notes, hon, log, st⟩
    · change down g y.1.2.log = down g z.1.log at log
      rw [log] at e ⊢; exact W.rooted j l k e
    rcases Many.noted_add.1 (log ▸ e) with e | ⟨-, -, e⟩
    · obtain ⟨j, l, c, aux, u, v⟩ := W.rooted _ _ _ e
      exact ⟨j, l, c, aux, log ▸ Many.started_add.2 (.inl u), log ▸ Many.noted_add.2 (.inl v)⟩
    · obtain ⟨o, s, hs, rfl⟩ := st k e
      obtain ⟨⟨c, ⟨j, l, aux, k', u, v⟩, -⟩, key, -⟩ := (F.sound i (W.holds.1 ▸ hon)).stored o s hs
      cases key.symm.trans (F.log.born _ _ _ _ _ u v).1
      exact ⟨j, l, c, aux, u, v⟩
theorem whole_start (C : Finset ℕ) (s : Pair) : Whole g (start Q C s).1.log.Corrupt (start Q C s) :=
  ⟨fine_start C s, ⟨down_corrupt, ⟨nofun, nofun, nofun⟩, ⟨nofun, nofun, nofun⟩, fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩, nofun,
    fun i n k ⟨_, _, _, h, _⟩ => by
      obtain ⟨_, h, e⟩ := List.mem_map.1 h; obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; cases e⟩
/-- The scheme's run is a picture of the run on the core. -/
theorem joint (hQ : Q.names = 1) (C : Finset ℕ) (s : Pair) (p : Prog (Move (scheme Q)) Move.Reply α) :
    fixed g (p.serve (MoulinUnaided.model Q).answer ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩) =
      (srv g Q ((p.via (toShadow Q)).serve (capped (shadow Q) Q).answer (start Q C s).1) (start Q C s).2).map fun r =>
        (r.1.1, upConfig (start Q C s).1.log.Corrupt (Both.mid g (r.1.2, r.2))) := by
  have W := whole_start (g := g) (Q := Q) C s
  have e : (⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩ : Config (scheme Q)) =
      upConfig (start Q C s).1.log.Corrupt ((start Q C s).mid g) := by
    simp only [upConfig, upLog, Both.mid, start, down, List.map_map, upMachine, Both.joint, Joint.of, Joint.mid, Prep.empty,
      Set.mem_empty_iff_false, if_false]; rfl
  rw [e, run_up p W.holds, ← (match_run hQ p W.fine).1, PMF.map_comp]; rfl
variable {z : Both Q} (W : Whole g bad z)
include W
theorem Whole.corrupt : (upConfig bad (z.mid g)).log.Corrupt = bad := (Middle.agree _).corrupt.trans W.fine.log.corrupt
theorem Whole.agrees : let c := upConfig bad (z.mid g); ¬ Disagree (MoulinUnaided.model Q) c.log c.state fun _ _ => True := by
  intro c
  have a : MoulinUnaided.Agree c.log (down g z.1.log) := Middle.agree _
  have key {i n k} (h : c.log.Noted i n (.key k)) : z.2.1.key = some k :=
    let ⟨_, _, _, _, u, v⟩ := W.rooted i n k (a.noted ▸ h); (W.fine.log.born _ _ _ _ _ u v).1
  rintro (⟨_, k, k', ⟨_, _, _, _, _, h⟩, ⟨_, _, _, _, _, h'⟩, ne⟩ | ⟨o, _, ⟨i, x, hon, st, rfl⟩, h⟩)
  · exact ne (Option.some.inj ((key h).symm.trans (key h')))
  rw [W.corrupt] at hon
  obtain ⟨⟨d, ⟨j, l, aux, k', u, v⟩, line⟩, k, -⟩ := (W.fine.sound i hon).stored o x st
  rcases h with ⟨_, ⟨i', x', hon', st', rfl⟩, ne⟩ | h
  · rw [W.corrupt] at hon'
    obtain ⟨_, -, -, t, N, nm, rc⟩ := (W.holds.2.2.2 i hon).stored o x st
    obtain ⟨_, -, -, t', N', nm', rc'⟩ := (W.holds.2.2.2 i' hon').stored o x' st'
    cases nm.symm.trans nm'
    have e₁ := Option.some.inj (k.symm.trans ((W.fine.sound i' hon').stored o x' st').2.1)
    have e₂ := Option.some.inj (rc.symm.trans rc')
    exact ne (by cases hx : x.hold; cases hx' : x'.hold; simp_all)
  · cases k.symm.trans (W.fine.log.born _ _ _ _ _ u v).1
    exact h ⟨d, ⟨j, l, aux, a.started ▸ u, a.noted ▸ v⟩, a.symm.line ⟨rfl, rfl⟩ line⟩
theorem Whole.wrong {k : Key} : let c := upConfig bad (z.mid g)
    (∃ o d, Stores c.log c.state o ⟨k, d⟩ ∧ k.2 ≠ high (image (g (.expandA k.1)) c.shared.1.2)) ∨
      Misloads c.log c.state c.shared.1.1 (fun _ => c.shared.1.2) → Core.Wrong g z.2 := by
  rintro c (⟨o, d, ⟨i, x, hon, st, e⟩, ne⟩ | ⟨i, sid, x, N, f, hon, ld, nm, dr, ne⟩)
  · rw [W.corrupt] at hon
    exact .inl ⟨k, ((W.fine.sound i hon).stored o x st).2.1.trans (by rw [e]), ne⟩
  rw [W.corrupt] at hon ne
  obtain ⟨S, k, t, -, p, -⟩ := (W.fine.sound i hon).loaded sid x ld
  obtain ⟨f₀, d₀, rfl⟩ := Option.map_eq_some_iff.1 dr
  obtain ⟨t', N', nm', zero⟩ := W.zeroed sid f₀ d₀
  cases nm'.symm.trans nm
  have B := (W.fine.inv.batched sid _ _ S k (t ▸ p.1.1)).stage
  rcases B with ⟨b, -⟩ | ⟨D, dw, a, b⟩
  · exact nomatch b.symm.trans p.1.2.2
  have same := W.fine.inv.place_eq a.1.1 p.1.1.1 a.2.1 p.1.2.1 rfl rfl
  simp only [← t, Place.mk.injEq, List.cons.injEq, In.loaded.injEq, true_and, and_true] at same a b
  obtain ⟨rfl, rfl⟩ := same
  refine .inr ⟨sid, _, _, _, _, _, b p.2, fun e => ne ?_⟩
  have : taskOf z.1.shared.1.1 sid = x.task := taskOf_eq nm'
  simp only [Both.mid, Both.joint, Joint.of, Joint.mid, this, lift, raise_batch, if_true]
  rw [add_right_comm _ (tot _ _ _).batch, add_right_comm _ (tot _ _ _).batch, zero, zero_add, t]
  exact e
end MoulinUnaided.Middle.OnCore
