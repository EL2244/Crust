import Moulin.Proof.Signer.U.GEndQuiet
open MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.FirmUp.End
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Box.KeepWave
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {t : Trio G}

theorem keeps_same {D : Duo G} (F : D.Facts O) {m' : Sim G} (hr : m'.s.runs = D.1.s.runs) (hw : m'.s.requests = D.1.s.requests)
    (hn : m'.notes = D.1.notes) : Keeps D.1 m' fun _ => False :=
  Keeps.of_moves F (Moves.same hr hw) fun _ _ _ _ _ => by rw [hn]; exact ⟨rfl, fun _ _ => rfl⟩

theorem make_step (F : t.1.Facts O) (I : Inv t) (N : MoulinUnaided.Box.Named G) :
    ∀ r ∈ (fixed O (lifted (x := .keygen N) t (t.1.1.make N))).support, Inv r.2 := by
  refine step_of (f := fun _ => False) I (.keygen N) ?_ ?_
  · unfold Sim.make; split
    · exact .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ => .pure
        ⟨Keeps.of_moves F (Moves.start (u := .keygen _ _ _) rfl rfl) fun _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ _ _ e => e.elim⟩
    · exact .pure ⟨keeps_same F rfl rfl rfl, fun _ _ _ _ e => e.elim⟩
  · unfold Sim.make; split
    · exact Hush.tells (Hush.bind (Hush.key _) fun _ => Hush.bind (Hush.moveIn _ _ _) fun _ =>
        Hush.bind (Hush.step _ Box.Step.publish _ fun _ h => nomatch h) fun _ => Hush.bind (Tells.boxed _) fun _ => Hush.bind (Tells.draw _) fun _ =>
          Tells.pure _)
    · exact Tells.pure _

theorem hand_step (F : t.1.Facts O) (I : Inv t) (P : Finset (Party G)) (key : StoredShare) (N : MoulinUnaided.Box.Named G) :
    ∀ r ∈ (fixed O (lifted (x := .reshare P key N) t (t.1.1.reshare P key N))).support, Inv r.2 := by
  refine step_of (f := fun _ => False) I (.reshare P key N) ?_ ?_
  · unfold Sim.reshare; split
    · exact .any fun _ => .any fun _ => .any fun _ => .pure
        ⟨Keeps.of_moves F (Moves.start (u := .reshare _ _ _ _) rfl rfl) fun _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩,
          fun _ _ _ _ e => e.elim⟩
    · exact .pure ⟨keeps_same F rfl rfl rfl, fun _ _ _ _ e => e.elim⟩
  · unfold Sim.reshare; split
    · exact Hush.tells (Hush.bind (Hush.moveIn _ _ _) fun _ => Hush.bind (Tells.draw _) fun _ =>
        Hush.bind (Tells.draw _) fun _ => Tells.pure _)
    · exact Tells.pure _

theorem batch_step (F : t.1.Facts O) (I : Inv t) (P : Finset (Party G)) (key : StoredShare) (nb : ℕ) (x : Script G) :
    ∀ r ∈ (fixed O (lifted (x := .batch P key nb x) t (t.1.1.batch P key nb x))).support, Inv r.2 := by
  have old (c u) {a : Request G} (h : t.1.1.s.led c = some (u, a)) : a.run ≠ t.1.1.s.runs.length := by
    obtain ⟨_, hr, _⟩ := led_iff.1 h
    exact (List.getElem?_eq_some_iff.1 hr).1.ne
  refine step_of (f := fun _ => False) I (.batch P key nb x) ?_ ?_
  · unfold Sim.batch; split
    · exact .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ => .pure
        ⟨Keeps.of_moves F (Moves.start (u := .batch _ _) rfl rfl) fun c u a i h => by
          refine ⟨?_, fun _ _ => ?_⟩ <;> simp only [update_of_ne (old c u h)], fun _ _ _ _ e => e.elim⟩
    · exact .pure ⟨keeps_same F rfl rfl rfl, fun _ _ _ _ e => e.elim⟩
  · unfold Sim.batch; split
    · refine Hush.tells (Hush.bind (Hush.each fun b => ?_) fun _ => Hush.bind (Tells.boxed _) fun _ =>
        Hush.bind (Tells.draw _) fun _ => Hush.bind (Tells.draw _) fun _ => Hush.bind (Tells.draw _) fun _ => Tells.pure _)
      exact Tells.ite (fun _ => Hush.quiet _ _ _ fun u e w l => by cases e; exact l) fun _ => Tells.pure _
    · exact Tells.pure _

theorem before_keeps (ok : ℕ → Auth Fp → Prop) (m : Sim G) (r : ℕ) (j : Party G) (x : Item G) :
    Yields (fun m' => m'.s.runs = m.s.runs ∧ m'.s.requests = m.s.requests ∧ m'.notes = m.notes) (m.before ok r j x) ∧
      Hush (m.before ok r j x) := by
  unfold Sim.before
  cases m.s.runs[r]? with
  | none => exact ⟨.pure ⟨rfl, rfl, rfl⟩, Tells.pure _⟩
  | some u =>
    simp only [Option.elim]
    split
    · split
      · exact ⟨.pure ⟨rfl, rfl, rfl⟩, Tells.pure _⟩
      · exact ⟨.pure ⟨rfl, rfl, rfl⟩, Tells.pure _⟩
      · refine ⟨.ite (fun _ => .pure ⟨rfl, rfl, rfl⟩) fun _ => .map (.all fun _ => ⟨rfl, rfl, rfl⟩), ?_⟩
        exact Tells.ite (fun _ => Tells.pure _) fun _ => Hush.map (Tells.draw _)
      · exact ⟨.pure ⟨rfl, rfl, rfl⟩, Tells.pure _⟩
    · exact ⟨.pure ⟨rfl, rfl, rfl⟩, Tells.pure _⟩

theorem net_step (F : t.1.Facts O) (I : Inv t) (r : ℕ) (j : Party G) (x : Item G) :
    ∀ z ∈ (fixed O (lifted t (Sim.judged t.1.Valid (.net r j x) t.1.1))).support, Inv z.2 := by
  obtain ⟨hy, hh⟩ := before_keeps t.1.Valid t.1.1 r j x
  refine step_of (f := fun _ => False) I (.net r j x) ?_ ?_
  · refine hy.bind fun m' ⟨hr, hw, hn⟩ => Yields.play ((answer_moves _ m'.s).mono fun o h => ⟨?_, fun _ _ _ _ e => e.elim⟩)
    refine Keeps.of_moves F (((Moves.same hr hw).trans (h.weaken fun _ e => e))) fun _ _ _ _ _ => ?_
    show (m'.notes _ _).tie = _ ∧ _
    rw [hn]; exact ⟨rfl, fun _ _ => rfl⟩
  · exact Hush.tells (Hush.bind hh fun _ => Tells.map (Tells.boxed _))
end Moulin.Proof.FirmUp.End
