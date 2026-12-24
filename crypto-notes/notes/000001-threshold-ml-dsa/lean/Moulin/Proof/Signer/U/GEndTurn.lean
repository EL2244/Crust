import Moulin.Proof.Signer.U.GEndCover
noncomputable section
namespace Moulin.Proof.FirmUp.End
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Box.KeepWave
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {t : Trio G}

theorem Yields.both {α Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Yields P p) (h' : Yields P' p) :
    Yields (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem turn_two {s : State G} {c : ℕ} {u : Run G} {a : Request G} (hl : s.led c = some (u, a)) (y : Tn → Fin 256 → Moulin.F) :
    Yields (fun o : Option Msg × State G => o = (none, s) ∨ ∃ ts, a.attempts = .two ts ∧ o.1.isSome ∧ ∃ b,
      o.2.requests[c]? = some b ∧ b.W = y ∧ ∀ i, b.attempts.Late i → (ts i).isSome) (answer (.turn c (.two y)) s) := by
  obtain ⟨hw, hr, -⟩ := led_iff.1 hl
  have hc := (List.getElem?_eq_some_iff.1 hw).1
  simp only [answer, State.inRequest, hw, State.inRun, hr, Option.elim, State.tried]
  refine Yields.map ?_
  unfold State.turn
  dsimp only
  cases ht : a.attempts with
  | two ts =>
    refine .any fun picks => .pure ?_
    refine .inr ⟨ts, rfl, ?_⟩
    split_ifs
    · refine ⟨rfl, _, by simp only [State.request, List.getElem?_set_self hc]; rfl, by rfl, fun i e => by simp [Attempts.Late] at e⟩
    · refine ⟨rfl, _, by simp only [State.padded, State.request, List.getElem?_set_self hc]; rfl, by rfl, fun i e => ?_⟩
      simp only [Attempts.Late] at e
      exact Option.isSome_of_isSome_bind e
  | three x => exact .pure (.inl rfl)
  | four x => exact .pure (.inl rfl)
  | done => exact .pure (.inl rfl)

theorem turn_two_step (F : t.1.Facts O) (I : Inv t) (c : ℕ) (y : Tn → Fin 256 → Moulin.F) :
    ∀ r ∈ (fixed O (lifted (x := .turn c (.two y)) t (t.1.1.play (.turn c (.two y))))).support, Inv r.2 := by
  set m := t.1.1
  refine step_of (f := Fresh (G := G) (.turn c (.two y))) I _ (Yields.play ?_) (Tells.map (Tells.boxed _))
  by_cases hl : ∃ u a, m.s.led c = some (u, a)
  · obtain ⟨u0, a0, hl⟩ := hl
    obtain ⟨P, key, rfl, W⟩ := waved_of F hl
    refine (Yields.both (answer_moves (.turn c (.two y)) m.s) (turn_two hl y)).mono fun o ⟨hm, h2⟩ => ?_
    have K : Keeps m { m with s := o.2 } (Fresh (G := G) (.turn c (.two y))) :=
      Keeps.of_moves F hm fun _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩
    refine ⟨K, fun c' u a' i hf h hL => ?_⟩
    cases hf
    rcases K.new c u a' h with ⟨a1, h1⟩ | n
    · rw [hl] at h1; cases h1
      rcases h2 with rfl | ⟨ts, ht, hs, b, hb, hW, hL'⟩
      · rw [hl] at h; cases h; exact I.late c _ _ i hl hL
      · obtain ⟨hw', -, -⟩ := led_iff.1 h
        rw [hw'] at hb; cases hb
        obtain ⟨-, -, -, -, e1, e2, -, -⟩ := K.led c _ a0 hl
        obtain ⟨a2, h2', r2, -, A2, mu2, m2, -, -⟩ := K.led c _ a0 hl
        rw [h] at h2'; cases h2'
        obtain ⟨pt, hpt⟩ : ∃ pt, ts i = some pt := Option.isSome_iff_exists.1 (hL' i hL)
        obtain ⟨msg, hmsg⟩ := Option.isSome_iff_exists.1 hs
        refine ⟨⟨c, i, (Run.batch P key).of, (Run.batch P key).row, a0.A, a0.mu, a0.m,
          wTilde (Run.batch P key).row a0.A pt.rows.test.tie (y i), false⟩, ?_, rfl, rfl, rfl, rfl, A2.symm, mu2.symm,
          m2.symm, ?_⟩
        · show _ ∈ adds (.turn c (.two y)) o.1 m.s o.2 t.2.1
          rw [hmsg, adds_two hl ht]
          exact List.mem_append_right _ (mem_taken hpt)
        · show wTilde _ a0.A pt.rows.test.tie (y i) = wTilde _ a'.A (m.notes a'.run i).tie (a'.W i)
          rw [hW, A2, r2]
          exact congrArg (wTilde _ _ · _) (((W.two ts ht).2.2 i).2 pt hpt).1.symm
    · exact (n i hL).elim
  · push Not at hl
    refine (answer_moves (.turn c (.two y)) m.s).mono fun o hm => ?_
    have K : Keeps m { m with s := o.2 } (Fresh (G := G) (.turn c (.two y))) :=
      Keeps.of_moves F hm fun _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩
    refine ⟨K, fun c' u a' i hf h hL => ?_⟩
    cases hf
    rcases K.new c u a' h with ⟨a1, h1⟩ | n
    · exact (hl u a1 h1).elim
    · exact (n i hL).elim

theorem turn_step (F : t.1.Facts O) (I : Inv t) (c : ℕ) (x : Item G) :
    ∀ r ∈ (fixed O (lifted (x := .turn c x) t (Sim.judged t.1.Valid (.turn c x) t.1.1))).support, Inv r.2 := by
  rcases judged_turn (m := t.1.1) (c := c) (ok := t.1.Valid) x with ⟨u, a, ts, y, e, ht, rfl, j⟩ | ⟨n, j⟩ <;> rw [j]
  · exact cover_step F I e ht
  · by_cases hx : ∃ y, x = .two y
    · obtain ⟨y, rfl⟩ := hx; exact turn_two_step F I c y
    · refine play_step F I (.turn c x) fun c' h => hx ?_
      cases x <;> first | exact (h.elim) | exact ⟨_, rfl⟩
end Moulin.Proof.FirmUp.End
