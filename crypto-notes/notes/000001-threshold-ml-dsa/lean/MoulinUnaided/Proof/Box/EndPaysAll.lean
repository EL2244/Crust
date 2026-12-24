import MoulinUnaided.Proof.Box.EndPays
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.KeepWave
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {s : State G} {m : Sim G} {r c k : ℕ} {j : Party G} {u : Run G} {a : Request G}

theorem Yields.inRun {P : State G → Prop} {f : Run G → X (Option (Msg × State G))} (h : s.runs[r]? = none → P s)
    (h' : ∀ u, s.runs[r]? = some u → Yields (fun o => P (o.elim s (·.2))) (f u)) : Yields (fun o => P o.2) (s.inRun r f) := by
  refine .map ?_
  cases e : s.runs[r]? with
  | none => exact .pure (h e)
  | some u => exact h' u e
theorem Yields.inWave {P : State G → Prop} {f : Run G → Request G → X (Option (Msg × State G))} (h : P s)
    (h' : ∀ u a, s.requests[c]? = some a → s.runs[a.run]? = some u → Yields (fun o => P (o.elim s (·.2))) (f u a)) :
    Yields (fun o => P o.2) (s.inRequest c f) := by
  unfold State.inRequest
  cases e : s.requests[c]? with
  | none => exact .pure h
  | some a => exact .inRun (fun _ => h) fun u => h' u a e

theorem pays_turn (x : Item G) : Yields (fun o => o.2.budget ≤ s.budget) (answer (.turn c x) s) := by
  refine .inWave (P := (·.budget ≤ s.budget)) le_rfl fun u a e _ => ?_
  have put (b : Request G) (run : b.run = a.run) (seat : b.party = a.party) (h : b.attempts.left ≤ a.attempts.left) :
      (s.request c b).budget ≤ s.budget := pays_wave (k := 0) e run seat h fun _ => rfl
  unfold State.turn
  dsimp only
  split
  · next hs =>
    refine .any fun picks => .pure ?_
    split_ifs
    · exact put _ rfl rfl (Nat.zero_le _)
    · exact put _ rfl rfl (hs ▸ somes_le fun i => Option.isSome_of_isSome_bind)
  · next hs => exact .pure (put _ rfl rfl (hs ▸ somes_le fun i => by rw [Option.isSome_map]; exact id))
  · exact .pure (put _ rfl rfl (Nat.zero_le _))
  · exact .pure le_rfl
theorem pays_unpad : Yields (fun o => o.2.budget ≤ s.budget) (answer (.unpad c) s) := by
  refine .inWave (P := (·.budget ≤ s.budget)) le_rfl fun u a e _ => .pure ?_
  unfold State.unpad
  split
  any_goals split_ifs
  any_goals exact le_rfl
  all_goals exact pays_wave (k := 0) e rfl rfl le_rfl fun _ => rfl
theorem pays_aim (e : m.s.requests[c]? = some a) : Yields (·.s.budget ≤ m.s.budget) (m.aim u c a) := by
  unfold Sim.aim
  dsimp only
  split
  any_goals exact .map (.all fun _ => pays_wave (k := 0) e rfl rfl le_rfl fun _ => rfl)
  exact .pure le_rfl
theorem pays_before (ok) (x : Item G) : Yields (fun m' => m'.s.budget ≤ m.s.budget ∧
    m'.s.lawCost (.net r j x) = m.s.lawCost (.net r j x) ∧ m'.s.checkCost (.net r j x) = m.s.checkCost (.net r j x))
    (m.before ok r j x) := by
  unfold Sim.before
  cases m.s.runs[r]? with
  | none => exact .pure ⟨le_rfl, rfl, rfl⟩
  | some u =>
    simp only [Option.elim]
    split
    · split
      · exact .pure ⟨le_rfl, rfl, rfl⟩
      · exact .pure ⟨le_rfl, rfl, rfl⟩
      · next hs =>
        refine .ite (fun _ => .pure ⟨le_rfl, rfl, rfl⟩) fun _ => .map (.all fun ν =>
          ⟨pays_put (k := 0) (fun _ => by rw [hs]; rfl) fun _ => rfl, rfl, ?_⟩)
        simp only [State.checkCost, State.put_member, hs]
        rfl
      · exact .pure ⟨le_rfl, rfl, rfl⟩
    · exact .pure ⟨le_rfl, rfl, rfl⟩

theorem pays_judged (w : ∀ a ∈ m.s.requests, a.run < m.s.runs.length) (ok) (x : Call G) :
    Yields (fun r => r.2.s.budget + (m.s.lawCost x + m.s.checkCost x) ≤ m.s.budget) (Sim.judged ok x m) := by
  cases x <;> simp only [Sim.judged]
  · exact .play (.map (.all fun _ => le_rfl))
  · exact .play (.ite (fun _ => .map (.all fun _ => le_rfl)) fun _ => .pure le_rfl)
  · unfold Sim.make; split
    · next hc =>
      refine .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ => .pure ?_
      simp only [State.canKeygen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at hc
      obtain ⟨-, -, -, -, ⟨hc, -⟩, -⟩ := hc
      exact pays_new (k := 2) (first := fun _ => ⟨0, fun _ => none, 0⟩) w
        (by dsimp only [State.keep]; omega) fun j => by split_ifs <;> simp [Stage.left]
    · exact .pure le_rfl
  · unfold Sim.batch; split
    · next hc =>
      refine .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ => .pure ?_
      simp only [State.canBatch, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at hc
      obtain ⟨-, -, -, -, ⟨hc, -⟩, -⟩ := hc
      exact pays_new (k := 2) (first := fun _ => ⟨0, fun _ => none, 0⟩) w
        (by omega) fun j => by split_ifs <;> simp [Stage.left]
    · exact .pure le_rfl
  · unfold Sim.reshare; split
    · next hc =>
      refine .any fun _ => .any fun _ => .any fun _ => .pure ?_
      simp only [State.canReshare, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at hc
      obtain ⟨-, -, -, -, ⟨hc, -⟩, -⟩ := hc
      exact pays_new (k := 3) (first := fun _ => ⟨0, fun _ => none, 0⟩) w
        (by dsimp only [State.keep]; omega) fun j => by split_ifs <;> simp [Stage.left]
    · exact .pure le_rfl
  · next r j x =>
    refine (pays_before ok x).bind fun m' ⟨h, h1, h2⟩ => .play (.inRun (P := (·.budget + _ ≤ _)) (fun e => ?_) fun u e =>
      (pays_step e x).mono fun o y => ?_)
    · have n : ¬ m'.s.Leads r j := fun ⟨_, y, _⟩ => by rw [e] at y; cases y
      rw [← h1, ← h2]
      cases x <;> simpa [State.lawCost, State.checkCost, n] using h
    · rw [← h1, ← h2]; exact y.trans h
  · exact .play (.inRun (P := (·.budget ≤ _)) (fun _ => le_rfl) fun u _ => pays_follow _)
  · next c x =>
    show Yields _ (Sim.judged ok (.turn c x) m)
    rcases judged_turn (m := m) (c := c) (ok := ok) x with ⟨u, a, ts, y, e, t, rfl, j⟩ | ⟨n, j⟩ <;> rw [j]
    · obtain ⟨e1, e2, e3⟩ := led_iff.1 e
      refine .map (.all fun _ => pays_wave e1 rfl rfl ?_ fun n => absurd ⟨u, e2, e3⟩ n)
      simp only [State.lawCost, State.checkCost, e, t, Option.elim, Attempts.left, zero_add, add_zero, le_refl]
    · have z : m.s.lawCost (.turn c x) = 0 := by
        cases x <;> simp only [State.lawCost]
        cases e : m.s.led c with
        | none => rfl
        | some v =>
          simp only [Option.elim]
          split
          · next t => exact absurd rfl (n v.1 v.2 _ _ e t)
          · rfl
      rw [z]
      exact .play (pays_turn x)
  · split
    · next e =>
      exact .ite (fun _ => (pays_aim (led_iff.1 e).1).bind fun m' h => .play (pays_unpad.mono fun _ y => y.trans h))
        fun _ => .pure le_rfl
    · exact .play pays_unpad
  · exact .play (.pure le_rfl)

theorem pays : Pays := fun G O D _ F x r hr => by
  rw [fixed_both, PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  rw [add_assoc]
  exact (pays_judged (fun a ha => let ⟨_, _, e⟩ := F.started a ha; (List.getElem?_eq_some_iff.1 e).1) _ x).onBox O _ r hr
end MoulinUnaided.Box
