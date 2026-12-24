import MoulinTables.Proof.Engine.Layer.Three.Counts
import MoulinTables.Proof.Engine.Layer.Tallies
import MoulinTables.Proof.Engine.Opened.StepCounts

/-! # The calls of the game on layer keys -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Opened Layer Common.Prog
open _root_.MoulinTables.Run.Frame Layers
open Local (leaves_bind leaves_true leaves_seq leaves_map leaves_map' leaves_ite)
namespace Keyed
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (N : ℕ)

/-- The weight of a call that `o` marks. -/
def marked (o : V.Call → Bool) : Low L → ℕ | .inl (.inl (.inl c)) => (o c).toNat | _ => 0
variable {o : V.Call → Bool}
theorem top_spent {c : Specified.Top V.S V.P} {m} (h : (o (.inl (.inr c))).toNat ≤ m) :
    (L.lift (V.top c)).Spent (fun q => marked (L := L) o (.inl (.inl q))) m := lift_spent (Spend.call h)
theorem sent_spent (m k j chals A y l) : (L.send m k j chals A y l).Spent (marked o) 0 := by
  refine Spend.zero (Spend.each (a := 0) fun i => ?_) fun _ => Spend.zero (covers_spent (fun _ => rfl) ..) fun _ => trivial
  cases k i
  exacts [trivial, Spend.map (port_spent (Spend.call le_rfl))]
theorem play_calls {c : Move L → Bool} {n : ℕ} (t : ℕ) {P : KeyShown → L.Player (Bytes × Sig)} (h : ∀ w, (P w).Calls c n)
    (store : ∀ k l v y, o (.inl (.inr (.run (.store k l v y)))) = false) (result : ∀ j n, o (.inl (.inr (.run (.result j n)))) = false)
    (draw : ∀ j, o (.inl (.inr (.draw j (V.beside j)))) → c (.inr ⟨.draw j, trivial⟩))
    (start : ∀ j x, o (.inl (.inr (.run (.start j x ())))) → c (.inr ⟨.start j x, trivial⟩))
    (pass : ∀ (z : V.Post) e, o z.call → c (.inr ⟨.engine (.inl z), e⟩)) (reads : ∀ j a x, (o (.inl (.inr (.stream j a x)))).toNat ≤ t) :
    (L.play N P).Calls o (n + t * p.N ^ 2) := by
  refine Spend.calls (Spend.aside _ (Spend.aside _ (Spend.aside _ (Spend.of_le (w := marked o) (by rintro (((_ | _) | _) | _) <;> exact le_rfl) ?_))))
  refine Spend.zero (Spend.sample _ _) fun key => Spend.zero (Spend.sample _ _) fun w => Spend.last
    (Spend.mono (spent_stock (fun s : F.Home × L.Rings => t * p.N * unread s.2) ?_ (.of_calls (h w)) _) ?_) fun r => last_spent key (fun _ => rfl) r.1 _
  rotate_left
  · rw [pow_two, ← mul_assoc]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (unread_le _)) _
  have plain (x : F.Turn C C' L.Post) (hx : Plain x) (e : L.Allows x) (s) : (Frame.turn N L.ports key 0 x s).Spent (marked o) (c (.inr ⟨x, e⟩)).toNat := by
    refine turn_spent _ _ _ (fun _ => rfl) x hx s (fun _ _ _ => top_spent (by rw [store]; rfl)) (fun _ _ => top_spent (by rw [result]; rfl)) ?_ ?_ ?_
    · rintro j rfl; exact top_spent (Bool.toNat_le_toNat (draw j))
    · rintro j y rfl; exact top_spent (Bool.toNat_le_toNat (start j y))
    · rintro (z | z) rfl
      exacts [lift_spent (Spend.call (Bool.toNat_le_toNat (pass z e))), Spend.call (Nat.zero_le _)]
  rintro (z | ⟨x, hx⟩) ⟨s, k⟩ m γ f hf
  · refine stays (fun s : F.Home × L.Rings => t * p.N * unread s.2) hf ?_ ?_
    exacts [Spend.map (Spend.call (Nat.zero_le _)), leaves_map _ fun _ => le_rfl]
  cases x with
  | fix | read => exact hx.elim
  | draw j =>
    simp only [Layers.turn]
    rw [LawfulMonad.bind_assoc, add_assoc]
    refine Spend.bind (plain _ (by trivial) hx s) (fun g => ?_) le_rfl
    split_ifs with d
    · rw [LawfulMonad.bind_assoc]
      refine Spend.bind (a := p.N * t) (b := m + t * p.N * (unread k - 1)) (Spend.each fun _ => port_spent (top_spent (reads ..))) (fun r => ?_) ?_
      · have := hf (g.1, g.2, update k j (some r))
        rwa [Nat.eq_sub_of_add_eq (unread_update d.2 _)] at this
      · obtain ⟨u, e⟩ : ∃ u, unread k = u + 1 := ⟨_, (unread_update d.2 fun _ => none).symm⟩
        rw [e, Nat.add_sub_cancel]; ring_nf; rfl
    · exact hf _
  | commit j a =>
    refine stays (fun s : F.Home × L.Rings => t * p.N * unread s.2) hf (Spend.mono (a := 0) ?_ (Nat.zero_le _)) ?_ <;> simp only [Layers.turn]
    · exact Spend.ite (Spend.zero (Spend.sample _ _) fun _ => Spend.zero (port_spent (Spend.call le_rfl)) fun _ =>
        Spend.zero (port_spent (Spend.call le_rfl)) fun _ => Spend.zero (sent_spent ..) fun _ => trivial) trivial
    · exact leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => le_rfl) le_rfl
  | late x =>
    refine stays (fun s : F.Home × L.Rings => t * p.N * unread s.2) hf (Spend.mono (a := 0) ?_ (Nat.zero_le _)) ?_ <;> simp only [Layers.turn]
    · refine Spend.ite (Spend.zero (booking_spent key (fun _ => rfl) x s) fun r => ?_) trivial
      split
      exacts [Spend.map (sent_spent ..), trivial]
    · refine leaves_ite (leaves_seq _ fun r => ?_) le_rfl
      split
      exacts [leaves_map _ fun _ => le_rfl, le_rfl]
  | _ =>
    refine stays (fun s : F.Home × L.Rings => t * p.N * unread s.2) hf ?_ ?_
    exacts [Spend.map (plain _ (by trivial) hx s), leaves_map _ fun _ => le_rfl]
end Keyed
open Keyed

/-- **The counts of the game.** -/
theorem tallies : Tallies := fun p F C C' V L N P c q h => by
  have z (n : ℕ) : n + 0 * p.N ^ 2 ≤ n := by simp
  have y : c.steps + 1 * p.N ^ 2 ≤ c.steps + p.N ^ 2 := by simp
  refine ⟨⟨⟨(play_calls N 0 (fun w => Calls.none _ 0) ?_ ?_ ?_ ?_ ?_ ?_).mono (z _), (play_calls N 1 (fun w => (h w).steps) ?_ ?_ ?_ ?_ ?_ ?_).mono y,
    (play_calls N 1 (fun w => (h w).steps) ?_ ?_ ?_ ?_ ?_ ?_).mono y, (play_calls N 1 (fun w => (h w).steps) ?_ ?_ ?_ ?_ ?_ ?_).mono y,
    Step.few_of_calls (o := fun | .inl (.inr (.run (.start ..))) => true | _ => false) ?_ ((play_calls N 1 (fun w => (h w).steps) ?_ ?_ ?_ ?_ ?_ ?_).mono y)⟩,
    (play_calls N 0 (fun w => (h w).raw) ?_ ?_ ?_ ?_ ?_ ?_).mono (z _), (play_calls N 1 (fun w => (h w).steps) ?_ ?_ ?_ ?_ ?_ ?_).mono y⟩,
    (play_calls N 0 (fun w => (h w).fn) ?_ ?_ ?_ ?_ ?_ ?_).mono (z _), fun o => (play_calls N 0 (fun w => (h w).setup o) ?_ ?_ ?_ ?_ ?_ ?_).mono (z _)⟩
  all_goals first
    | exact fun _ _ _ _ => rfl | exact fun _ _ => rfl | exact fun _ _ _ => rfl | exact fun _ _ _ => le_rfl | exact fun _ _ _ => Bool.toNat_le _
    | (intro _ e; cases e; done) | (intro _ _ e; cases e; done)
    | (rintro ((_ | _) | _ | _ | _ | _ | _ | _ | _) _ e <;> first | exact e | rfl)
    | (rintro ((_ | c | _ | _ | _ | _) | _) a e <;> first | rfl | (cases c <;> first | rfl | cases e))

end MoulinTables.Run
