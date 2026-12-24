import Graupel.Keygen.Joins.Proof.OneKeyCounts.Back
import Graupel.Keygen.Joins.Proof.Solvers.Resharing
/-! # One ML-KEM key: the calls of signing and resharing as a later game -/
noncomputable section
namespace Graupel.Reshare.Joins.Moving.Tally
open Classical Function Common Common.Channels Common.Threshold Graupel.Keygen Graupel.Keygen.Joins Graupel.Keygen.Joins.Paths
open Links.Joins.OneKey.Tally (under_moves under_ends play_calls holding_moves)
open MoulinUnaided.Joined (serve_calls)
theorem moving_moves {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C Λ c) {α : Type} (win) (out : α → α) :
    (moving F C Λ c win out).Moves 8960 := by
  rintro (⟨m, r, x⟩ | z | _) b
  exacts [.ite (step_calls _ Empty.elim (step_all F m r x) _).map trivial, (one _).map, trivial]
theorem moving_ends {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C Λ c) : (moving F C Λ c plainGoal id).Ends 4 :=
  fun _ _ => .map ((valid_calls _ (fun _ _ _ _ => checked (fun _ => one _) ..) ..).bind_le (b := 0) (fun _ => trivial) le_rfl)
theorem calls_each {Q β : Type} {R : Q → Type} {o : Q → Bool} {k n : ℕ} {f : Fin k → Prog Q R β} (h : ∀ i, (f i).Calls o n) :
    (each k f).Calls o (k * n) := by
  induction k with
  | zero => trivial
  | succ k ih => exact (h 0).bind_le (fun _ => (ih fun i => h i.succ).bind_le (b := 0) (fun _ => trivial) le_rfl) (by rw [add_mul]; omega)
theorem elim_calls {Q β γ δ : Type} {R : Q → Type} {o : Q → Bool} {n : ℕ} {s : γ ⊕ δ} {f : γ → Prog Q R β} {g : δ → Prog Q R β}
    (a : ∀ y, (f y).Calls o n) (b : ∀ y, (g y).Calls o n) : (s.elim f g).Calls o n := by cases s; exacts [a _, b _]
theorem option_calls {Q β γ : Type} {R : Q → Type} {o : Q → Bool} {n : ℕ} {s : Option γ} {a : β} {f : γ → Prog Q R β}
    (b : ∀ y, (f y).Calls o n) : (s.elim (pure a) f).Calls o n := by cases s; exacts [trivial, b _]
theorem dite_calls {Q β : Type} {R : Q → Type} {o : Q → Bool} {n : ℕ} {c : Prop} {_ : Decidable c} {f : c → Prog Q R β} {g : ¬ c → Prog Q R β}
    (a : ∀ y, (f y).Calls o n) (b : ∀ y, (g y).Calls o n) : (dite c f g).Calls o n := by split; exacts [a _, b _]
variable {E : Evaluator} {L : Line} {kem : Kem} {C : Finset (Seat L)} {R : ℕ} {J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)}
  {σ : Slots} [AddCommGroup Key] {party : Fin σ.U → Fin (L.n 0)} {G : Key → MoulinUnaided.Written.Input (Links.OnKem.format J) (capsule kem) → Key}
  {F : Prims E L kem.CT} {c : Count} {α : Type} {win : Strong.Win E L (shown C J party G) α} {out : α → α}
attribute [local irreducible] keys wanted linked in
theorem spends : Links.Joins.OneKey.Spends (opener C J party G F c win out) 8960 257 := by
  have M := moving_moves (kem := shown C J party G) F C J.late c win out
  rintro (⟨m, r, x⟩ | z | _) s
  · refine ⟨under_moves (fun _ _ => MoulinUnaided.Crossed.lookup_calls ..) ?_, under_moves (fun _ _ => MoulinUnaided.Crossed.lookup_calls ..) ?_⟩
    · refine Prog.Calls.bind_le (a := 0) (b := 8960) (elim_calls (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial) (fun b => ?_) le_rfl
      refine dite_calls (fun _ => Prog.Calls.bind_le (a := 256 * 0) (b := 1 * 8960) ?_ (fun b => ?_) le_rfl)
        fun _ => Prog.Calls.bind_le (a := 0) (b := 1 * 8960) (by exact trivial) (fun b => ?_) le_rfl
      · exact Prog.Calls.map (calls_each fun _ => option_calls fun _ => ⟨le_rfl, fun _ => trivial⟩)
      all_goals
        refine Prog.Calls.map (Prog.Calls.via (k := 1) ?_ (M (.inl (m, r, x)) b))
        rintro (_ | _) <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    · refine Prog.Calls.bind_le (a := 1) (b := 256) (elim_calls (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial) (fun b => ?_) le_rfl
      refine dite_calls (fun _ => Prog.Calls.bind_le (a := 256 * 1) (b := 0 * 0) ?_ (fun b => ?_) le_rfl)
        fun _ => Prog.Calls.bind_le (a := 0) (b := 0 * 0) (by exact trivial) (fun b => ?_) (Nat.zero_le _)
      · exact Prog.Calls.map (calls_each fun _ => option_calls fun _ => ⟨le_rfl, fun _ => trivial⟩)
      all_goals
        refine Prog.Calls.map (Prog.Calls.via (k := 0) (o := fun _ => false) ?_ (.none _ 0))
        rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩
  all_goals refine ⟨under_moves (fun _ _ => MoulinUnaided.Crossed.lookup_calls ..) ?_, under_moves (fun _ _ => MoulinUnaided.Crossed.lookup_calls ..) ?_⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact Prog.Calls.map (elim_calls (fun _ _ => ⟨Nat.zero_le _, fun _ => trivial⟩) fun _ => trivial)
  · exact Prog.Calls.map (elim_calls (fun _ _ => ⟨(by decide : 1 ≤ 257), fun _ => trivial⟩) fun _ => trivial)
attribute [local irreducible] keys moving in
theorem closes : Links.Joins.OneKey.Closes (opener C J party G F c plainGoal id) 4 257 := fun a s => by
  have M := moving_ends (kem := shown C J party G) F C J.late c
  refine ⟨under_ends (fun _ _ => MoulinUnaided.Crossed.lookup_calls ..) ?_, under_ends (fun _ _ => MoulinUnaided.Crossed.lookup_calls ..) ?_⟩
  · refine Prog.Calls.bind_le (a := 0) (elim_calls (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial)
      (fun b => Prog.Calls.via (k := 1) ?_ (M a b)) le_rfl
    rintro (_ | _) <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · refine Prog.Calls.bind_le (a := 1) (elim_calls (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial)
      (fun b => Prog.Calls.via (k := 0) (o := fun _ => false) ?_ (.none _ 0)) (by decide)
    rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem asking_calls {B : Ideal.Adversary (held C J party G F c win out)} {M} {o} (a : ∀ z, o (.inl (.inl (.inl (.oracle z)))) = false)
    (b : ∀ t, Law.Calls (Ideal.isMessage _) (B t) M) (y) : Law.Calls o (asking B y) M := by
  refine fun cap _ => Law.calls_map.2 (serve_calls ?_ (b _) _)
  rintro (((⟨m, r, x⟩ | z | _) | _ | _ | ⟨j, x, z⟩) | z | h | d | i) ⟨⟨s, l⟩, w⟩
  · exact Law.calls_map.2 <| Prog.Calls.law (.ite ⟨Bool.toNat_le _, fun _ => trivial⟩ trivial)
  · exact ⟨by simp [a], fun _ => trivial⟩
  · trivial
  · trivial
  · trivial
  · dsimp only
    cases slotOf (κ := capsule kem) (fun a => (cap a).1) j x none
    exacts [⟨Bool.toNat_le _, fun _ => trivial⟩, (MoulinUnaided.Crossed.lookup_calls ..).map.law]
  · cases z <;> exact ⟨by simp [a], fun _ => trivial⟩
  · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · cases s
    exacts [trivial, ⟨Bool.toNat_le _, fun _ => trivial⟩, trivial]
  · cases s <;> trivial
omit [AddCommGroup Key] in
theorem light : Light := fun c E L kem C R J σ _ party G F =>
  ⟨moving_ends (kem := shown C J party G) F C J.late c, closes, fun α win out => ⟨moving_moves (kem := shown C J party G) F C J.late c win out, spends, fun B qH M b =>
    ⟨fun y => ⟨asking_calls (fun _ => rfl) (fun t => (b t).2) y, asking_calls (fun _ => rfl) (fun t => (b t).2) y⟩,
      Law.calls_mono (play_calls (a := 1) (k := 8960) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
        (fun x s => (holding_moves (by decide) spends x s).law) b) (by omega)⟩⟩⟩
end Graupel.Reshare.Joins.Moving.Tally
