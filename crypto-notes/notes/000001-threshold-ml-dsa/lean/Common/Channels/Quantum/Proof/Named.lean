import Common.Channels.Quantum.Proof.NamedSteps
import Common.Hops.Reduction
/-! # The simulator is a reduction -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Hop
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}

/-- A quantum call is a call of an oracle or of `G`. -/
theorem quantumMove_cases {T : Move (Real P Γ) → Prop} (ho : ∀ y, T (.oracle y)) (hg : ∀ c a j r, T (.ideal c (.inr (.G a j r))))
    (x) (hx : quantumMove x) : T x := by
  rcases x with x | _ | _ | ⟨c, _ | _ | _ | _⟩
  all_goals first | exact ho _ | exact hg .. | cases hx
theorem sim_reads (b : ℕ) : (simLayer (P := P) (Γ := Γ) (α := α) b).Reads quantumMove Move.isOracle data ans (max · 2) where
  host s := quantumMove_cases (fun _ => rfl) fun c a j r => by
    simp only [simLayer, QSim.answer, ans, data]
    split_ifs with h
    · erw [if_pos h]
      unfold gOf
      split <;> rfl
    · erw [if_neg h]
      rfl
  weigh t x k := quantumMove_cases (T := fun x => Weigh _ k (ans t x) (max k 2)) (fun _ => ⟨rfl, le_max_left .., fun _ => trivial⟩)
    (fun c a j r => by
      simp only [ans]
      split_ifs
      · refine weigh_mono (n := 2) ?_ (le_max_right ..)
        unfold gOf
        split
        exacts [trivial, ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
      · trivial) x
/-- The call of the pad comes last, and its code is the code of the whole answer. -/
theorem sim_added : Added (quantumMove (P := P) (Γ := Γ)) Move.isOracle ans 2 := fun G _ code => by
  refine ⟨fun | .fp .. => code Γ.Fp | .pad _ _ f => fun g => code (Option Γ.Com) (some (f, g)), fun inj z hz => ?_, fun t => ?_⟩
  · cases z with
    | fp => exact hz
    | pad c j f => exact fun g g' e => (Prod.mk.inj (Option.some.inj (inj (.ideal none (.inr (.G c j default))) rfl e))).2
  · refine quantumMove_cases (fun _ => ⟨rfl, one_lt_two, fun _ => trivial⟩) fun c a j r => ?_
    simp only [ans]
    split_ifs
    · unfold gOf
      split
      exacts [trivial, ⟨rfl, one_lt_two, fun _ => ⟨rfl, 0, fun _ => congrArg Prog.ret (zero_add _).symm⟩⟩]
    · trivial
omit [LinearOrder τ.Id] in
theorem sim_uniform : Uniform (Priv.law (Γ := Γ)) [Γ.Fp, Γ.W] :=
  ⟨fun | .fp .. => ⟨_, inferInstance, rfl⟩ | .pad .. => ⟨_, inferInstance, rfl⟩, fun | .fp .. => by simp | .pad .. => by simp⟩
theorem named_holds : Named := fun τ _ O α _ RO ρ P Γ b m hm => by
  obtain ⟨k, hk⟩ := small_const (o := fun _ : Unit => true) (Option Γ.Com)
  have up {β : Type} {n : ℕ} (h : Nonempty (β ↪ Fin n)) (l : n ≤ m + k) : Nonempty (β ↪ Fin (m + k)) :=
    h.map (·.trans (Fin.castLEEmb l))
  refine reduces _ _ _ _ _ _ _ _ _ (simLayer b) _ _ data _ ans _ (max · 2) _ _ 3 (sim_reads b) (sim_steps b) (fun _ _ => trivial)
    sim_uniform ⟨m + k, quantumMove_cases (fun y => up (hm y) (by omega)) fun _ _ _ _ => up (hk () rfl) (by omega)⟩
    ⟨m, fun | .oracle y, _ => hm y⟩ (.inr (.inl ⟨sim_added, le_rfl, le_rfl⟩))
end Common.Channels.Quantum
