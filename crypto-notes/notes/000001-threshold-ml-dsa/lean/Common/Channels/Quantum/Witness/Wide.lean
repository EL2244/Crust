import Common.Channels.Quantum.Proof.SolversMain
/-! # An adversary that reads the hash of commitments at all openings in superposition -/
noncomputable section
namespace Common.Channels.Quantum.Witness
open Classical Common.Threshold _root_.Quantum
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}

/-- One slot, whose input is an opening and whose answer is a pad. -/
abbrev wide (Γ : Suite ρ) : Regs := { X := Γ.Rnd, V := Γ.W, W := Unit, K := 1 }
/-- All openings with equal weight, and an empty answer register. -/
def even (Γ : Suite ρ) : (wide Γ).Basis → ℂ := fun z => if z.2.1 = 0 then (√(Fintype.card Γ.Rnd) : ℝ)⁻¹ else 0
/-- One call of `G(c, j, ·)` over all openings, then the move `y`, then the output `a`. -/
def sweeping (c : ρ.Cx) (j : τ.Id) (y : Move (Real P Γ)) (a : α) : Attacker P Γ α := ⟨wide Γ, even Γ, fun _ =>
  .layer {0} (fun r => .ask (.ideal none (.inr (.G c j r))) fun g => .ret (g.elim 0 (·.2))) (.ask y fun _ => .ret a)⟩
/-- **It has one quantum call in one layer and one other move**, whatever the size of an opening. -/
def Sweeps : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id) (P : Protocol τ O RO ρ)
  (Γ : Suite ρ) c j (y : Move (Real P Γ)) (a : α), ¬ quantumMove y → (sweeping c j y a).Caps quantumMove 1 1 1 0 ∧
    Sends quantumMove (sweeping c j y a).shadow 1 ∧ ∀ w, ((sweeping c j y a).shadow w).Calls (· matches .step ..) 1
omit [LinearOrder τ.Id] in
theorem mass_even : mass (even Γ) = 1 := by
  have c : (0 : ℝ) < Fintype.card Γ.Rnd := by exact_mod_cast Fintype.card_pos
  have : ‖((√(Fintype.card Γ.Rnd) : ℝ) : ℂ)⁻¹‖ ^ 2 = (Fintype.card Γ.Rnd : ℝ)⁻¹ := by simp [Real.sq_sqrt c.le]
  simp only [mass, even, Fintype.sum_prod_type, apply_ite (‖·‖ ^ 2 : ℂ → ℝ), this]
  simp [c.ne']
theorem calls_sweeping {c j y} {a : α} {o : Move (Real P Γ) → Bool} (ho : ∀ x, quantumMove x → o x = false) (w) :
    ((sweeping c j y a).shadow w).Calls o 1 := by
  show Prog.Calls _ (every (S := wide Γ) _ >>= fun _ => .ask y fun _ => .ret a) 1
  refine Prog.Calls.bind_le (a := 0) (b := 1) ((Prog.Calls.each (a := 0) fun _ => ?_).bind_le (b := 0)
    (fun _ => Prog.Calls.pure _ 0) (by simp)) (fun _ => ⟨Bool.toNat_le _, fun _ => trivial⟩) le_rfl
  exact ⟨by rw [ho _ rfl]; rfl, fun _ => trivial⟩
theorem sweeps : Sweeps := fun τ _ O α RO ρ P Γ c j y a hy =>
  ⟨⟨mass_even, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, by simp [hy], fun _ => trivial⟩⟩,
    fun w => (calls_sweeping (fun x h => by simp [h]) w).law, calls_sweeping fun x h => by cases x <;> first | rfl | cases h⟩
end Common.Channels.Quantum.Witness
