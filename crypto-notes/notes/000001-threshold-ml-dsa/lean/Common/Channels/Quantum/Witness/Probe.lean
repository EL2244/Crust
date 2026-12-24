import Common.Channels.Quantum.Witness.Figure
import Common.Channels.Quantum.Proof.SolversMain
/-! # The premises can be met by a call of `G` in superposition, and extraction from a table fails on a table read whole -/
noncomputable section
namespace Common.Channels.Quantum.Witness
open Classical Common.Threshold Common.Channels.Witness _root_.Quantum

abbrev oneSlot : Regs := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
/-- Both inputs with equal weight, and an empty answer register. -/
def both : oneSlot.Basis → ℂ := fun z => if z.2.1 = 0 then (√2 : ℝ)⁻¹ else 0
variable (a : wideRounds.At) (e e' : wideSuite.Proof)
/-- One call of `G` in superposition over two openings, which adds the pad, and then three steps of one check. -/
def probing : Attacker (oneCheck a) wideSuite Unit := ⟨oneSlot, both, fun w =>
  .layer {0} (fun x => .ask (.ideal none (.inr (.G () 0 fun _ => x))) fun y => .ret (y.elim 0 (·.2)))
    (after (threeSteps a wideSuite e e' w) .ret)⟩
/-- **A quantum adversary meets the premises** of `Realizes` at the sizes of `Figure`: one quantum call in one layer, no classical
call, three steps and one act a step. Control: it does not meet the count of no quantum call. -/
def Probes : Prop := (probing a e e').Caps quantumMove 1 1 1 0 ∧ Budget (oneCheck a) wideSuite (probing a e e') 3 1 ∧
  ∀ h, ¬ (probing a e e').Caps quantumMove 1 0 1 h
theorem mass_both : mass both = 1 := by
  have : ‖((√2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by simp [Real.sq_sqrt]
  simp only [mass, both, Fintype.sum_prod_type, apply_ite (‖·‖ ^ 2 : ℂ → ℝ), this]
  simp
theorem probes : Probes a e e' := by
  refine ⟨⟨mass_both, fun w => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, caps_after.2 (Law.spends_of_calls
    (n := 0) ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩ le_rfl fun _ _ _ => trivial)⟩⟩,
    ⟨fun w => ?_, (budget a wideSuite e e').acts⟩, fun _ u => ?_⟩
  · show Prog.Calls _ (every _ >>= fun v => Tree.shadow (after (threeSteps a wideSuite e e' w) .ret) (shift {0} v both)) 3
    refine Prog.Calls.bind_le (a := 0) (b := 3) ((Prog.Calls.each (a := 0) fun _ => ?_).bind_le (b := 0)
      (fun _ => Prog.Calls.pure _ 0) (by simp)) (fun _ => ?_) le_rfl
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  · exact absurd (u.2 ((), fun _ => none)).2.1 (not_le.2 (Finset.card_pos.2 (Finset.singleton_nonempty _)))

/-- **In the simulator's world a commitment opens to one value.** On any private functions `g`, if `G` at an unwritten point has
the commitment's fingerprint, then the opening gives the value that `extract` reads, whatever the opening is. -/
def Binds : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (ρ : Rounds τ.Id) (Γ : Suite ρ) (g : (z : Priv Γ) → z.Ans)
  (looks : (x : Look ρ) → Look.Ans ρ x) (written : ρ.Cx × τ.Id × Γ.Rnd → Option Γ.Com) (a : ρ.At) j r (c y : Γ.Com),
  written (ρ.ctx a.1, j, r) = none → fixed g (gOf written (ρ.ctx a.1, j, r)) = .pure y → y.1 = c.1 →
  fixed (V := Two (Look.Ans ρ) Priv.Ans) (fun | .inl x => looks x | .inr z => g z) (extract a j c) = .pure ((Γ.dec (c.2 - y.2)).getD 0)
theorem binds : Binds := fun τ _ ρ Γ g looks written a j r c y hw hy e => by
  simp only [gOf, hw] at hy
  obtain rfl : (g (.fp (ρ.ctx a.1) j r), g (.pad (ρ.ctx a.1) j (g (.fp (ρ.ctx a.1) j r)))) = y :=
    (PMF.mem_support_pure_iff _ _).1 (hy ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
  rw [show g (.fp (ρ.ctx a.1) j r) = c.1 from e]
  rfl
/-- A table of `G` that holds every point, as after one layer of a shadow. Two openings share a fingerprint and differ in the pad. -/
def whole : wideRounds.Cx × ℕ × wideSuite.Rnd → Option wideSuite.Com := fun x => some (default, if x.2.2 0 then 1 else 0)
/-- **Control: the classical simulator's extraction fails on a table that was read whole.** A commitment has an opening
that passes the parties' test and gives another value than the one that the classical `extract` takes from the table. -/
def Misreads : Prop := ∃ (c y : wideSuite.Com) (r : wideSuite.Rnd), whole (wideRounds.ctx a.1, 0, r) = some y ∧ y.1 = c.1 ∧
  (wideSuite.dec (c.2 - y.2)).getD 0 ≠ Channels.extract (τ := plainTypes) whole a 0 c
theorem misreads : Misreads a := by
  by_cases h : Channels.extract (τ := plainTypes) whole a 0 (default, 0) = 0
  · exact ⟨(default, 0), (default, 1), fun _ => true, rfl, rfl, by rw [h]; decide⟩
  · exact ⟨(default, 0), (default, 0), fun _ => false, rfl, rfl, fun e => h (e.symm.trans (by decide))⟩
end Common.Channels.Quantum.Witness
