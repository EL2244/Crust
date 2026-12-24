import Steps.Ran
import MoulinBinary.Signs
/-! The statements of MoulinBinary/Signs, with Ended for Ran. -/
namespace Threshold.Moulin.Free
open E2E hiding Head
open Fields Lang Processor Hon.Bin

theorem asm_same (i : Bool) {inp msg σ : Bytes} (h : marks keccakOracle JCode.j_asm [[], [], inp, msg, [], []] = [.reply σ []]) :
    Ended (moulin (fun _ : Unit => JCode.j_asm) i) (fun _ => JCode.j_asm) () [[], [], inp, msg, [], []] (· = [.reply σ []]) :=
  ran_ends (Hon.Bin.asm_same i h)
theorem asm_returns (i : Bool) (o) (hO : Moulin.Spec.Tied keccakOracle o) (k : Key) (M : Bytes) (hM : M ≠ []) (wt : Nat → Nat → Int) (κ : Nat) (z : Nat → Fq)
    (hw : ∀ i j, 0 ≤ wt i j ∧ wt i j < 16384) (hκ : κ < 8192) (T : Hon.Tests (o.E.xa k.ρ) k wt κ (Hon.chalAt o k M wt κ) z) :
    ∃ σ, σ ≠ [] ∧ Ended (moulin (fun _ : Unit => JCode.j_asm) i) (fun _ => JCode.j_asm) () [[], [], asmBytes k κ wt z, M, [], []] (· = [.reply σ []]) ∧
      (Gives keccakOracle (Fips.verify k.pk M σ) (some true) ∨ Gives keccakOracle (Fips.verify k.pk M σ) none) :=
  (Hon.Bin.asm_returns i o hO k M hM wt κ z hw hκ T).imp fun _ h => ⟨h.1, ran_ends h.2.1, h.2.2⟩
/-- **The binary that refuses all ends with no other reply than the empty one.** -/
theorem asm_mute_ends (i : Bool) (inp msg σ : Bytes) (a : inp.length ≤ 2 ^ 32 ∧ IsBytes inp) (b : msg.length ≤ 2 ^ 32 ∧ IsBytes msg) :
    Ended (muteAsm i) (fun _ => JCode.j_asm) () [[], [], inp, msg, [], []] (· = [.reply σ []]) ↔ σ = [] := by
  obtain ⟨⟨H, hH⟩, r, -⟩ := asm_mute_exists i
  refine ⟨fun h => ?_, fun h => by subst h; exact ran_ends (r inp msg)⟩
  have y := hH () [[], [], inp, msg, [], []] (by
    simp only [List.forall_mem_cons]
    exact ⟨by simp, by simp, a, b, by simp, by simp, nofun⟩) (JPf.asm_fits ..)
  unfold Caller.call at y
  obtain ⟨u, ⟨l, u1, u2⟩, u3, -⟩ := h _ (H.junk () [[], [], inp, msg, [], []]) _ keccakOracle { y with }
  obtain ⟨v, ⟨l', v1, v2⟩, v3, -⟩ := ran_ends (r inp msg) _ (H.junk () [[], [], inp, msg, [], []]) _ keccakOracle { y with }
  rw [u2, u1.unique v1, ← v2, v3] at u3
  exact (Ev.reply.inj (List.cons.inj u3).1).1.symm
end Threshold.Moulin.Free

/-- info: 'Threshold.Moulin.Free.asm_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Free.asm_same
/-- info: 'Threshold.Moulin.Free.asm_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Free.asm_returns
/-- info: 'Threshold.Moulin.Free.asm_mute_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Free.asm_mute_ends
