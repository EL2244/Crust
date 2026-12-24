import Bridge.Bounds
import Bridge.Proof.Contained
import Bridge.Proof.OnBinaries
/-! Secure and SecureOn at the adversary that the reduction makes. -/
namespace Bridge
open Threshold Threshold.Moulin Skel Processor
attribute [local irreducible] E2E.advMLWE E2E.succSTM advKem delta seeds Prog.Budget

theorem program_bound {code red} (h : Secure code red) : ProgramBound code red := by
  intro W A q n k r g γ hW hγ hq hn hA _ a b c d e
  have C := onProgram code W A
  have K := counted _ _ (codeMachine code) (fun _ : Unit => codeMachine code) W Fips.verify
  have S := h W _ q n k r g γ hW hγ hq hn (C.2 _ _ _ (K _ (by simp)) a) (C.2 _ _ _ (K _ (by simp)) b) (C.2 _ _ _ (K _ (by simp)) c)
    (C.2 _ _ _ (K _ (by simp)) d) (C.2 _ _ _ (K _ (by simp)) e)
  refine ⟨?_, by with_reducible exact S.2.1, S.2.2⟩
  exact fun win m => (C.1 hW hA win m).trans (Rat.cast_le.2 S.1)
theorem calls_none {Q α : Type} {R : Q → Type} {o : Q → Bool} (h : ∀ x, o x = false) (p : Common.Prog Q R α) : p.Calls o 0 := by
  induction p with
  | ret => trivial
  | draw _ _ ih => simp [Common.Prog.Calls, ih]
  | ask x _ ih => simp [Common.Prog.Calls, h, ih]
/-- ProgramBound bars no step: it gives the bound whatever the cost. -/
theorem unbarred {code red} (h : ProgramBound code red) (cost) :
    Bounds (codeMachine code) (fun _ : Unit => codeMachine code) cost fun W A => red W (A.mapQ (·.1)) :=
  fun W A q n k r g γ a b c d e _ => h W A q n k r g γ a b c d e (calls_none (fun x => by cases x <;> rfl) _)

variable {ι : Type} [Inhabited (ι × Caller Entry)] {B : ι → Binary Entry} {code : Entry → Lang.Proc}
theorem off_aimed (g : ℕ) (c : CmdOn ι) : off B code (aimed g c.1, c.2) = off B code c := by
  obtain ⟨c, _, _⟩ := c
  cases c <;> rfl
theorem off_barred {W} (x : Common.Threshold.Move (scheme (codeMachine code) (machine B code) W Fips.verify)) (c) (s : Sends x c)
    (h : off B code c ≠ 0) : barred _ _ (off B code) x := by
  match x, s with
  | .oracle _, s => exact absurd (s ▸ rfl) h
  | .step .., ⟨g, s⟩ => exact decide_eq_true (by rwa [s, off_aimed] at h)
  | .ideal (some _) (.claim _), s => exact absurd (s ▸ rfl) h
theorem binary_bound {red} (h : SecureOn B code red) : BinaryBound B code red := by
  intro W A q n k r g γ hW hγ hq hn hA z a b c d e
  have C := contained _ _ (codeMachine code) (machine B code) W Fips.verify A
  have K := counted _ _ (codeMachine code) (machine B code) W Fips.verify
  have S := h W _ q n k r g γ hW hγ hq hn (C.2.2 _ _ off_barred z) (C.2.1 _ _ _ (K _ (by simp)) a) (C.2.1 _ _ _ (K _ (by simp)) b)
    (C.2.1 _ _ _ (K _ (by simp)) c) (C.2.1 _ _ _ (K _ (by simp)) d) (C.2.1 _ _ _ (K _ (by simp)) e)
  refine ⟨?_, by with_reducible exact S.2.1, S.2.2⟩
  exact fun win m => (C.1 (family_binaries B code) whole_verify hW hA win m).trans (Rat.cast_le.2 S.1)

end Bridge
