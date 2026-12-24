import MoulinMajority.Counted.Proof.Coordinator.Plan
import MoulinMajority.Counted.Proof.Coordinator.TopOver
open Cost MoulinMajority.Approvals
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Cheaters
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Layer Nothing)
open MoulinMajority.OnBytes (Play Aim End)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {z : ℕ → Search G} {α I' Q' α' : Type} {E : Library} {δ : ℝ≥0∞}

theorem no_play {b N φ} : Refuses E (playPort z b N φ) Play.isOra noPlay (.num 0) := by
  rintro ((w | x) | a) v hx hc
  · exact ⟨_, 1, rfl, ⟨rfl, by decide⟩, by norm_num⟩
  · cases x <;> first | exact absurd rfl hx | exact ⟨_, 1, rfl, ⟨rfl, by decide⟩, by norm_num⟩
  · exact ⟨_, 1, rfl, ⟨rfl, by simp only [wide, Val.size, Nat.size_zero]; omega⟩, by norm_num⟩
theorem no_duty {β φ} : Refuses E (dutyPort (G := G) β φ) isOra noDuty (.num 0) := by
  rintro (w | x) v hx hc
  · exact ⟨_, 1, rfl, ⟨rfl, by decide⟩, by norm_num⟩
  · cases x <;> first | exact absurd rfl hx | exact ⟨_, 1, rfl, ⟨rfl, by decide⟩, by norm_num⟩
theorem duty_up (β : ℕ) (φ : Fees) (x : Approvals.Call G) : (dutyPort β φ).fee x + 2 ^ 20 + 330 ≤ (dutyPort β φ.up).fee x := by
  rcases x with _ | (_ | (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _) <;> simp only [dutyPort, port, realFee, Fees.up, lift] <;> omega
theorem gate_by {M N U J S r r' start out next} {f : LayerOutput G (End G) → α} {rα : _root_.Cost.Rep α} {pf : Code}
    (C : CertTo' E δ M isOra N (gateBy k id) U J S hostKeys r hostKeys r' start (fun _ => out) fun _ => next)
    (hf : ∀ o w, r' o w → Ev E w (f o) rα pf 8) :
    CertTo' E δ { M with last := .comp pf M.last } isOra N (gateBy k f) U J S hostKeys r hostKeys rα start (fun _ => out + 9) fun _ => next where
  first := C.first
  ans := C.ans
  host := C.host
  last j hj a w s t c ha hS := by
    have := (C.last j hj a w s t c ha hS).bind (k := fun o => .ret (f o)) (k' := fun y => (run E pf y.1).bind fun u => .ret (u.1, y.2 + u.2 + 1))
      (P' := fun b (y : Val × ℕ) g => rα b y.1 ∧ y.2 + g + next ≤ out + 9 + c) fun o y g ⟨h1, h2⟩ => by
        obtain ⟨w, m, e, p, q⟩ := (hf o _ h1).out
        rw [e]; exact .ret ⟨p, by simp only at h2 ⊢; omega⟩
    rwa [show ((gateBy k id).last a s).bind (fun o => Prog.ret (f o)) = (gateBy k f).last a s from bind_bind _ _ _] at this
variable [Data Q']
def onto₃ (MH MG MS M₀ : Reduction) (N N' : ℕ) (pf : Code) : Reduction :=
  (((MH.limited' N (.num 0)).comp' (({ MG with last := .comp pf MG.last } : Reduction).limited' N' (.num 0)) marker (.num 0)).comp' MS marker (.num 0)).comp'
    M₀ callMark (.num 0)
theorem size_onto₃ {MH MG MS M₀ : Reduction} {N N' : ℕ} {pf : Code} (hN : N < 2 ^ 290) (hN' : N' < 2 ^ 290) (h : pf.size ≤ 20) :
    (onto₃ MH MG MS M₀ N N' pf).size ≤ MH.size + 3 * (MG.size + MS.size + M₀.size) + 2 ^ 22 := by
  have a := size_cap (M := MH) (c := .num 0) hN (by decide)
  have b := size_cap (M := { MG with last := .comp pf MG.last }) (c := .num 0) hN' (by decide)
  have c : ({ MG with last := .comp pf MG.last } : Reduction).size ≤ MG.size + 21 := by simp only [Reduction.size, Code.size]; omega
  have step {X Y : Reduction} {m : Code} {n : ℕ} (e : m.size ≤ 40) (h : X.size ≤ n) : (X.comp' Y m (.num 0)).size ≤ n + 3 * Y.size + 250 :=
    (size_stacked _ _ e).trans (by omega)
  exact (step (by decide) (step (by decide) (step (by decide) le_rfl))).trans (by omega)
end MoulinMajority.Counted.Cheaters
