-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.AlgRoot`.
import MoulinMajority.Adaptive.Counted.Proof.Code.Rep
import MoulinMajority.Adaptive.Static.Proof.Simulation.ShapeLin
import MoulinMajority.Counted.Proof.Programs.AlgVals
import MoulinMajority.Proof.RunCodePow
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}

instance [NeZero n] {x : ZMod n} : Ev E v (lit x) (sized (wd n)) (.num x.val) (wd n) :=
  ⟨_, _, rfl, ⟨rfl, Small.out x⟩, Small.out x⟩

theorem noRoot_made : Made 45 fun g => ∀ E v (x : Fp), ¬ IsSquare x → Ev E v (sqrtLow x) fp g 45 :=
  ⟨.num (epsilon fun _ : Fp => False).val, fun E v x h => by
    rw [sqrtLow, show (fun s : Fp => 2 * s.val < P ∧ s * s = x) = fun _ => False from funext fun s => eq_false fun e => h ⟨s, e.2.symm⟩]
    exact ⟨_, _, rfl, ⟨rfl, size_fp _⟩, size_fp _⟩, size_fp _⟩
theorem centreP_made : Made 200 fun g => ∀ E (z : Held fp), Ev E z.w z.a.valMinAbs (sized 48) g 400 :=
  ⟨_, fun _ z => Ev.mono inferInstance (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) {x : Fp} [h : Ev E v x (sized a) c m] : Ev E v x.valMinAbs (sized 48) (.comp centreP_made.code c) (m + 400 + 1) :=
  call1 (f := ZMod.valMinAbs) (centreP_made.spec E) h

theorem psi_lit : psi = lit 11602859195429 := by unfold psi; rw [← Run.powF_eq 64 _ _ (by norm_num)]; decide +kernel
instance : Ev E v psi fp (.num (lit 11602859195429 : Fp).val) 45 := by rw [psi_lit]; exact (ev_fp inferInstance).le (by decide +kernel)
def horner (x : ℕ → Fp) (o : ℕ) (u : Fp) : Fp := ∑ i ∈ range 256, u ^ i * x (o + i)
theorem hornerStep : Made 400 fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both fp fp) (_root_.Cost.both fp fp))),
    Ev E z.w (z.a.1.1 + z.a.1.2 * z.a.2.1, z.a.1.2 * z.a.2.2) (_root_.Cost.both fp fp) g 20000 :=
  ⟨_, fun _ _ => ev_into.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem horner_made : Made 600 fun g => ∀ E n (z : Held (_root_.Cost.both (lower n fp) (_root_.Cost.both (sized 32) fp))), z.a.2.1 + 256 ≤ n →
    Ev E z.w (horner z.a.1 z.a.2.1 z.a.2.2) fp g (5 * 2 ^ 20) :=
  ⟨_, fun E n z e => ((ev_loop (f := fun i => (∑ k ∈ range i, z.a.2.2 ^ k * z.a.1 (z.a.2.1 + k), z.a.2.2 ^ i)) (_root_.Cost.both fp fp)
      (ev_upto (N := 256) (by decide)) (by simp only [range_zero, sum_empty, pow_zero]; exact ev_pair Ev.blank oneP) fun i l s p => by
        have h1 : Ev E (pair (pair z.w i.w) s) (z.a.1 (z.a.2.1 + i.a)) fp _ _ := ev_at (n := n) Ev.want Ev.wantCode (by omega)
        have h2 : Ev E (pair (pair z.w i.w) s) z.a.2.2 fp _ _ := Ev.want
        exact (call2 (f := fun (a b : Fp × Fp) => (a.1 + a.2 * b.1, a.2 * b.2)) (hornerStep.spec E) (ev_snd p) (ev_pair h1 h2)).as
          fun _ q => by rw [sum_range_succ, pow_succ]; exact q).comp (m' := 1) (c' := .fst) fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩).le
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_horner {x : ℕ → Fp} {o : ℕ} {u : Fp} (h : Ev E v (x, o, u) (_root_.Cost.both (lower n fp) (_root_.Cost.both (sized 32) fp)) c m) (e : o + 256 ≤ n) :
    Ev E v (horner x o u) fp (.comp horner_made.code c) (m + 5 * 2 ^ 20 + 1) := h.comp fun w p => horner_made.spec E n ⟨_, w, p⟩ e
theorem slot_eq (x : ℕ → Fp) (b k : ℕ) : slot x b k = horner x (256 * b) (psi ^ (2 * (k % lit 256) + 1)) := by
  rw [slot, ntt, horner, sum_range]; exact sum_congr rfl fun i _ => by rw [pow_mul]; rfl
theorem slotAt_made : Made 1200 fun g => ∀ E n (z : Held (_root_.Cost.both (lower n fp) (_root_.Cost.both (sized 20) (sized 20)))), 256 * z.a.2.1 + 256 ≤ n →
    Ev E z.w (slot z.a.1 z.a.2.1 z.a.2.2) fp g (6 * 2 ^ 20) :=
  ⟨_, fun E n z e => by
    rw [slot_eq]; exact (ev_horner (ev_pair Ev.want ev_into) e).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code
