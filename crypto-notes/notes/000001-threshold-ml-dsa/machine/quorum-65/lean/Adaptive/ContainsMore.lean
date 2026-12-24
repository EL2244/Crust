import Adaptive.Contains
import Adaptive.ControlsSeed
/-! Controls: the game that reveals the coins of make contains the static game, and the game with a pick contains it but for joins. No theorem uses them. -/
namespace Threshold.Moulin.Contains
open Skel Skel.Q Skel.Dist Classical Control Test
open E2E (Y advMLWE succSTM)
open E2E.AK (advOpen)
variable {code : Entry → Lang.Proc} (R : Reg XQ Y) (W : Num → Com)

theorem shown_raised {σ F ρ : Type} (m : Machine XQ σ) (o : Step ρ XQ Y) (fin : F → State σ Unit → Orc Bool) (A : Prog (Cmd XQ) Ans F) : ∀ s tb u,
    ((((raised A).via (shown some fun x => stepA (m.fix x)) (s, tb)).bind fun r => fin r.1 r.2.1).run o u).E (fun r => ind r.1) =
      ((((raised A).via (stepA m) s).bind fun r => fin r.1 r.2).run o u).E fun r => ind r.1 := by
  induction A with
  | ret a => exact fun _ _ _ => rfl
  | coin d k ih => intro s tb u; simp only [raised, Prog.via, Prog.bind, Prog.run, E_bind]; exact E_congr _ fun b => ih b s tb u
  | ask c k ih =>
    intro s tb u
    rw [raised, Prog.via, Prog.via, Orc.bind_bind, Orc.bind_bind, Prog.E_run_bind, Prog.E_run_bind, ← base_same m s.1 s.2.1 tb o u c]
    refine E_congr _ fun r => ?_
    rcases r with ⟨⟨a | a, s', tb'⟩, u'⟩
    · exact ih a s' tb' u'
    · simp [Prog.fail, Prog.via, Prog.bind, Prog.run]
/-- **SecureS bounds the static play.** -/
theorem secureS_case {red} (h : SecureS code red) (A : Adv XQ)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    let S := red W (raised A) ⟨q, n, k, r, g, n⟩
    let all := q + 2 ^ 34 * (n + 1)
    succ (codeMachine code) W Fips.verify A ≤ 21 / 20 * (g * (153 / 100 * (advMLWE S.dist + succSTM S.solve) + 1 / 2 ^ 195 + seeds all n) +
      checked n + advOpen mlkemS k r S.kem + deltaA γ all n (k * r)) :=
  Rat.le_trans (le_of ((raised_static _ _ A).symm.trans (shown_raised _ _ (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A _ _ _).symm))
    (h W _ _ _ γ (within_plain hW hγ hq hn b)).1

theorem inside_raised {C F σ : Type} (D : Num → Prop) (A : Prog C Ans F) : (raised (σ := σ) A).Budget (Guess.outside D) 0 := by
  induction A with
  | ret a => trivial
  | coin d k ih => exact fun b _ => ih b
  | ask c k ih => rw [raised]; exact ⟨Nat.le_refl _, fun a => by cases a; exact ih _; exact budget_fail _ _⟩
theorem summed_one {x : Rat} {β P} (h : Guess.Summed x [β] P) : ∃ y, x ≤ y ∧ P β y :=
  let ⟨y, a, b⟩ := h; ⟨y β, by simpa [lsum] using a, b β List.mem_cons_self⟩
/-- **With the pick that corrupts nobody, Guess.Secure bounds the static play without joins**, at q + 2^31 n queries. -/
theorem guess_case {red} (h : Guess.Secure code red) (A : Adv XQ) (j : A.Budget isJoin 0)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q + 2 ^ 31 * n ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    Guess.Bounded (succ (codeMachine code) W Fips.verify A) (red W (fun d => (W d).bad) (raised A) n k r g) γ (q + 2 ^ 31 * n) n k r g := by
  obtain ⟨y, a, c⟩ := summed_one (h W (Guess.free W []) (raised A) γ q n k r g ⟨hW, Guess.free_ok hW [], hγ, hq, hn, inside_raised _ A,
    budget_raised 0 b.xof, budget_raised 0 b.call, budget_raised 0 b.make, budget_raised 0 b.run, budget_raised 0 b.gen⟩)
  exact ⟨Rat.le_trans (Rat.le_trans (le_of (play_succ _ _ A j).symm) a) c.1, c.2⟩
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.secureS_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureS_case
/-- info: 'Threshold.Moulin.Contains.guess_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.guess_case
