import Sylvanite.Proof.Math.Quantum.PrfInv
import Sylvanite.Proof.Math.Protocol.Omu.Extract
/-! What the tests of the experiments decide, and what the experiments depend on. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α : Type}
  {K : Keys S u} {G : Syms S u} {Z : Outs S u} {η : Eta S u} [DecidableEq QR]
  [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] {H : ∀ q, R S RR q} {i : Fin u}

theorem eval_chunksS (g : S.SymQ → S.P.F) (x : Sess S u) :
    (chunksS x).eval g = PMF.pure (trueChunks g x) := by
  rw [chunksS, eval_map, eval_forFin_pure g _
    (fun j => symOf (fun a => g (x.h, a)) (x.μ (S.P.chk j)) (x.γ (S.P.chk j))) fun j => by
      unfold symbol symOf; split_ifs <;> simp [PMF.pure_map], PMF.pure_map]
  rfl

theorem pure_decide {x : PMF Bool} {b : Bool} {p : Prop} {d : Decidable p} (h : x = PMF.pure b)
    (hb : b = true ↔ p) : x = PMF.pure (@decide p d) := by
  rw [h]; congr 1; cases b <;> simp [← hb]

open Classical in
theorem testHit_eval (g) (s : St S u) (c : Q S QR) :
    (testHit K η i s c).eval g = PMF.pure (decide (Hit K η i g s c)) := by
  rcases c with (_ | _ | _ | _ | ⟨kid, t, ct, y, c⟩ | ⟨kid, t, x, v⟩) | _ <;>
    try exact pure_decide (b := false) rfl (by simp [Hit])
  · rw [testHit]
    cases e : s.sess i t ct with
    | none => exact pure_decide (b := false) rfl (by simp [Hit, e])
    | some x =>
      simp only [Option.elim]
      split_ifs with h
      · exact pure_decide (b := decide (trueChunks g x = c))
          (by simp [eval_chunksS, PMF.pure_map]) (by simp [Hit, e, h])
      · refine pure_decide (b := false) rfl ⟨nofun, fun a => absurd ?_ h⟩
        obtain ⟨a, _, e', b, c, -⟩ := a
        cases e.symm.trans e'; exact ⟨a, b, c⟩
  · simp only [testHit]
    split_ifs with h
    · cases e : S.H.toH (η.1 (i, t)) with
      | none => exact pure_decide (b := false) rfl (by simp [Hit, Correct, e])
      | some hh =>
        exact pure_decide (b := decide (v = g (hh, S.H.toX (η.2 (i, t, x)))))
          (by simp [PMF.pure_map])
          (by simp [Hit, Correct, e, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2])
    · exact pure_decide (b := false) rfl
        ⟨nofun, fun a => absurd ⟨a.1, a.2.1, a.2.2.1.1, a.2.2.1.2.1, a.2.2.2⟩ h⟩

open Classical in
theorem test1_eval (g x) (w : M.W) :
    (test1 (RR := RR) K η i x w).eval g = PMF.pure (decide (Win1 K η i g x w)) := by
  rw [test1]
  cases e : x.bind (·.point K w) with
  | none => exact pure_decide (b := false) rfl (by simp [Win1, e])
  | some p => exact pure_decide (testHit_eval g p.1 p.2) (by simp [Win1, e])

open Classical in
theorem test2_eval (g) (x : Option (WX S u RR M)) (l) :
    (test2 i x l).eval g = PMF.pure (decide (Win2 i g x l)) := by
  rcases x with _ | I | _ | _ | (_ | _ | _ | _ | _ | ⟨s, y⟩ | _) <;>
    try exact pure_decide (b := false) rfl (by simp [Win2])
  rw [test2]
  split_ifs with h
  · refine pure_decide (b := decide (trueChunks g y ∈ l)) (by simp [eval_chunksS, PMF.pure_map])
      (decide_eq_true_iff.trans ⟨fun a => ⟨s, y, rfl, h.1, h.2, a⟩, ?_⟩)
    rintro ⟨_, _, e, -, -, a⟩; cases e; exact a
  · refine pure_decide (b := false) rfl ⟨nofun, ?_⟩
    rintro ⟨_, _, e, a, b, -⟩; cases e; exact absurd ⟨a, b⟩ h

/-! ### Dependence on the adversary and the symbols -/

theorem exp_congr {β : Type} {B : Adv S u RR M α} {B' : Adv S u RR M β} {G' : Syms S u}
    (h : cut i B = cut i B') (hG : ∀ j ≠ i, G j = G' j) (n) [NeZero n] :
    exp1 K G i B n = exp1 K G' i B' n ∧ exp2 K G i B n = exp2 K G' i B' n := by
  have : Function.update G i 0 = Function.update G' i 0 := funext fun j => by
    by_cases e : j = i
    · subst e; simp
    · simp [Function.update_of_ne e, hG j e]
  simp only [exp1, exp2, pre1, pre2, upTo, h, this, and_self]

end Sylvanite.Suite.QPrf
