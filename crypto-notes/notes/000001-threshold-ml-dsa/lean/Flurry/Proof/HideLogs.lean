import Flurry.Proof.HideRel
import Flurry.Proof.HideHost
import Flurry.Proof.FactorVia
import Flurry.Proof.FactorBase
import Common.Basic
import Common.MLDSA
import Common.Oracle
import Common.Prog
import Common.OracleGames.Proof.CountLaw
import Common.Dist
/-! # The code with a log on two oracles, and the calls that the relay counts -/
noncomputable section
open Common
namespace Flurry.PairHide
open Classical Finset Function
open scoped ENNReal
variable {G : Setting}

/-- The left state holds the keys s, and the right one is the same with the keys s'. -/
def Rekeyed (s s' : Keys G) (K K' : Mid G) : Prop := K.pair = s ∧ K' = { K with pair := s' }
/-- The input names the parties i and j, as each call of a party on a pair does. -/
def Names (i j : Party G) : Paired G → Prop
  | .deal _ a b _ => min a b = min i j ∧ max a b = max i j
  | .keep l .. => i = j ∧ l = i
  | .mask _ _ a b => min a b = min i j ∧ max a b = max i j
  | .tag _ a b _ => min a b = min i j ∧ max a b = max i j
  | .key _ a b => min a b = min i j ∧ max a b = max i j
variable {g g' : (z : Bytes ⊕ Own G) → Plain G z} {s s' : Keys G} {b b' : ByPair G}
theorem uniform_logs (A : Mat) (hf : ∀ y, g (.inl y) = g' (.inl y)) (hh : ∀ x, g (.inr (.g x)) = g' (.inr (.g x)))
    (hb : ∀ m i j x, Names i j x → Alike g g' (Rekeyed s s') (b m i j x) (b' m i j x)) :
    Uniform g g' (Rekeyed s s') (logs A b) (logs A b') := by
  have hH (x : GIn G) : Common.fixed g (own (.g x)) = Common.fixed g' (own (.g x)) := congrArg PMF.pure (hh x)
  have sh (m st x v) : Alike g g' (Rekeyed s s') (shut m st x v) (shut m st x v) := by
    unfold shut
    refine .bind (.sample _) fun _ => .bind (.up (hH _)) fun _ => .bind (.modify ?_) fun _ => .pure _
    rintro K _ ⟨h, rfl⟩; exact ⟨h, rfl⟩
  have sb (m κ k r w sum) : Alike g g' (Rekeyed s s') (shareBy b m κ k r w sum) (shareBy b' m κ k r w sum) := by
    unfold shareBy
    refine .bind (.each fun j => .ite _ (hb m k.i j (.deal k.grp j k.i (k.ds j)) ⟨min_comm .., max_comm ..⟩) (.pure _)) fun _ =>
      .bind (.modify ?_) fun _ => hb m k.i k.i (.keep ..) ⟨rfl, rfl⟩
    rintro K _ ⟨h, rfl⟩; exact ⟨h, rfl⟩
  refine ⟨fun x _ _ _ => hH x, fun y _ _ _ => congrArg PMF.pure (hf y), ?_, fun m grp i => ?_, fun _ _ _ => ?_, sb,
    fun _ _ _ _ _ _ _ => ?_, fun _ _ => ?_, fun _ _ _ _ _ => ?_, fun m _ k _ _ _ _ d => ?_,
    fun m k j x => hb m k.i j (.tag k.kid k.i j x) ⟨rfl, rfl⟩, fun m k j x _ => ?_⟩
  · rintro y d K _ ⟨h, rfl⟩; exact ⟨h, rfl⟩
  · simp only [logs]
    exact .bind (.sample _) fun _ => .bind (sh _ _ _ _) fun o =>
      .bind (.each fun j => hb m i j (.deal grp i j o.1) ⟨rfl, rfl⟩) fun _ => .pure _
  · simp only [logs]; refine .read ?_; rintro K _ ⟨_, rfl⟩; rfl
  · simp only [logs]; exact .bind (sb _ _ _ _ _ _) fun _ => .bind (.test _) fun _ => .sample _
  · simp only [logs]; exact .bind (.sample _) fun _ => sh _ _ _ _
  · simp only [logs]; refine .read ?_; rintro K _ ⟨_, rfl⟩; rfl
  · simp only [logs, masksBy]
    refine .bind (.each fun j => .ite _ (hb m k.i j (.mask k.kid d (min k.i j) (max k.i j))
      ⟨min_eq_left min_le_max, max_eq_right min_le_max⟩) (.pure _)) fun _ => .read ?_
    rintro K _ ⟨_, rfl⟩; rfl
  · simp only [logs]
    exact .bind (hb m k.i j (.tag k.kid j k.i x) ⟨min_comm .., max_comm ..⟩) fun _ => .pure _
/-- A call on a key, from a state that holds the keys s. -/
theorem alike_key {m i j x} {p' : MidAct G x.Ans}
    (h : Alike g g' (Rekeyed s s') (up (own (.g (.pair (pairKey m s i j) x)))) p') :
    Alike g g' (Rekeyed s s') (withKey m i j x) p' := fun K K' hK F F' hB hF => by
  have := h K K' hK F F' hB hF
  rwa [← hK.1] at this

/-! ## Counts -/
section Counts
variable {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem calls_route {ρ : (x : Q) → Prog Q' R' (R x)} (hρ : ∀ x, Law.Calls o' (ρ x) (o x).toNat) {p : Prog Q R α} :
    ∀ {n}, Law.Calls o p n → Law.Calls o' (p.via ρ) n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun h b hb => ih b (h b hb)
  | ask x k ih => exact fun h => Law.calls_mono (calls_add (hρ x) fun r => ih r (h.2 r)) (by have := h.1; omega)
theorem back0 {p : Act σ R α} {f : α → Act σ R β} {a : ℕ} (hp : ACalls o p a) (hf : ∀ x, ACalls o (f x) 0) :
    ACalls o (p >>= f) a := hp.bind hf
theorem one_own (x : Own G) : ACalls (σ := σ) (R := Plain G) Sum.isRight (up (own x)) 1 := .up ⟨le_rfl, fun _ => trivial⟩
theorem one_pair (m : Mem G) (i j x) : ACalls (σ := σ) (R := Plain G) Sum.isRight (byPair m i j x) 1 := by
  unfold byPair; split_ifs <;> exact one_own _
/-- The calls of the oracles of Own in each part of the code. -/
theorem parts_hidden (A : Mat) (m : Mem G) : Parts (fun n _ p => ACalls Sum.isRight p n) (hiddenKeys A)
    ⟨1, 0, G.N + 1, 0, G.N + 1, G.N + 1, 1, 0, G.N, 1, 1⟩ m := by
  have sh (st x v) : ACalls Sum.isRight (shut m st x v) 1 := by
    unfold shut
    exact Factored.bind0 (.sample _) fun _ => back0 (one_own _) fun _ => back0 (.modify _) fun _ => .pure _
  have ea {f : Party G → MidAct G Share} (h : ∀ j, ACalls Sum.isRight (f j) 1) : ACalls Sum.isRight (each G.N f) G.N :=
    (ACalls.each h).mono (by omega)
  have sb (κ k r w sum) : ACalls Sum.isRight (shareBy byPair m κ k r w sum) (G.N + 1) := by
    unfold shareBy
    exact .bind (ea fun _ => .ite _ (one_pair _ _ _ _) ((ACalls.pure _).mono (by omega))) fun _ =>
      Factored.bind0 (.modify _) fun _ => one_pair _ _ _ _
  refine ⟨fun x => calls_H fun _ => ⟨le_rfl, fun _ => trivial⟩, fun y => calls_fips fun _ => ⟨le_rfl, fun _ => trivial⟩,
    fun _ _ => ?_, fun _ _ _ => trivial, sb, fun _ _ _ _ _ _ => ?_, fun _ => ?_, fun _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ => ?_, fun _ _ _ => one_pair _ _ _ _, fun _ _ _ _ => ?_⟩ <;> simp only [logs, masksBy]
  · rw [Nat.add_comm]
    exact Factored.bind0 (.sample _) fun _ => .bind (sh _ _ _) fun _ => back0 (ea fun _ => one_pair _ _ _ _) fun _ => .pure _
  · exact back0 (sb _ _ _ _ _) fun _ => back0 (.test _) fun _ => .sample _
  · exact Factored.bind0 (.sample _) fun _ => sh _ _ _
  · exact back0 (ea fun _ => .ite _ (one_pair _ _ _ _) ((ACalls.pure _).mono (by omega))) fun _ => back0 .get fun _ => .pure _
  · exact back0 (one_pair _ _ _ _) fun _ => .pure _
theorem step_hidden (rho A) (x : Call G) (s) : Law.Calls Sum.isRight ((step (hiddenKeys A) rho A x).run s) (2 * G.N + 8) :=
  Law.calls_mono (step_calls rho A x s (parts_hidden A s.1)) (by cases x <;> simp only [Costs.step] <;> omega)
end Counts
end Flurry.PairHide
