import Quantum.Weak.Proof.Ends
import Quantum.Puncture.Witness.Examples
/-! # A weak test between the full test and none, and a set that the game shows -/
noncomputable section
namespace Quantum.Weak.Witness
open Classical Common Matrix Reset Puncture Puncture.Witness
open Textbook (M pr Alg pr_nonneg)
open Textbook.Witness (spot)
open scoped ENNReal

/-- One quantum query on eight points in uniform superposition, with one point marked. A weak test with pass w finds with
chance (1 - w²)/8: 1/8 for the full test of the semi-classical lemma, and 0 for no test. -/
def Interpolates : Prop := let L := game spot false Bool
  Fits L .closed probe (fun _ => true) (fun _ => true) (fun _ => true) 0 1 1 0 ∧
  ∀ w : ℝ, 0 ≤ w → w ≤ 1 → found L .closed () probe (fun w x => x ∈ spot.S w) none' w = (1 - w ^ 2) / 8
/-- The set's test reads the game's state. The state holds a secret point and whether it was exposed, and the player asks for
it and then calls it. A set that the state moves, the secret until its exposure, gives no find, while the same secret as a set
that ignores the exposure is found for certain, though each point is the secret with chance 1/8. So Thin needs a set that the
game does not read, and a proof that exposes secrets needs sets that move. -/
def Shown : Prop := let L := exposing false
  Fits L .closed late Option.isSome Option.isSome (fun _ => true) 0 0 0 1 ∧
  calls L .closed () late unexposed none' 1 = 0 ∧ calls L .closed () late (fun s x => x = some s.1) none' 1 = 1 ∧
  ∀ x : Option (Fin 8), pr (unif (Fin 8)) (fun w => x = some w) ≤ 1 / 8
def Claim : Prop := Interpolates ∧ Shown

variable {I Q α α' : Type} {R : Q → Type} {L : Layer I R α Unit (fun _ : Empty => Unit) α'} {A : Attacker I Q R α} {o c a k q d n}
/-- The chance of an outcome of the tested run, from its form after each first step. -/
theorem tested_eq (F : Sits L .closed A o c a k q d n) {W : Type} (p : PMF W) (y : W → I × L.σ) (hp : L.first () = y <$> Common.sample p)
    (hit stop : L.σ → Q → Prop) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (V : Verdict α' → Prop) (φ : W → ℝ≥0∞)
    (h : ∀ g u e, fm (tab .closed g) (sure .closed g) (weak L.host L.last hit stop w (A.tree (y u).1) (y u).2) (Textbook.ind V)
      A.start e = φ u) :
    chance L .closed () (tested L A hit stop w) V = (avg p φ).toReal := by
  have at' (g e) : (⟨(tested L A hit stop w).shadow (), Textbook.ind V⟩ : Term _ L.V).at .closed g e = avg p φ := by
    rw [at_weak F hit stop h0 h1, first, hp]
    exact (tsum_bind_mul' _ _ _).trans (tsum_congr fun u => congrArg _ ((tsum_pure_mul' _ _).trans (h g u e)))
  have le := lift Env.closed L.ν (∅ : Finset Unit) ⟨(tested L A hit stop w).shadow (), Textbook.ind V⟩ (fun _ => ⟨.ret (), 0⟩) 0 0
    (avg p φ) fun g e => by simp [at']
  have ge := lift Env.closed L.ν ({()} : Finset Unit) ⟨.ret (), 0⟩ (fun _ => ⟨(tested L A hit stop w).shadow (), Textbook.ind V⟩) 1
    (avg p φ) 0 fun g e => by rw [Finset.sum_singleton, at']; simp [Term.at]
  simp only [Finset.sum_empty, Finset.sum_singleton, add_zero, zero_add, Pi.one_apply, one_mul] at le ge
  rw [← le_antisymm le (le_add_self.trans ge), val_pr, ENNReal.toReal_ofReal (pr_nonneg _ _)]; rfl

theorem interpolates : Interpolates := by
  unfold Interpolates
  intro L
  have fit : Sits L .closed probe (fun _ => true) (fun _ => true) (fun _ => true) 0 1 1 0 :=
    ⟨Hiding.Wit.probe_meets fun x => ⟨rfl, one_pos, fun _ => trivial⟩, fun x w _ => ⟨.ret (spot.F false w x), trivial, rfl⟩, fun x => x.elim⟩
  refine ⟨fit.fits, fun w h0 h1 => ?_⟩
  have form (g) (u : Fin 8) (e) : fm (tab .closed g) (sure .closed g) (weak L.host L.last (fun w x => x ∈ spot.S w) none' w
      (probe.tree ()) u) (Textbook.ind (· = Verdict.found true)) probe.start e = .ofReal (1 - w ^ 2) * .ofReal (1 / 8) := by
    have c : cut (S := Hiding.Wit.regs 8) (Meets (· ∈ spot.S u) {0} Hiding.Wit.single) (Hiding.Wit.vec (Hiding.Wit.flat 8)) =
        Hiding.Wit.vec (Hiding.Wit.mix u 0 1) := funext fun z => by
      have : Meets (S := Hiding.Wit.regs 8) (· ∈ spot.S u) {0} Hiding.Wit.single z ↔ z.1 0 = u :=
        ⟨fun ⟨v, _, x, k, e, hx⟩ => by cases e; rw [Subsingleton.elim 0 v]; exact hx, fun h => ⟨0, by simp, _, _, rfl, h⟩⟩
      simp only [cut, this, Hiding.Wit.vec, Hiding.Wit.mix, Hiding.Wit.flat]; split_ifs <;> simp
    have m : mass (Hiding.Wit.vec (Hiding.Wit.mix u 0 1)) = 1 / 8 := by
      rw [Hiding.Wit.mass_vec, Finset.sum_eq_single u (fun x _ hx => by simp [Hiding.Wit.mix, hx]) (by simp)]
      simp [Hiding.Wit.mix]
    refine (fm_weak_layer _ _ _ _ (by nlinarith) _ _ _ _ _ _ _ _ _).trans ?_
    have k0 (ψ') : fm (tab .closed g) (sure .closed g) (weak L.host L.last (fun w x => x ∈ spot.S w) none' w
        (Hiding.Wit.last (Hiding.Wit.vec (Hiding.Wit.flat 8)) (· = 1)) u) (Textbook.ind (· = Verdict.found true)) ψ' e = 0 := by
      unfold fm
      simp [Hiding.Wit.last, weak, L, Puncture.game, Tree.form, Textbook.ind]
    simp only [Textbook.ind, if_true, one_mul, M]
    erw [c, m]
    exact (congrArg (· + _) (k0 _)).trans (zero_add _)
  have := tested_eq fit spot.ω (fun u => ((), u)) rfl _ none' h0 h1 (· = Verdict.found true) _ form
  refine this.trans ?_
  rw [avg_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by nlinarith), ENNReal.toReal_ofReal (by norm_num)]
  ring

theorem shown : Shown := by
  unfold Shown
  intro L
  have pw : Law.Pointwise Option.isSome (Sum.elim (fun _ : Empty => true) fun _ => true) 0 L.host := fun
    | none, _, h => by simp at h
    | some x, s, _ => ⟨.ret _, trivial, rfl⟩
  have one : mass (Wit.first 1) = 1 := Wit.mass_first (by norm_num)
  have f1 : Sits L .closed late Option.isSome Option.isSome (fun _ => true) 0 0 0 1 :=
    ⟨⟨one, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩, pw, fun x => x.elim⟩
  refine ⟨f1.fits, ?_, ?_, fun x => ?_⟩
  · refine (tested_eq f1 (unif (Fin 8)) (fun w => ((), w, false)) rfl _ none' zero_le_one le_rfl (· = Verdict.found false)
      (fun _ => 0) fun g w e => ?_).trans (by rw [avg_const]; simp)
    simp [late, weak, unexposed, L, exposing, fm_ret, Textbook.ind]
  · refine (tested_eq f1 (unif (Fin 8)) (fun w => ((), w, false)) rfl _ none' zero_le_one le_rfl (· = Verdict.found false)
      (fun _ => 1) fun g w e => ?_).trans (by rw [avg_const]; simp)
    simp [late, weak, L, exposing, fm_ret, M, one, Textbook.ind]
  · rcases x with _ | v
    · simp only [reduceCtorEq, Textbook.pr_eq]
      have : avg (unif (Fin 8)) (Textbook.ind fun _ => False) = 0 := by simp [avg, Textbook.ind]
      rw [this]; norm_num
    · have : (fun w : Fin 8 => some v = some w) = (· = v) := funext fun w => by simp [eq_comm]
      rw [this, Textbook.Witness.pr_point v]; norm_num
theorem witnesses : Claim := ⟨interpolates, shown⟩
end Quantum.Weak.Witness
