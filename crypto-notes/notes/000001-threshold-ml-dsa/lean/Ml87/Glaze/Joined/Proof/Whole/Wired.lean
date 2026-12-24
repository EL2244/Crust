import Ml87.Glaze.Joined.Proof.Pruned
import Ml87.Glaze.Joined.Proof.Draws.Join
import Ml87.Glaze.Joined.Statement.Wired
-- A copy of `Glaze.Joined.Proof.Whole.Wired` at the constants of ML-DSA-87.
/-! # Theorem A and Corollary A1 on real messages, from their parts -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real
open Finset hiding image
open MoulinUnaided.EngineWire (Suite)
variable {Γ : Setting}

theorem pruned_same {τ : Testing} {S : Session Γ} (n : Numbers) (C) (A : Adversary (scheme₂ Γ τ S) (Forgery (types Γ))) : advantage₂ n C (pruned A) = advantage₂ n C A := by
  have e : Alike ((model₂ Γ τ S n.Qa n.Qs).game C ((model₂ Γ τ S n.Qa n.Qs).unapproved 0) (pruned A)) ((model₂ Γ τ S n.Qa n.Qs).game C ((model₂ Γ τ S n.Qa n.Qs).unapproved 0) A) :=
    Alike.bind_left (Alike.bind_right _ fun _ => (prune_alike _).serve_left _ _) _
  exact congrArg (fun μ : PMF Prop => (μ True).toReal) (congrArg (PMF.bind _) (funext fun s => congrArg _ (e.lawWith_eq _ s)))
attribute [local irreducible] solver in
/-- From the board over real messages down. -/
theorem down (hE : ToSession) (hW : Boarded) [Cap] {C} {Φ : Suite (setup Γ C)} {r} {n : Numbers} {U : PieceSet Γ.ρ} (j)
    {A : Adversary (scheme₂ Γ realTest (wired Φ r)) (Forgery (types Γ))} (sp : Γ.Specified n) (sub : C ⊆ U.1) (c : Counted₂ n.unnamed.extracted A) (cap : n.total ≤ 2 ^ 180)
    (room : 128 * n.qM ≤ Cap.R) : let n' := n.unnamed.extracted; let B := solver n'.delayed C U j (reduce (pruned A))
    advantage₂ n C A ≤ total n' (pruned A) (128 * n.qM) (32 * n.qM) (n'.delayed.boarded Γ.ρ (hardness U B)) ∧ ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * n.Qa) := by
  intro n' B
  have moves (x) : (pruned A x).Calls (!·.isOracle) (32 * n.qM) := prune_calls (c x).2
  have sends : Sends (pruned A) (128 * n.qM) (32 * n.qM) := ⟨room, fun x => ⟨(moves x).of_le fun y h => (by cases y <;> first | rfl | cases h),
    ((moves x).of_le fun y h => (Bool.and_eq_true_iff.1 h).1).mono (by omega)⟩⟩
  obtain ⟨a₂, c₂⟩ := hE Γ realTest C Φ r n.unnamed.extracted (pruned A) _ _ sp.lines (few_of sp.lines.1 sub) sends
  obtain ⟨a₃, c₄⟩ := hW Γ n.unnamed.extracted.delayed C U j _ ⟨sp.lines, sp.rotation, sp.dealer, sp.covers, sp.figures, sp.caps⟩ sub
    (c₂ fun x => ⟨(prune_calls (c x).1).law, (moves x).law⟩) ((total_calls n).trans cap)
  simp only [B, n']
  have mono {x y : ℝ} (h : x ≤ y) : total n.unnamed.extracted (pruned A) (128 * n.qM) (32 * n.qM) x ≤ total n.unnamed.extracted (pruned A) (128 * n.qM) (32 * n.qM) y :=
    add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (zero_le_one.trans (one_le_factor r))) _) _
  exact ⟨(((same n n.unnamed.extracted _ rfl rfl).trans (pruned_same ..).symm).trans_le a₂).trans (mono ((same _ n.unnamed.extracted.delayed _ rfl rfl).trans_le a₃)),
    fun o k => Law.calls_mono (c₄ o k) (by have := total_calls n; rw [show n.unnamed.extracted.delayed.Qa = n.Qa from rfl]; omega)⟩
attribute [local irreducible] solver in
theorem secure_of (hB : ToBoard) (hO : Ordered) (hE : ToSession) (hW : Boarded) : Secure := by
  intro _ Γ oneKey d C Φ r n U j A sp sub c cap room n' A' B
  obtain ⟨a₁, c₁⟩ := hB Γ _ oneKey d n C A sp.lines sp.dealer sp.rotation rfl (hO Γ C Φ r) (few_of sp.lines.1 sub) c
  obtain ⟨a₂, c₂⟩ := down hE hW j sp sub c₁ cap room
  exact ⟨a₁.trans ((add_comm ..).trans_le (add_le_add_right a₂ _)), c₂⟩
attribute [local irreducible] solver in
theorem withCode_of (hB : Sampled) (hO : Ordered) (hE : ToSession) (hW : Boarded) (hT : TrialFigures) (hL : ListSound) (hN : SpecNearHaar) (hF : Figured) (hH : Heavy.Specifies) : WithCode := by
  intro _ ρ row L ok cut more reciprocal root starts Γ oneKey d C Φ r R Qa Qs q qM U j A n rate sub c qa qs cap room n' A'
  have sp := specified hL hN hF hH row ok cut more q qM rate qa qs
  have p := in_print hT sp cap (hardness U (solver n'.delayed C U j (reduce A')))
  have name : 0 ≤ nameLoss n := by unfold nameLoss; positivity
  obtain ⟨a₁, c₁⟩ := hB Γ _ _ oneKey d n C A (2⁻¹ ^ 209) 16384 _ _ sp.lines sp.dealer sp.rotation rfl (hO Γ C Φ r) (few_of sp.lines.1 sub) c (by positivity) (by norm_num)
    (price_nonneg (2 ^ (-44.4 : ℝ))) ⟨fun t _ => coded_near sp.lines starts t, testPriced.1 _ (2⁻¹ ^ 94) (by positivity) testMeets⟩
  have a₂ := (down hE hW j sp sub c₁ cap room).1
  have up {a m p t e f k b i w : ℝ} (h₁ : a ≤ t + e + f * (k + b) + w) (h₂ : m + p + b ≤ i) (h₃ : 1 ≤ f) (h₄ : 0 ≤ m) (h₅ : 0 ≤ p) :
      a + p ≤ t + e + f * (k + 0) + w - e + e + f * i := by nlinarith
  have a := a₁.trans (add_le_add_right (redrawn_mono (by norm_num) (add_nonneg ENNReal.toReal_nonneg (proofLoss_nonneg ..))
    ((up a₂ p (one_le_factor r) name (proofLoss_nonneg ..)).trans (le_max_right (2⁻¹ ^ 192) _))) _)
  refine (a.trans (add_le_add_right (samplerFigures n qa (ρ.N - #C) ((Nat.sub_le ..).trans (OnLines.narrow sp.lines).2.2) _ (le_max_left ..)).1 _)).trans_eq ?_
  rw [← add_assoc, ← add_assoc]; rfl
theorem strictWithCode_of (h : WithCode) : StrictWithCode := by
  intro _ ρ row L ok cut more reciprocal root starts Γ oneKey d C Φ r R Qa Qs q qM U j A n rate sub c qa qs cap room n' A'
  obtain ⟨e, m⟩ := swapsDrawn Γ _ _ oneKey d n C A
  exact e.trans_le (h ρ row L ok cut more reciprocal root starts oneKey d C Φ r R Qa Qs q qM U j _ rate sub (m c) qa qs cap room)

end Glaze.Game.Joined.OnEngine.Wire
