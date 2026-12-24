import Rime.BoundSessions.Proof.Agreement.KeyCountGame
import Rime.BoundSessions.Proof.Agreement.KeyDrawWorth
import Rime.BoundSessions.Proof.KeyGeneration.DrawKeyed
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Cost Cost.le Fit Hop calls cost_call cost_ite cost_pure width work)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Caller Cell Cell.Ans Cell.law Low Op Op.isOra W answer_calls)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.Keygen.Couple (KCall KTab earlyHost every fresh isAsk lateGen lateHost)
end Rime.BoundSessions.Agreement.Keygen.Couple
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.BoundSessions.Keygen.Couple (Route ask_low early late lawOf through)
end Rime.BoundSessions.Agreement.Keygen.Couple
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ} {X : Type} {Y : X → Type}
variable (ν : (x : X) → PMF (Y x))
theorem keyed_hop (tl : Tools) [∀ x, Countable (Y x)] (fit : Fit T C' ld w) (c : Event) {lv : ℕ} (l : lv < 5) (ρ : Bool → Route T Y)
    (one : ∀ z k, Weigh isAsk k (ρ true (.inl z)) (max k 1)) (few : ∀ b z, Law.Calls (onBelow isAsk) (ρ b z) 1) (B : Caller T) (v : Gains) (M : ℕ) (hv : v.Bounds Op.isOra B)
    (hs : Sends Op.isOra B M) :
    Hop v (calls G w M) (worth₂ C' ld c lv (early ν (ρ true)) (early ν (ρ false)) (fun _ => none, (), fun _ => none) B).toReal
      (worth₂ C' ld c lv (late ν (ρ true)) (late ν (ρ false)) (fun _ => none, [], fun _ => none) B).toReal G.W.qRun G.W.qRun 512 := by
  let L := routed C' ld c lv (lawOf T) ρ
  let o' : KCall G X → Bool := isAsk
  have pr : L.Profile Op.isOra o' fun k => max k 1 := routed_profile C' ld c fun s z k => by
    rw [ask_low C' ld l]; exact weigh_mono (weigh_bind (m := 0) (one z k) fun _ => trivial) le_rfl
  have cut {α : Type} {p : Low T α} (b) (e : Law.Calls (fun _ => true) p (work G w)) : Law.Calls (onBelow o') (p.via (ρ b)) (work G w) := by
    have := calls_via (c' := onBelow o') (k := 1) e fun z => few b z
    rwa [one_mul] at this
  have ow : L.Own Op.isOra (onBelow o') B (calls G w M) := (tl.owns _ _ _ _ _ _ _ _ L _ _ B M hs).1 (fun _ => True) _
    ⟨fun _ _ _ => trivial, fun x s _ _ => spends_of (cut _ (answer_calls fit lv x s)) (leaves_true _), fun a s _ => cut _ (by
      refine Cost.le (cost_ite (cost_pure _) (cost_ite (m := 14) (cost_pure _) ?_)) (by simp only [work]; have := Nat.one_le_pow 2 (G.width + 1) (by omega); omega)
      split
      · exact cost_verdict (fun _ => cost_call _) ..
      · exact (cost_pure _).le (Nat.zero_le _))⟩
  have k := tl.keyed Dig (Fin G.W.qRun) X Y (every G X) ν G.W.qRun (L.run B) (v.under (fun k => max k 1) (calls G w M)) (fun _ => by simp) (by
    convert (tl.passes _ _ _ _ _ _ _ _ L _ o' _ pr).1 ⟨fresh T 0⟩ B v _ ow hv using 2 with x; cases x <;> rfl)
  have card : (Fintype.card Dig : ℝ) = 2 ^ 512 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  simp only [Gains.under, card, Fintype.card_fin, max_self, zero_add, one_mul] at k
  have e := routed_worth C' ld c lv (lawOf T) ρ (Keyed.Cell.law ν) earlyHost () B
  have e' := routed_worth C' ld c lv (lawOf T) ρ (Keyed.Cell.law ν) lateHost [] B
  have a : Keyed.early (every G X) ν = Hop.box (Keyed.Cell.law ν) () (earlyHost (G := G)) fun _ => True := by
    unfold Keyed.early; congr; funext x s; cases x <;> rfl
  have b : Keyed.late (every G X) ν = Hop.box (Keyed.Cell.law ν) [] (lateHost (G := G)) fun _ => True := by
    unfold Keyed.late; congr; funext x s; cases x <;> simp only [lateHost, lateGen] <;> split <;> simp only [*]
  unfold Hop; rw [← e, ← e', ← a, ← b]; generalize (2 : ℝ) ^ 512 = y at k ⊢; exact k
end Rime.BoundSessions.Agreement.Keygen.Couple
