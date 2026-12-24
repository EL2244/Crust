import Refine.GyreHelpedBatch.Witness.PlayStep
import Refine.GyreHelpedBatch.Proof.Play.BatchShape
import GyreHelped.Engine.Witness.RunCircuit
/-! # The order and the sizes of the nodes of a batch of one group -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg Own KeyDone KeyEnd DrawsKey Off relayKey)
open Refine.GyreHelped.Witness (Can)
variable {c : Scene} {O : Oracles} {key : Keys c} {α β : Type}

/-- The nodes follow one another as the rounds of a helper need, and their sizes are small. The mode is 0 after a message, 1 after a
coin, 2 after a dealing and 3 after an echo, and `P` counts the pairs shown. -/
def Nice {κ : ℕ} {S γ : Type} : Plan κ S γ → ℕ → ℕ → Prop
  | .deal r s k, m, P => m ≠ 2 ∧ P ≤ 2 ^ 28 ∧ r ≤ 2 ^ 20 ∧ s ≤ 2 ^ 20 ∧ Nice k 2 P
  | .take k, m, P => (m = 2 ∨ m = 3) ∧ Nice k 0 P
  | .echo k, _, P => Nice k 3 P
  | .show v k, m, P => m ≠ 2 ∧ v.length ≤ 2 ^ 20 ∧ ∀ o, o.length = v.length → Nice (k o) 0 (P + (v.map (·.pairs.length)).sum)
  | .list v k, m, P => m ≠ 2 ∧ v.length ≤ 64 ∧ ∀ ps, Nice (k ps) 0 P
  | .coin _ k, m, P => (m = 0 ∨ m = 3) ∧ ∀ r, Nice (k r) 1 P
  | .pass _, m, _ => m ≠ 2
  | _, _, _ => True
section
variable {S γ : Type} [AddCommGroup S] [Module Fq S] {g : Geometry} (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (hκ : 1 ≤ g.κ)
include hκ
theorem nice_coin (τ' : ℕ → S) (i t) {k : Ext Fq → Plan g.κ S γ} {P} (h : ∀ r, Nice (k r) 1 P) : Nice (coinPlan g τ' i t k) 3 P := by
  refine ⟨by decide, ?_, fun _ => ⟨.inl rfl, h⟩⟩
  rw [List.length_map, List.length_range, coinShares]
  exact Nat.div_le_of_le_mul (by omega)
theorem nice_fold (τ' : ℕ → S) (f K lo a b i len u v z) {k : _ → _ → _ → _ → _ → Plan g.κ S γ} (hK : K ≤ 16) (P)
    (h : ∀ i r u v z P, Nice (k i r u v z) 1 P) : Nice (fold g pub τ' f K lo a b i len u v z k) 1 P := by
  refine ⟨by decide, ?_, fun o _ => nice_coin hκ _ _ _ fun r => ?_⟩
  · rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 16 fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact List.length_ofFn.le).trans ?_
    have := List.length_filter_le (fun x => decide (x ≠ K)) (List.range' lo (2 * K + 1 - 2 * lo))
    simp only [List.length_map, List.length_range', smul_eq_mul] at this ⊢
    omega
  · by_cases n : IsNode lo (2 * K + 1 - 2 * lo) r
    · rw [if_pos n]; trivial
    · rw [if_neg n]; exact h ..
theorem nice_folds (τ' : ℕ → S) {last : _ → _ → _ → _ → Plan g.κ S γ} (hl : ∀ i F G H P, Nice (last i F G H) 1 P) (fuel f i len u v z P) :
    Nice (foldsTo g pub τ' last fuel f i len u v z) 1 P := by
  induction fuel generalizing f i len u v z P with
  | zero => trivial
  | succ n ih =>
    unfold foldsTo
    split_ifs
    · exact nice_fold pub hκ _ _ _ _ _ _ _ _ _ _ _ le_rfl _ fun _ _ _ _ _ _ => ih ..
    · exact nice_fold pub hκ _ _ _ _ _ _ _ _ _ _ _ (by omega) _ fun _ _ _ _ _ _ => hl ..
omit hκ in
theorem schedule_small (fuel len : ℕ) : (scheduleTo fuel len).length ≤ fuel ∧ ∀ K ∈ scheduleTo fuel len, K ≤ 16 := by
  induction fuel generalizing len with
  | zero => simp [scheduleTo]
  | succ n ih =>
    unfold scheduleTo
    split_ifs
    · exact ⟨Nat.succ_le_succ (ih _).1, fun K hK => (List.mem_cons.1 hK).elim (·.le) ((ih _).2 K)⟩
    · exact ⟨by simp, fun K hK => by rw [List.mem_singleton.1 hK]; omega⟩
theorem counts_small (pairs : ℕ) : (checkCounts g.κ pairs).1 ≤ 2 ^ 20 ∧ (checkCounts g.κ pairs).2 ≤ 2 ^ 20 := by
  obtain ⟨h1, h2⟩ := schedule_small 8 pairs
  have a : (((scheduleTo 8 pairs).dropLast.map fun K => 2 * K - 2).sum) ≤ 8 * 32 := by
    refine (List.sum_le_card_nsmul _ 32 fun x hx => ?_).trans (by simp; omega)
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hx
    have := h2 K (List.mem_of_mem_dropLast hK); omega
  have b : ((scheduleTo 8 pairs).getLast?.map (2 * ·)).getD 0 ≤ 32 := by
    cases e : (scheduleTo 8 pairs).getLast? with
    | none => simp
    | some K => have := h2 K (List.mem_of_getLast? e); simp; omega
  have d : coinShares g.κ ≤ 16 := Nat.div_le_of_le_mul (by omega)
  have e : ((scheduleTo 8 pairs).length + 1) * coinShares g.κ ≤ 9 * 16 := Nat.mul_le_mul (by omega) d
  simp only [checkCounts, schedule_min]; omega
theorem nice_batch {n nC m : ℕ} (τ τ' : ℕ → S) (x : Circ g.κ S γ) (hn : n ≤ 2 ^ 20) (hC : nC ≤ 2 ^ 20) (asks : x.Asks nC)
    (few : Engine.Witness.Few m x) (hm : nC * m ≤ 2 ^ 28) : Nice (batch g pub n nC τ τ' x) 0 0 := by
  have plan (x : Circ g.κ S γ) (log k P) (hk : k ≤ 2 ^ 20) (asks : x.Asks k) (few : Engine.Witness.Few m x) (hP : P + k * m ≤ 2 ^ 28) :
      Nice (x.plan (fun a log => check g pub n τ τ' log (.pass a)) log) 0 P := by
    induction x generalizing log k P with
    | ask v f ih =>
      obtain ⟨h1, h2⟩ := asks
      refine ⟨by decide, by omega, fun o ho => ih o _ (k - v.length) _ (by omega) (h2 o ho) (few.2 o) ?_⟩
      have := Engine.Witness.pairs_le v few.1
      have e : k * m = v.length * m + (k - v.length) * m := by rw [← Nat.add_mul]; congr 1; omega
      omega
    | ret a =>
      show Nice (check g pub n τ τ' log (.pass a)) 0 P
      simp only [check_to]
      unfold checkTo
      dsimp only
      split_ifs
      · trivial
      · refine ⟨by decide, by omega, (counts_small hκ _).1, (counts_small hκ _).2, .inr rfl,
          nice_coin hκ _ _ _ fun _ => nice_folds pub hκ _ (fun i F G H P => ?_) ..⟩
        unfold lastOpen
        refine ⟨.inr rfl, fun δ => ⟨by decide, by simp, fun ps => ?_⟩⟩
        dsimp only
        split_ifs
        · exact (by decide : 3 ≠ 2)
        · trivial
  unfold batch
  split_ifs
  · trivial
  · exact ⟨by decide, by omega, hn, hC, .inl rfl, plan x [] nC 0 hC asks few (by omega)⟩
end
attribute [local irreducible] Circuit.prepareBy Engine.Witness.Few in
theorem groups_few {κ : ℕ} {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin κ → Fq) →ₗ[Fq] S) (B A τ) :
    Engine.Witness.Few (23 * κ + 23) (Circuit.groups pub B A τ) := by
  unfold Circuit.groups Circuit.prepare
  exact Engine.Witness.Few.all fun b => Engine.Witness.prepareBy_few pub (fun i => τ (Circuit.place κ B b i)) (fun _ => Circuit.charStep) A
attribute [local irreducible] Nice batch Circuit.size Circuit.shows Circ.Asks Engine.Witness.Few Circuit.groups in
theorem nice_skel (c : Scene) : Nice (skel c 1) 0 0 := by
  obtain ⟨-, ⟨b1, b2, b3, b4⟩, ⟨-, c2⟩, -⟩ := c.valid
  have h1 : Circuit.size c.k ≤ 134872 := by rw [Circuit.size_eq]; split_ifs <;> norm_num
  have h2 : Circuit.shows c.k ≤ 136408 := by rw [Circuit.shows_eq]; split_ifs <;> norm_num
  unfold skel
  refine nice_batch (g := c.g) (m := 23 * c.k + 23) _ b1 _ _ _ (by omega) (by omega) (Circuit.counts _ _ _ _ _) ?_ ?_
  · exact groups_few _ _ _ _
  · calc 1 * Circuit.shows c.k * (23 * c.k + 23) ≤ 136408 * (23 * 33 + 23) := by gcongr <;> omega
      _ ≤ 2 ^ 28 := by norm_num
end Refine.GyreHelpedBatch.Play.Witness
