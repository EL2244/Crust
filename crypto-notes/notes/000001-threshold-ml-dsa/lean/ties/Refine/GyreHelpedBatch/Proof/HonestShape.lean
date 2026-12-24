import Refine.GyreHelpedBatch.Proof.EnginePlan
import GyreHelped.Engine.Witness.Relay.Batch
/-! # The order of the nodes of a batch, and their sizes -/
set_option maxRecDepth 8000
noncomputable section
namespace Refine.GyreHelpedBatch.Relay
open Rust Classical Finset Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine _root_.GyreHelped.Engine.Witness
open gyre_helped.wire (Abort)
open List (ofFn)

variable {κ : ℕ} {S α β : Type}
/-- The order in which a helper meets the nodes, after `n` pairs. In state 0 it may draw a coin, in state 1 it has drawn one, in
state 2 it has dealt, and in state 3 it has echoed its dealing. -/
def Fine : ℕ → ℕ → Plan κ S α → Prop
  | s, n, .deal r c k => s ≤ 1 ∧ n ≤ 2 ^ 28 ∧ r + c ≤ 2 ^ 24 ∧ Fine 2 n k
  | s, n, .take k => 2 ≤ s ∧ Fine 0 n k
  | s, n, .echo k => (s = 2 ∧ Fine 3 n k) ∨ (s ≤ 1 ∧ Fine 0 n k)
  | s, n, .show v k => s ≤ 1 ∧ ∀ o, o.length = v.length → Fine 0 (n + (v.map (·.pairs.length)).sum) (k o)
  | s, n, .list v k => s ≤ 1 ∧ v.length ≤ 64 ∧ ∀ ps, Fine 0 n (k ps)
  | s, n, .coin _ k => s = 0 ∧ ∀ r, Fine 1 n (k r)
  | s, _, .pass _ => s ≤ 1
  | s, _, .stop => s ≤ 1
  | _, _, .sealed .. => False
theorem Fine.ite {P : Prop} [Decidable P] {c d : Plan κ S α} {s n} (hc : Fine s n c) (hd : Fine s n d) : Fine s n (if P then c else d) := by
  split_ifs <;> assumption
variable [AddCommGroup S] [Module Fq S] {g : Geometry} {pub : (Fin g.κ → Fq) →ₗ[Fq] S} (hκ : 1 ≤ g.κ)
include hκ
theorem fine_coin {τ' : ℕ → S} {i t n} {k : Ext Fq → Plan g.κ S α} (hk : ∀ r, Fine 1 n (k r)) : Fine 0 n (coinPlan g τ' i t k) := by
  refine ⟨by omega, ?_, fun _ => ⟨rfl, hk⟩⟩
  rw [List.length_map, List.length_range, coinShares]
  exact (Nat.div_le_iff_le_mul_add_pred (by omega)).2 (by omega)
theorem fine_folds {τ' : ℕ → S} {last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α} (hl : ∀ n i F G H, Fine 1 n (last i F G H)) :
    ∀ fuel n f i len u v y, Fine 1 n (foldsTo g pub τ' last fuel f i len u v y)
  | 0, _, _, _, _, _, _, _ => le_rfl
  | fuel + 1, _, _, _, _, _, _, _ => Fine.ite
      ⟨le_rfl, fun _ _ => .inr ⟨by omega, fine_coin hκ fun _ => Fine.ite le_rfl (fine_folds hl fuel _ _ _ _ _ _ _)⟩⟩
      ⟨le_rfl, fun _ _ => .inr ⟨by omega, fine_coin hκ fun _ => Fine.ite le_rfl (hl _ _ _ _ _)⟩⟩
theorem fine_check (n : ℕ) (τ τ' : ℕ → S) (log) (a : α) {p} (hp : p ≤ 2 ^ 28) : Fine 0 p (check g pub n τ τ' log (.pass a)) := by
  have := checkCounts_le hκ (log.map (·.1.pairs.length)).sum
  simp only [check_to]
  unfold checkTo
  refine Fine.ite (Nat.zero_le _) ⟨by omega, hp, by omega, .inl ⟨rfl, by omega, .inr ⟨by omega, fine_coin hκ fun γ => fine_folds hκ ?_ _ _ _ _ _ _ _ _⟩⟩⟩
  exact fun _ _ _ _ _ => .inr ⟨le_rfl, rfl, fun _ => ⟨le_rfl, by simp, fun _ => Fine.ite (.inr ⟨by omega, Nat.zero_le _⟩) (Nat.zero_le _)⟩⟩
omit hκ in
theorem fine_circ {K : α → List (Show S × (Fin κ → Fq)) → Plan κ S β} (hK : ∀ a log p, p ≤ 2 ^ 28 → Fine 0 p (K a log)) {m : ℕ} :
    ∀ (c : Circ κ S α) log n p, c.Asks n → Few m c → p + n * m ≤ 2 ^ 28 → Fine 0 p (c.plan K log)
  | .ret a, log, _, p, _, _, h => hK a log p (by omega)
  | .ask v c, _, n, p, h1, h2, h => ⟨by omega, fun o ho => fine_circ hK (c o) _ _ _ (h1.2 o ho) (h2.2 o) (by
      have := pairs_le v h2.1
      have e : (n - v.length) * m + v.length * m = n * m := by rw [← Nat.add_mul, Nat.sub_add_cancel h1.1]
      omega)⟩
theorem fine_batch (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) {m} (h1 : c.Asks nC) (h2 : Few m c) (h : nC * m ≤ 2 ^ 28) :
    Fine 1 0 (batch g pub n nC τ τ' c) := by
  unfold batch
  split_ifs
  · exact le_rfl
  · exact ⟨le_rfl, by omega, by omega, le_rfl, fine_circ (fun a log p hp => fine_check hκ n τ τ' log a hp) c _ _ _ h1 h2 (by omega)⟩
omit hκ [AddCommGroup S] [Module Fq S]
attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows batch in
/-- On tapes of low degree a batch of `B` groups flows to its pass. -/
theorem flow_groups (hg : g.Ok) (B : ℕ) (A : Mat) (τ τ' : ℕ → Fq[X]) (h : ∀ x, (τ x).natDegree ≤ g.D₀) (h' : ∀ x, (τ' x).natDegree ≤ g.D₀)
    (cap : B * Circuit.size g.κ + B * Circuit.shows g.κ ≤ 2 ^ 24) (few : B * Circuit.shows g.κ * (23 * g.κ + 23) ≤ 2 ^ 28) :
    Flow g.M (fun _ => True) (batch g (lanePoly g.κ) (B * Circuit.size g.κ) (B * Circuit.shows g.κ) τ τ' (Circuit.groups (lanePoly g.κ) B A τ)) := by
  have hκ : g.κ ≤ 512 := by obtain ⟨h1, h2, h3, h4⟩ := hg; unfold Geometry.D₀ at h3; omega
  have hq : g.κ ≤ q := hκ.trans (by norm_num [q])
  have hD : g.κ - 1 ≤ g.D₀ := by unfold Geometry.D₀; omega
  let τ₀ : ℕ → Lo g.D₀ := fun x => ⟨τ x, mem_Lo.2 (h x)⟩
  let τ₀' : ℕ → Lo g.D₀ := fun x => ⟨τ' x, mem_Lo.2 (h' x)⟩
  have el : (Circuit.groups (loPub hD) B A τ₀).map (loLanes g.κ g.D₀) (fun o b => (o b).map (loLanes g.κ g.D₀)) =
      Circuit.groups LinearMap.id B A (toLanes g.κ ∘ τ) := by rw [Circuit.natural, lanes_loPub hD hq]; rfl
  have ev : (Circuit.groups (loPub hD) B A τ₀).map (Lo g.D₀).subtype (fun o b => (o b).map (Lo g.D₀).subtype) =
      Circuit.groups (lanePoly g.κ) B A τ := by rw [Circuit.natural]; rfl
  have hlog := log_length (Circuit.counts g.κ B LinearMap.id A (toLanes g.κ ∘ τ))
  have := flow_batch (g := g) hD hq hg.2.2.1 (B * Circuit.size g.κ) (B * Circuit.shows g.κ) τ₀ τ₀'
    (Circuit.groups (loPub hD) B A τ₀) (fun o b => (o b).map (Lo g.D₀).subtype) (fun o b => (o b).map (loLanes g.κ g.D₀))
    cap (by rw [el, hlog]; exact cap) (by
      rw [el]
      refine (pairs_le _ (Few.log (m := 23 * g.κ + 23) ?_)).trans ?_
      · unfold Circuit.groups
        exact Few.all fun _ => prepareBy_few _ _ _ A
      rw [hlog]
      exact few.trans (by norm_num))
  rw [ev] at this
  exact Flow.mono (fun _ _ => trivial) this
end Refine.GyreHelpedBatch.Relay
