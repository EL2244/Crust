import Gyre.Engine.Witness.Winnable
import Gyre.Engine.Witness.Wider
/-! # Control: a group of `f + 1` members shows a member's local value -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset Progress
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p}

/-- What the adversary reads of the pad of `i` and `j`, with the sign that `j` gives it. -/
def readPad (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (g : Oracle p) (s : State p) (sid : Sid p) (W : View p)
    (G : Finset (Party p)) (v : ℕ) (j i : Party p) : Fq :=
  let y := (go H E ω g (call (.pad (sid, W, G, v, min i j, max i j))) s).1.getD 0 0
  if j < i then y else -y
/-- Control: in the group of one honest member and the corrupt parties, the adversary reads each pad, so the part gives the value. -/
theorem small_group (hp : p.Ok) (g : Oracle p) (s : State p) (sid : Sid p) (W v) {j : Party p} (hj : j ∉ p.C) (x : Fq) :
    #(insert j p.C) ≤ p.f + 1 ∧ x = (weight (insert j p.C) j)⁻¹ *
      (val g (part sid W (insert j p.C) j v x) - ∑ i ∈ p.C, readPad H E ω g s sid W (insert j p.C) v j i) := by
  set G : Finset (Party p) := insert j p.C with hG
  refine ⟨by rw [hG, card_insert_of_notMem hj]; have := hp.2.2.2; omega, ?_⟩
  have hw : weight G j ≠ 0 := prod_ne_zero_iff.2 fun i hi => mul_ne_zero (point_ne_zero hp.1 i)
    (inv_ne_zero (sub_ne_zero.2 fun e => ne_of_mem_erase hi (point_injective hp.1 e)))
  have : ∑ i ∈ p.C, readPad H E ω g s sid W G v j i = pads g sid W G v j := by
    rw [pads, show G.erase j = p.C from erase_insert hj]
    refine sum_congr rfl fun i hi => ?_
    have k : min i j ∈ p.C ∨ max i j ∈ p.C := by rcases le_total i j with h | h <;> simp [h, hi]
    have : (go H E ω g (call (.pad (sid, W, G, v, min i j, max i j))) s).1 = [padVal g (sid, W, G, v, min i j, max i j)] := by
      rw [go_call]
      simp only [Progress.host, answer]
      rw [if_pos (k.imp .inl .inl)]; rfl
    simp only [readPad, this, List.getD_cons_zero, signed]
  rw [this, val_part, add_sub_cancel_right, inv_mul_cancel_left₀ hw]
/-- Twin: a group of `2f + 1` holds a second honest member. While the batch has not disclosed, the adversary cannot read their pad, and
a change of that pad alone moves the part to any value. -/
theorem large_group (hp : p.Ok) (hf : 0 < p.f) (g : Oracle p) (s : State p) (sid : Sid p) (W v) {G : Finset (Party p)}
    (hG : #G = 2 * p.f + 1) {j : Party p} (hj : j ∉ p.C) (hs : ∀ i, (i, sid) ∉ s.disclosed) (x y : Fq) : ∃ i ∈ G.erase j,
    (go H E ω g (call (.pad (sid, W, G, v, min i j, max i j))) s).1 = [] ∧
    ∃ g' : Oracle p, (∀ z, z ≠ .inr (.inr (sid, W, G, v, min i j, max i j)) → g' z = g z) ∧ val g' (part sid W G j v x) = y := by
  obtain ⟨i, hi, hC⟩ : ∃ i ∈ G.erase j, i ∉ p.C := by
    by_contra h
    push Not at h
    have := card_le_card (show G.erase j ⊆ p.C from h)
    have := pred_card_le_card_erase (s := G) (a := j)
    have := hp.2.2.2
    omega
  refine ⟨i, hi, ?_, ?_⟩
  · rw [go_call]
    simp only [Progress.host, answer]
    rw [if_neg]; · rfl
    rcases le_total i j with h | h <;> simp [h, hC, hj, hs]
  let z : Empty ⊕ Ask p := .inr (.inr (sid, W, G, v, min i j, max i j))
  let d := y - val g (part sid W G j v x)
  refine ⟨Function.update g z (padVal g (sid, W, G, v, min i j, max i j) + if j < i then d else -d), fun z' h => Function.update_of_ne h _ _, ?_⟩
  have e : y = val g (part sid W G j v x) + d := by simp [d]
  rw [e, val_part, val_part, add_assoc, pads, pads, ← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi]
  have same : ∀ a ∈ (G.erase j).erase i, padVal (Function.update g z (padVal g (sid, W, G, v, min i j, max i j) + if j < i then d else -d))
      (sid, W, G, v, min a j, max a j) = padVal g (sid, W, G, v, min a j, max a j) := fun a ha => by
    refine Function.update_of_ne (fun e => ne_of_mem_erase ha ?_) _ _
    simp only [z, Sum.inr.injEq, Prod.mk.injEq, true_and] at e
    have h1 := ne_of_mem_erase (mem_of_mem_erase ha)
    have h2 := ne_of_mem_erase hi
    rcases le_total a j with h | h <;> rcases le_total i j with h' | h' <;> simp_all
  rw [sum_congr rfl fun a ha => by rw [same a ha]]
  have : padVal (Function.update g z (padVal g (sid, W, G, v, min i j, max i j) + if j < i then d else -d))
      (sid, W, G, v, min i j, max i j) = padVal g (sid, W, G, v, min i j, max i j) + if j < i then d else -d := Function.update_self ..
  rw [this]
  unfold signed
  split <;> ring
/-- The strong game can be won too. -/
theorem winnable_strong (H E) : ∃ m NG, 0 < (World.plain H E).Pr (Strong.game H E NG 0 (searcher H E (honest four) m)) :=
  (winnable_four H E).imp fun _ h => h.imp fun _ h => h.trans_le (strong_wider roomy_four.ok _ _ _)
end Gyre.Engine.Witness
