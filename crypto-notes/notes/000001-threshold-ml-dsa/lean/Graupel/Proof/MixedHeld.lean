import Quantum.Proof.BaseForm
import Quantum.Proof.BaseServe
import Quantum.Proof.RangeDepthCount
import Quantum.Proof.RangeDepthRotStep
import Quantum.Proof.RangeDepthWalkAlg
import Quantum.Proof.WalkDefs
open Compressed Quantum.Deep
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset Matrix Function
namespace Graupel.Proof.Mixed
open Common.Walk Quantum
open Quantum.Deep (len rot On Ideal genR genI iota emb actF actR actI Local Good Addr Joint)
variable {B C Y U A O : Type} [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U] [Fintype A] [Fintype O]

def st (Ψ : Joint B C Y U A) : St (B × (A → U)) C Y := fun b h => Ψ b.1 (h, b.2)
def held (Rc : Compressed.DB C Y) (Ψ : Joint B C Y U A) : Deep.Real B C Y U A → ℂ := fun i => Compressed.comp (angle Rc) (st Ψ (i.1, i.2.2)) i.2.1
def free (Rc : Compressed.DB C Y) : Finset C := {c | Rc c = none}
def gap (a : C → Y → A) (Rc : Compressed.DB C Y) (Ψ : Joint B C Y U A) (ω : Deep.Ideal B C Y U → ℂ) : ℝ := len (held Rc Ψ - iota a *ᵥ ω)
theorem held_eq (Rc : Compressed.DB C Y) (Ψ : Joint B C Y U A) : rot (genR fun _ => free Rc) (-(Real.pi / 2)) *ᵥ emb Ψ = held Rc Ψ := by
  have key := Deep.Rot.flow (Deep.Walk.genR_skew (B := B) (Y := Y) (U := U) (A := A) fun _ => free Rc) (c := 0)
    (v := fun r i => Compressed.comp (Compressed.turn (fun _ => 0) (free Rc) (-r)) (st Ψ (i.1, i.2.2)) i.2.1)
    (v' := fun r i => -Compressed.gen (free Rc) (Compressed.comp (Compressed.turn (fun _ => 0) (free Rc) (-r)) (st Ψ (i.1, i.2.2))) i.2.1)
    (fun r => hasDerivAt_pi.2 fun i => by
      have := (comp_hasDerivAt (fun _ => 0) (free Rc) (st Ψ (i.1, i.2.2)) i.2.1 (-r)).scomp r (hasDerivAt_neg r)
      rwa [neg_smul, one_smul] at this)
    (fun r => by
      refine le_of_eq ?_
      rw [← Real.sqrt_zero, len]; congr 1
      refine sum_eq_zero fun ⟨b, D, Γ⟩ _ => ?_
      rw [Pi.sub_apply, Deep.Count.genR_apply, Compressed.gen, ← sum_neg_distrib, ← sum_sub_distrib, sum_eq_zero]; · simp
      intro x _
      unfold Deep.Count.part Deep.Count.tt
      split_ifs <;> simp [DB.put, DB.drop, div_eq_inv_mul, mul_sum]) (-(Real.pi / 2))
  rw [mul_zero] at key
  have key := sub_eq_zero.1 (Deep.Rot.len_zero key)
  convert key using 2
  · funext i
    refine sum_congr rfl fun h _ => ?_
    have z : Compressed.turn (fun _ => (0 : ℝ)) (free Rc) (-0) = fun _ => 0 := by funext c; simp [Compressed.turn]
    rw [z]
    split_ifs with e
    · simp [e, cell, st]
    · obtain ⟨c, hc⟩ := ne_iff.1 e
      rw [prod_eq_zero (mem_univ c) (by cases k : i.2.1 c <;> simp_all [cell])]; simp
  · rename_i i
    rw [held, neg_neg]; congr 1
    funext c; simp [Compressed.turn, angle, free]
theorem len_held (Rc : Compressed.DB C Y) (Ψ : Joint B C Y U A) : len (held Rc Ψ) = √(nrm (st Ψ)) := by
  rw [← held_eq, Deep.Rot.len_rot (Deep.Walk.genR_skew _), Deep.Walk.len_emb, nrm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  rw [sum_comm, sum_congr rfl fun _ _ => sum_comm, sum_comm]; rfl
theorem step_free {T : B → Finset C} {κ : O → Compressed.DB C (Y × U) → Matrix B B ℂ} (hL : Local T κ) (Rc : Compressed.DB C Y) {k m s : ℕ}
    (hT : ∀ b, #(T b ∩ free Rc) ≤ k) (hs : m + k ≤ s) {ω : Deep.Ideal B C Y U → ℂ} (hω : Deep.Thin m ω) :
    ∃ ω' : O → Deep.Ideal B C Y U → ℂ, (∀ o, Deep.Thin (m + k) (ω' o)) ∧ ∑ o, len (ω' o) ^ 2 ≤ len ω ^ 2 ∧
      ∀ (A : Type) [Fintype A] (a : C → Y → A) (Ψ : Joint B C Y U A), Addr a → √(∑ o, gap a Rc (actF a (κ o) Ψ) (ω' o) ^ 2) ≤
        gap a Rc Ψ ω + Real.pi * √(k * (2 * s + k) / Fintype.card Y) * len ω := by
  let T' (b : B) := T b ∩ free Rc
  have wide : Local (fun b => T b ∪ (free Rc)ᶜ) κ := ⟨fun o D b b' h => by rw [hL.keeps o D b b' h],
    fun o D D' b b' h => hL.reads o D D' b b' fun c hc => h c (mem_union_left _ hc), hL.norm⟩
  have hW : ∀ i j : Deep.Ideal B C Y U, genI T' m i j ≠ 0 → Good T' m i ∧ Good T' m j := fun i j h => by
    by_contra hn
    exact h (if_neg fun h' => hn ⟨h'.1, h'.2.1⟩)
  have hω' : On (Good T' m) ω := fun i hi => ⟨(hω i hi).1, le_trans (card_le_card fun c hc => by
    simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact ⟨notMem_empty c, hc.2⟩) (hω i hi).2⟩
  have hK := Deep.Walk.genI_skew (Y := Y) (U := U) T' m
  have nI (v) := Deep.Walk.norm_blocks hL id v _ fun o => Deep.Walk.actI_vec (κ o) v
  have onI (o v) (hv : On (Good T' m) v) : On (Good T' m) (actI (κ o) *ᵥ v) := fun i hi => by
    rw [Deep.Walk.actI_vec] at hi
    obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hi
    have g := hv _ (right_ne_zero_of_mul hb)
    simp only [Good, T'] at g ⊢
    rwa [hL.keeps o _ _ _ (left_ne_zero_of_mul hb)]
  refine ⟨fun o => rot (genI T' m) (-(Real.pi / 2)) *ᵥ (actI (κ o) *ᵥ (rot (genI T' m) (Real.pi / 2) *ᵥ ω)),
    fun o i hi => ?_, Deep.Rot.norm_core hK nI _ ω, fun A _ a Ψ ha => ?_⟩
  · obtain ⟨h1, h2⟩ := Deep.Rot.on_rot hK hW _ (onI o _ (Deep.Rot.on_rot hK hW _ hω')) i hi
    refine ⟨h1, le_trans (card_le_card fun c hc => ?_) ((card_union_le _ (T' i.1)).trans (Nat.add_le_add h2 (hT _)))⟩
    simp only [mem_filter, mem_univ, true_and, mem_union] at hc ⊢
    by_cases h : c ∈ T' i.1
    exacts [.inr h, .inl ⟨h, hc.2⟩]
  have apart (b) : Disjoint (T' b) (T b ∪ (free Rc)ᶜ)ᶜ :=
    disjoint_left.2 fun c hc k => mem_compl.1 k (mem_union_left _ (mem_inter.1 hc).1)
  have split : (genR fun _ => free Rc : Matrix (Deep.Real B C Y U A) _ ℂ) = genR T' + genR fun b => (T b ∪ (free Rc)ᶜ)ᶜ := by
    ext i i'
    simp only [Matrix.add_apply, genR]
    split
    · unfold Deep.gen; rw [← sum_union (apart _)]; congr 1; ext c; simp [T']; tauto
    · simp
  have comm : Commute (genR T' : Matrix (Deep.Real B C Y U A) _ ℂ) (genR fun b => (T b ∪ (free Rc)ᶜ)ᶜ) := by
    ext i j
    rw [Deep.Walk.genR_mul, Deep.Walk.genR_mul]
    by_cases h : i.1 = j.1 ∧ i.2.2 = j.2.2
    · simp only [genR, if_pos h]; exact Deep.Walk.gen_gen (apart _) _ _
    · simp only [genR, if_neg h, mul_zero, sum_const_zero]
  have := Deep.Rot.step_core (p := Real.pi / 2) (Deep.Walk.genR_skew T') hK hW
    (fun v hv => Deep.genNear B C Y U A a T' k m s v ha hT hs hv) (Real.sqrt_nonneg _) (by positivity) comm
    (Deep.Walk.actR_commute a wide) (fun _ => Deep.Walk.actR_iota a _)
    (fun v => Deep.Walk.norm_blocks hL (fun e => Deep.lift a e.1 e.2) v _ fun _ => Deep.Walk.actR_vec a _ v) nI onI (emb Ψ) hω'
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, ← split] at this
  simp only [gap, ← held_eq, Deep.Walk.emb_actF]
  exact this
end Graupel.Proof.Mixed
