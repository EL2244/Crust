import Quantum.Proof.RangeDepthWalkAlg
import Rime.Mldsa87.Proof.ToolLookGrow
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Looks
open Classical Common Matrix Finset Function
variable {B C Y U A O : Type} [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A] [Fintype O]
  {T : B → Finset C} {L : Finset C} (a : C → Y → A)

theorem turn_act {n : Type} [Fintype n] {J J' R : Matrix n n ℂ} (comm : Commute J J') (c : Commute R J') (p : ℝ) (x : n → ℂ) :
    rot (J + J') (-p) *ᵥ (R *ᵥ x) = rot J (-p) *ᵥ (R *ᵥ (rot J p *ᵥ (rot (J + J') (-p) *ᵥ x))) := by
  rw [Rot.rot_sum comm]
  simp only [mulVec_mulVec]
  rw [← mul_assoc (rot J p), Rot.rot_cancel, one_mul, (Rot.commute_rot c _).eq, mul_assoc]
theorem genR_apart {T T' : B → Finset C} (h : ∀ b, Disjoint (T b) (T' b)) :
    Commute (genR T : Matrix (Real B C Y U A) _ ℂ) (genR T') := by
  ext i j
  rw [Walk.genR_mul, Walk.genR_mul]
  by_cases e : i.1 = j.1 ∧ i.2.2 = j.2.2
  · simp only [genR, if_pos e]; exact Walk.gen_gen (h _) _ _
  · simp only [genR, if_neg e, mul_zero, sum_const_zero]
theorem apart_rest (T : B → Finset C) (L : Finset C) (b : B) : Disjoint (T b \ L) (T b ∪ L)ᶜ :=
  disjoint_left.2 fun _ h h' => mem_compl.1 h' (mem_union_left _ (mem_sdiff.1 h).1)
theorem genR_cut (T : B → Finset C) (L : Finset C) : (genR fun b => T b \ L) + (genR fun b => (T b ∪ L)ᶜ) =
    (genR fun _ => Lᶜ : Matrix (Real B C Y U A) _ ℂ) := by
  ext i i'
  simp only [Matrix.add_apply, genR]
  split
  · unfold gen
    rw [← sum_union (apart_rest T L _)]
    congr 1; ext c; by_cases h : c ∈ T i.1 <;> simp [h]
  · simp
theorem local_union {κ : O → DB C (Y × U) → Matrix B B ℂ} (h : Local T κ) (L : Finset C) : Local (fun b => T b ∪ L) κ :=
  ⟨fun o D b b' e => by rw [h.keeps o D b b' e], fun o D D' b b' e => h.reads o D D' b b' fun c hc => e c (mem_union_left _ hc),
    h.norm⟩
variable {κ : DB C (Y × U) → Matrix B B ℂ} (h : Local T fun _ : Unit => κ)
include h
theorem len_actR (v : Real B C Y U A → ℂ) : len (actR a κ *ᵥ v) ≤ len v := by
  have := Walk.norm_blocks h (fun e => lift a e.1 e.2) v _ fun _ => Walk.actR_vec a κ v
  rw [Fintype.sum_unique] at this
  exact (pow_le_pow_iff_left₀ (Rot.len_nonneg _) (Rot.len_nonneg _) two_ne_zero).1 this
theorem size_actR (K : DB C Y → Prop) (v : Real B C Y U A → ℂ) : size K (actR a κ *ᵥ v) ≤ size K v := by
  have e : cut (fun i => K i.2.1) (actR a κ *ᵥ v) = actR a κ *ᵥ cut (fun i => K i.2.1) v := by
    funext i
    rw [cut, Walk.actR_vec, Walk.actR_vec]
    by_cases k : K i.2.1 <;> simp [cut, k, mulVec, dotProduct]
  unfold size; rw [e]; exact len_actR a h _
theorem few_actR {m : ℕ} {v : Real B C Y U A → ℂ} (hv : On (Few (fun b => T b \ L) L m) v) :
    On (Few (fun b => T b \ L) L m) (actR a κ *ᵥ v) := by
  intro i hi
  rw [Walk.actR_vec] at hi
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hi
  have e := h.keeps () _ _ _ (left_ne_zero_of_mul hb)
  exact (few_congr (i := i) (j := (b, i.2)) (congrArg (· \ L) e) fun _ _ => rfl).2 (hv _ (right_ne_zero_of_mul hb))
theorem good_actI {m : ℕ} {ω : Ideal B C Y U → ℂ} (hω : On (Good (fun b => T b \ L) m) ω) :
    On (Good (fun b => T b \ L) m) (actI κ *ᵥ ω) := by
  intro i hi
  rw [Walk.actI_vec] at hi
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hi
  have g := hω _ (right_ne_zero_of_mul hb)
  unfold Good at g ⊢
  beta_reduce at g ⊢
  rw [h.keeps () _ _ _ (left_ne_zero_of_mul hb)]
  exact g
theorem real_act (Ψ : Joint B C Y U A) : real L (actF a κ Ψ) = rot (genR fun b => T b \ L) (-(Real.pi / 2)) *ᵥ
    (actR a κ *ᵥ (rot (genR fun b => T b \ L) (Real.pi / 2) *ᵥ real L Ψ)) := by
  unfold real
  rw [Walk.emb_actF, ← genR_cut T L]
  exact turn_act (genR_apart (apart_rest T L)) (Walk.actR_commute a (local_union h L) ()) _ _
omit h
theorem few_open {m : ℕ} {v : Real B C Y U A → ℂ} (hv : On (Few (fun _ => ∅) L m) v) : On (Few T L m) v := fun i hi =>
  le_trans (card_le_card fun c hc => by
    simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact ⟨notMem_empty c, hc.2⟩) (hv i hi)
theorem few_close {k m : ℕ} {v : Real B C Y U A → ℂ} (hk : ∀ b, #(T b) ≤ k) (hv : On (Few T L m) v) :
    On (Few (fun _ => ∅) L (m + k)) v := fun i hi => by
  refine le_trans (card_le_card fun c hc => ?_) ((card_union_le _ (T i.1)).trans (Nat.add_le_add (hv i hi) (hk _)))
  simp only [mem_filter, mem_univ, true_and, mem_union] at hc ⊢
  by_cases e : c ∈ T i.1
  exacts [.inr e, .inl ⟨e, hc.2⟩]
theorem root_four {e y z p e' y' z' p' u w β : ℝ} (he : 0 ≤ e') (hy : 0 ≤ y') (hz : 0 ≤ z') (hp : 0 ≤ p') (hu : 0 ≤ u)
    (hw : 0 ≤ w) (hβ : 0 ≤ β) (le : e' ≤ e + u) (ly : y' ≤ y + w) (lz : z' ≤ z + w) (lp : p' ≤ p) :
    √(e' ^ 2 + 2 * y' ^ 2 + 6 * z' ^ 2 + β * p' ^ 2) ≤ √(e ^ 2 + 2 * y ^ 2 + 6 * z ^ 2 + β * p ^ 2) + (u + √8 * w) := by
  have q : 0 ≤ β * p ^ 2 := by positivity
  have r2 := Real.sq_sqrt (show 0 ≤ e ^ 2 + 2 * y ^ 2 + 6 * z ^ 2 + β * p ^ 2 by positivity)
  have r0 := Real.sqrt_nonneg (e ^ 2 + 2 * y ^ 2 + 6 * z ^ 2 + β * p ^ 2)
  generalize √(e ^ 2 + 2 * y ^ 2 + 6 * z ^ 2 + β * p ^ 2) = r at r2 r0
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
  have s0 := Real.sqrt_nonneg 8
  generalize √8 = s at s2 s0
  have a1 : e ≤ r := (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg y, sq_nonneg z]) r0).2
  have a2 : 2 * y + 6 * z ≤ s * r := (abs_le_of_sq_le_sq'
    (by rw [mul_pow, s2, r2]; nlinarith [sq_nonneg (y - z), sq_nonneg e]) (by positivity)).2
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have b1 := pow_le_pow_left₀ he le 2
  have b2 := pow_le_pow_left₀ hy ly 2
  have b3 := pow_le_pow_left₀ hz lz 2
  have b4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp lp 2) hβ
  have c1 := mul_le_mul_of_nonneg_right a1 hu
  have c2 := mul_le_mul_of_nonneg_right a2 hw
  have c3 : 0 ≤ u * (s * w) := by positivity
  have c4 : (s * w) ^ 2 = 8 * w ^ 2 := by rw [mul_pow, s2]
  nlinarith
end Quantum.Deep.Looks
