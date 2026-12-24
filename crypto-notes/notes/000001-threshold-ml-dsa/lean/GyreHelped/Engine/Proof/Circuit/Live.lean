import GyreHelped.Engine.Proof.Circuit.Prepares
/-! # Live lanes

A lane whose fresh values are nonzero and whose candidates do not run short ends live, with every answer its true value
(`laneOk_of_draw`). On the tape with every bit's value `-1` (so every bit is 0 and every candidate passes) and every other fresh
value 1, every lane of a batch is live, for every matrix (`lanes_live`). -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace value)

attribute [local irreducible] size freshList keptList place unplace

section Forward
variable {κ : ℕ} (A : Mat) (τ : ℕ → Fin κ → Fq) (s : Fin κ)

/-- A lane with nonzero fresh values whose candidates do not run short is live, along the run's answers. -/
theorem laneOk_of_draw {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550} (hz : NonZero (laneOf τ s))
    (hf : pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf (laneOf τ s))) = some f)
    (hg : pickFirst 1550 (6 * 256) (Ahead.vrOf ρ0 (drawOf (laneOf τ s))) = some g) :
    LaneOk A (laneOf τ s) (clearAns cs A τ) s f g ∧ (outOf LinearMap.id cs τ (clearAns cs A τ)).void s = false := by
  set an := clearAns cs A τ
  set z : ℕ → Fq := fun j => τ j s with hzdef
  have hz : NonZero z := hz
  have hf : pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf z)) = some f := hf
  have hg : pickFirst 1550 (6 * 256) (Ahead.vrOf ρ0 (drawOf z)) = some g := hg
  have hzb : ∀ p, fresh z (.bit p) ≠ 0 := fun p => hz _
  have hzt : ∀ p, fresh z (.trit p) ≠ 0 := fun p => hz _
  have hzτ : ∀ k j, fresh z (.test (k, j)) ≠ 0 := fun k j => hz _
  have h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n := fun n => by rw [at1, step1]
  have h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n := fun n hn => by rw [at2 _ _ _ _ hn, step2 h1 hzb]
  have h3 : ∀ n, an.o3 n s = ideal3 (κ := κ) z n := fun n => by rw [at3, step3 h1 h2 hzb]
  have h4 : ∀ c, an.o4 c s = ideal4 z c := fun c => by rw [at4, step4 h3]
  have hoX : ownX an s = some f := by rw [ownX_eq hz h4, hf]
  have hoR : ownR an s = some g := by rw [ownR_eq hz h4, hg]
  have hlive : live an s = true := by
    simp only [live, early, hoX, hoR, Option.isSome_some, Bool.and_true, Bool.not_eq_true', decide_eq_false_iff_not,
      not_or, not_exists]
    refine ⟨fun p => ?_, fun p => ?_, fun c => ?_⟩
    · rw [h1]
      simp only [ideal1]
      exact ⟨mul_self_ne_zero.2 (hzb p), not_not.2 ⟨fresh z (.bit p), rfl⟩⟩
    · rw [h2 _ (mem_l2_cube p)]
      simp only [ideal2]
      exact ⟨mul_ne_zero (hzt p) (mul_self_ne_zero.2 (hzt p)), fun h => h (fresh z (.trit p)) (by ring)⟩
    · rw [h4]; exact ideal4_ne hz c
  have hX : ∀ i, pickX an s i = f i := fun i => by simp [pickX, lanePicks, hlive, hoX]
  have hR : ∀ k, pickR an s k = g k := fun k => by simp [pickR, lanePicks, hlive, hoR]
  have h5 : ∀ n ∈ l5 κ, an.o5 n s = ideal5 (κ := κ) z f g n := fun n hn => by
    rw [at5 _ _ _ _ hn, step5 h1 h2 hzb hzt hX hR]
  have h6 : ∀ k, an.o6 k s = tvD z f g A k := fun k => by rw [at6, step6 A h1 h2 h5 hzb hzt hX hR]
  have h7 : ∀ k ∈ lS κ, an.o7 k s = tvForm z f g A 0 k - mask κ z (.form 0 k) := fun k hk => by
    rw [at7 _ _ _ _ hk, step7 h1 hzb hR h6]
  have h8 : ∀ k, an.o8 k s = tvTest z f g A 0 k := fun k => by rw [at8, step8 h1 h2 hzb hR h6 h7]
  have h9 : ∀ k ∈ lS κ, an.o9 k s = tvForm z f g A 1 k - mask κ z (.form 1 k) := fun k hk => by
    rw [at9 _ _ _ _ hk, step9 h1 hzb hR h6 h8 rfl (fun k => hzτ k 0)]
  have h10 : ∀ k, an.o10 k s = tvTest z f g A 1 k := fun k => by
    rw [at10, step10 h1 h2 hzb hR h6 h8 rfl (fun k => hzτ k 0) h9]
  have h11 : ∀ k ∈ lS κ, an.o11 k s = tvForm z f g A 2 k - mask κ z (.form 2 k) := fun k hk => by
    rw [at11 _ _ _ _ hk, step11 h1 hzb hR h10 rfl (fun k => hzτ k 1)]
  have h12 : ∀ k, an.o12 k s = tvTest z f g A 2 k := fun k => by
    rw [at12, step12 h1 h2 hzb hR h10 rfl (fun k => hzτ k 1) h11]
  have h13 : ∀ k ∈ lS κ, an.o13 k s = tvE z f g A k - mask κ z (.e k) := fun k hk => by
    rw [at13 _ _ _ _ hk, step13 h1 hzb hR h10 h12 (fun _ => rfl) hzτ]
  refine ⟨⟨hzb, hzt, fun c => hz _, hzτ, hoX, hoR, hX, hR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, ?_⟩
  simp only [outOf, hlive, Bool.not_true, Bool.false_or, decide_eq_false_iff_not, not_exists, not_or]
  intro k
  rw [h8, h10, h12]
  exact ⟨tvTest_ne A hz 0 k, tvTest_ne A hz 1 k, tvTest_ne A hz 2 k⟩
end Forward

/-! ## The witness -/

/-- The witness's value at a fresh place: `-1` for a bit, 1 for the rest. -/
def wv : Fresh → Fq
  | .bit _ => -1
  | _ => 1
/-- The witness tape: at each group's fresh places the witness's value, and 0 at its masks. -/
def wTape (κ B : ℕ) : ℕ → Fin κ → Fq := fun i _ =>
  if (unplace κ B i).2 < freshList.length then wv (freshList.getD (unplace κ B i).2 (.bit (.m' 0))) else 0

theorem root_one : Gyre.Circuit.root 1 = 1 := by
  have h1 : (1 : Fq).val ≤ q / 2 ∧ (1 : Fq) * 1 = 1 := ⟨by rw [ZMod.val_one]; norm_num [q], mul_one 1⟩
  have hs := Classical.epsilon_spec (p := fun s : Fq => s.val ≤ q / 2 ∧ s * s = 1) ⟨1, h1⟩
  have hr : Gyre.Circuit.root 1 * Gyre.Circuit.root 1 = 1 := hs.2
  rcases mul_self_eq_one_iff.1 hr with h | h
  · exact h
  · exfalso
    have hv := hs.1
    change (Gyre.Circuit.root 1).val ≤ q / 2 at hv
    rw [h, ZMod.val_neg_one] at hv
    norm_num [q] at hv

theorem wv_ne (p : Fresh) : wv p ≠ 0 := by
  rcases p with p | p | c | t <;> simp [wv]

theorem fresh_w {κ B b : ℕ} (hb : b < B) (s : Fin κ) (p : Fresh) : fresh (laneOf (blkT B (wTape κ B) b) s) p = wv p := by
  have hp := fresh_lt_size κ p
  have hf := fresh_lt p
  rw [fresh, laneOf, blkT, if_pos hp, wTape, unplace_place hb hp, if_pos hf, getD_idxOf (mem_freshList p)]

/-- **Live.** -/
theorem lanes_live : Live := by
  intro κ B A
  refine ⟨wTape κ B, fun b s => ?_⟩
  set z := laneOf (blkT B (wTape κ B) b) s
  have hz : NonZero z := fun p => by rw [fresh_w b.2]; exact wv_ne p
  have hm1 : (-1 : Fq) ≠ 1 := by decide
  have hbit (p : BitPlace) : bb z p = false := by
    rw [bb, fresh_w b.2]
    show decide ((-1 : Fq) = Gyre.Circuit.root ((-1) * (-1))) = false
    rw [neg_mul_neg, mul_one, root_one, decide_eq_false_iff_not]
    exact hm1
  have hv0 : Ahead.value (fun _ : Fin 23 => false) < q := by simp [Ahead.value]
  have hvx : Ahead.vxOf ρ0 (drawOf z) = fun _ => true := by
    funext i
    show decide (Ahead.value (fun b => Ahead.bitOf ρ0 (drawOf z) (.xi i b)) < q) = true
    simp only [bitOf_eq hz, hbit]
    exact decide_eq_true hv0
  have hvr : Ahead.vrOf ρ0 (drawOf z) = fun _ => true := by
    funext k
    show decide (Ahead.value (fun b => Ahead.bitOf ρ0 (drawOf z) (.r k b)) < q) = true
    simp only [bitOf_eq hz, hbit]
    exact decide_eq_true hv0
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (pickFirst_all (c := 1292) (n := 5 * 256) (by norm_num))
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (pickFirst_all (c := 1550) (n := 6 * 256) (by norm_num))
  rw [← hvx] at hf
  rw [← hvr] at hg
  have e : ((Circ.all B fun b => prepare LinearMap.id A (blkT B (wTape κ B) b)).run.2 b) =
      outOf LinearMap.id cs (blkT B (wTape κ B) b) (clearAns cs A (blkT B (wTape κ B) b)) := by
    rw [Circ.all_run]; exact run_prepareBy _ A _
  rw [groups_blk, e]
  exact (laneOk_of_draw A (blkT B (wTape κ B) b) s hz hf hg).2
end GyreHelped.Engine.Circuit
