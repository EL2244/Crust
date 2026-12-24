import GyreHelped.Engine.Proof.Circuit.GroupCons
import GyreHelped.Engine.Proof.Circuit.LaneAhead
/-! # The shift of one live lane

Ahead's shift moves the draws of a live lane so that its hidden values become any others and every opened value stays. Here
the lane's tape takes the moved draws as its fresh values, and each mask moves by the change of the value that it hides, so
that every kept show opens as before too (`laneMove`). Along the old answers the moved lane is live with the same picks
(`laneOk_move`), and it gives the values of the new hidden values (`lane_move`). -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace value)

/-- The fresh values of a lane's draws. -/
def freshOf (d : Ahead.Draw) : Fresh → Fq
  | .bit p => d.1 p
  | .trit p => d.2.1 p
  | .cand (.inl i) => d.2.2.1 i
  | .cand (.inr k) => d.2.2.2.1 k
  | .test (k, j) => d.2.2.2.2 k j

theorem freshOf_ne (d : Ahead.Draw) (p : Fresh) : freshOf d p ≠ 0 := by
  rcases p with p | p | (i | k) | ⟨k, j⟩ <;> simp only [freshOf] <;> exact Units.ne_zero _

theorem drawOf_eq {z : ℕ → Fq} {d : Ahead.Draw} (h : ∀ p, fresh z p = freshOf d p) : drawOf z = d := by
  refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) (Prod.ext (funext fun i => ?_)
    (Prod.ext (funext fun k => ?_) (funext fun k => funext fun j => ?_))))
  · show toUnit (fresh z (.bit p)) = _; rw [h]; exact toUnit_coe _
  · show toUnit (fresh z (.trit p)) = _; rw [h]; exact toUnit_coe _
  · show toUnit (fresh z (.cand (.inl i))) = _; rw [h]; exact toUnit_coe _
  · show toUnit (fresh z (.cand (.inr k))) = _; rw [h]; exact toUnit_coe _
  · show toUnit (fresh z (.test (k, j))) = _; rw [h]; exact toUnit_coe _

theorem freshOf_drawOf {z : ℕ → Fq} (hz : NonZero z) (p : Fresh) : freshOf (drawOf z) p = fresh z p := by
  rcases p with p | p | (i | k) | ⟨k, j⟩ <;> simp only [freshOf, drawOf] <;> exact toUnit_val (hz _)

/-- The true value of a kept show on the lane, for the picks `f` and `g`. -/
def tvKept (A : Mat) (z : ℕ → Fq) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) : Kept → Fq
  | .tritSq p => fresh z (.trit p) * fresh z (.trit p)
  | .testSq t => fresh z (.test t) * fresh z (.test t)
  | .sum c h => tvSum z c h
  | .testA t => tvTestA z t
  | .times c h => tvTimes z c h
  | .xi i => tvVal z f g (.inl i)
  | .r k => tvVal z f g (.inr (.inl k))
  | .short i => tvVal z f g (.inr (.inr i))
  | .form j k => tvForm z f g A j k
  | .e k => tvE z f g A k

theorem tvKept_vmask (A : Mat) (z : ℕ → Fq) (f g) (n : N5) : tvKept A z f g (vmask n) = tvVal z f g n := by
  rcases n with i | k | i <;> rfl

theorem rBits_congr {z₁ z₂ : ℕ → Fq} (h : ∀ p, fresh z₁ p = fresh z₂ p) (g : Fin (6 * 256) → Fin 1550) :
    rBits z₁ g = rBits z₂ g := by
  funext k b; simp only [rBits, bb, h]
theorem uBits_congr {z₁ z₂ : ℕ → Fq} (h : ∀ p, fresh z₁ p = fresh z₂ p) : uBits z₁ = uBits z₂ := by
  funext k b; simp only [uBits, bb, h]

/-- The true values read the fresh values alone. -/
theorem tvKept_congr (A : Mat) {z₁ z₂ : ℕ → Fq} (h : ∀ p, fresh z₁ p = fresh z₂ p) (f g) :
    tvKept A z₁ f g = tvKept A z₂ f g := by
  funext k
  rcases k with p | t | ⟨c, j⟩ | t | ⟨c, j⟩ | i | k | i | ⟨j, k⟩ | k <;>
  simp only [tvKept, tvSum, tvTestA, tvTimes, tvVal, tvM, tvM', tvU, tvD, tvForm, tvTest, tvE, rBits_congr h, uBits_congr h, bv,
    tv, h]

section Move
variable (A : Mat) (z : ℕ → Fq) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) (d' : Ahead.Draw) (κ : ℕ)
/-- The lane with the fresh values of the draws `d'` and its old masks. -/
def laneFresh : ℕ → Fq := fun i =>
  if i < freshList.length then z i + (freshOf d' (freshList.getD i (.bit (.m' 0))) - fresh z (freshList.getD i (.bit (.m' 0))))
  else z i
/-- The lane with the fresh values of `d'` and each mask moved by the change of the value that it hides. -/
def laneMove : ℕ → Fq := fun i =>
  if i < freshList.length then z i + (freshOf d' (freshList.getD i (.bit (.m' 0))) - fresh z (freshList.getD i (.bit (.m' 0))))
  else if i < size κ then
    z i + tvKept A (laneFresh z d') f g ((keptList κ).getD (i - freshList.length) (.e 0)) -
      tvKept A z f g ((keptList κ).getD (i - freshList.length) (.e 0))
  else z i

theorem getD_idxOf {X : Type} [DecidableEq X] {l : List X} {x : X} (hx : x ∈ l) (d : X) : l.getD (l.idxOf x) d = x := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hx), List.getElem_idxOf]
theorem fresh_laneFresh (p : Fresh) : fresh (laneFresh z d') p = freshOf d' p := by
  rw [fresh, laneFresh, if_pos (fresh_lt p), getD_idxOf (mem_freshList p), fresh]; ring
theorem fresh_laneMove (p : Fresh) : fresh (laneMove A z f g d' κ) p = freshOf d' p := by
  rw [fresh, laneMove, if_pos (fresh_lt p), getD_idxOf (mem_freshList p), fresh]; ring
theorem tvKept_laneMove : tvKept A (laneMove A z f g d' κ) f g = tvKept A (laneFresh z d') f g :=
  tvKept_congr A (fun p => by rw [fresh_laneMove, fresh_laneFresh]) f g
theorem mask_laneMove {k : Kept} (hk : k ∈ keptList κ) :
    mask κ (laneMove A z f g d' κ) k = mask κ z k + tvKept A (laneMove A z f g d' κ) f g k - tvKept A z f g k := by
  have hi : (keptList κ).idxOf k < (keptList κ).length := List.idxOf_lt_length_of_mem hk
  rw [mask, laneMove, if_neg (by omega), if_pos (by unfold size; omega), tvKept_laneMove, Nat.add_sub_cancel_left,
    getD_idxOf hk, mask]
theorem laneMove_high {i : ℕ} (hi : size κ ≤ i) : laneMove A z f g d' κ i = z i := by
  have : freshList.length ≤ size κ := by unfold size; omega
  rw [laneMove, if_neg (by omega), if_neg (by omega)]
end Move

/-! ## The moved lane is live along the old answers -/

section Transfer
variable {κ : ℕ} {A : Mat} {z : ℕ → Fq} {an : Ans κ} {s : Fin κ} {f : Fin (5 * 256) → Fin 1292}
  {g : Fin (6 * 256) → Fin 1550}

theorem LaneOk.nonZero (h : LaneOk A z an s f g) : NonZero z := by
  intro p
  rcases p with p | p | c | ⟨k, j⟩
  exacts [h.hz p, h.ht p, h.hc c, h.hτ k j]
theorem LaneOk.pickX (h : LaneOk A z an s f g) : pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf z)) = some f := by
  rw [← ownX_eq h.nonZero h.h4, h.ownX]
theorem LaneOk.pickR (h : LaneOk A z an s f g) : pickFirst 1550 (6 * 256) (Ahead.vrOf ρ0 (drawOf z)) = some g := by
  rw [← ownR_eq h.nonZero h.h4, h.ownR]

variable (A z f g)
/-- The draws of the lane moved so that its hidden values become `δ`. -/
def moveTo (δ : Draw) : Ahead.Draw :=
  Ahead.moved ρ0 Gyre.Circuit.ω A formsOf (δ - Ahead.hIdx ρ0 Gyre.Circuit.ω (drawOf z) f) (drawOf z) f g
variable {A z f g}

theorem ne_one_of_l5 {n : N5} (hn : n ∈ l5 κ) : κ ≠ 1 := fun h1 => by simp [l5, h1] at hn
theorem ne_one_of_lS {k : NK} (hk : k ∈ lS κ) : κ ≠ 1 := fun h1 => by simp [lS, h1] at hk
theorem ne_one_of_l2_sum {c : Cand} {h : Fin 2} (hn : (Sum.inr (Sum.inl (c, h)) : N2) ∈ l2 κ) : κ ≠ 1 := fun h1 => by
  simp [l2, h1] at hn

/-- Along the old answers, the moved lane is live with the old picks, and its hidden values are `δ`. -/
theorem laneOk_move (hL : LaneOk A z an s f g) (δ : Draw) :
    LaneOk A (laneMove A z f g (moveTo A z f g δ) κ) an s f g ∧
      Ahead.hIdx ρ0 Gyre.Circuit.ω (drawOf (laneMove A z f g (moveTo A z f g δ) κ)) f = δ ∧
      tvD (laneMove A z f g (moveTo A z f g δ) κ) f g A = tvD z f g A := by
  set z' := laneMove A z f g (moveTo A z f g δ) κ
  have hz := hL.nonZero
  have hf := hL.pickX
  have hg := hL.pickR
  have hd : drawOf z' = moveTo A z f g δ := drawOf_eq (fresh_laneMove A z f g _ κ)
  have hz' : NonZero z' := fun p => by rw [fresh_laneMove]; exact freshOf_ne _ p
  have hf' : pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf z')) = some f := by
    rw [hd, moveTo, Ahead.vxOf_moved A formsOf _ rho0_good omega_cube (pickFirst_good _ _) hf g]; exact hf
  have hg' : pickFirst 1550 (6 * 256) (Ahead.vrOf ρ0 (drawOf z')) = some g := by
    rw [hd, moveTo, Ahead.vrOf_moved A formsOf _ rho0_good omega_cube (pickFirst_good _ _) f hg]; exact hg
  have hbody : (bodyOf A z').1 = (bodyOf A z).1 := by
    unfold bodyOf
    rw [hd, moveTo, Ahead.body_moved A formsOf _ rho0_good omega_cube omega_ne (pickFirst_good _ _) (pickFirst_good _ _)
      forms_ne hf hg]
  have hO := (opened_eq A hz' hf' hg').symm.trans (hbody.trans (opened_eq A hz hf hg))
  simp only [Ahead.Opened.mk.injEq, Prod.mk.injEq] at hO
  obtain ⟨⟨hsq, hcu⟩, hxi, hr, hD, hT⟩ := hO
  have hsq' (p : BitPlace) : fresh z' (.bit p) * fresh z' (.bit p) = fresh z (.bit p) * fresh z (.bit p) := by
    rw [← sq, ← sq]; exact congrFun hsq p
  have hcu' (p : TritPlace) : fresh z' (.trit p) * (fresh z' (.trit p) * fresh z' (.trit p)) =
      fresh z (.trit p) * (fresh z (.trit p) * fresh z (.trit p)) := by
    rw [← pow_three, ← pow_three]; exact congrFun hcu p
  have h4' (c : Cand) : ideal4 z' c = ideal4 z c := by
    rcases c with i | k
    exacts [congrFun hxi i, congrFun hr k]
  have hT' (j : Fin 3) (k : NK) : tvTest z' f g A j k = tvTest z f g A j k := congrFun (congrFun hT k) j
  have hm {k : Kept} (hk : k ∈ keptList κ) : tvKept A z' f g k - mask κ z' k = tvKept A z f g k - mask κ z k := by
    rw [mask_laneMove A z f g _ κ hk]; ring
  have hmA {k : Kept} (hk : k.Always) := hm (mem_keptList k (.inl hk))
  have hmS {k : Kept} (hκ : κ ≠ 1) := hm (k := k) (mem_keptList k (.inr hκ))
  refine ⟨⟨fun p => hz' _, fun p => hz' _, fun c => hz' _, fun k j => hz' _, hL.ownX, hL.ownR, hL.hX, hL.hR,
    fun n => ?_, fun n hn => ?_, fun n => ?_, fun c => ?_, fun n hn => ?_, fun k => ?_, fun k hk => ?_, fun k => ?_,
    fun k hk => ?_, fun k => ?_, fun k hk => ?_, fun k => ?_, fun k hk => ?_⟩, ?_, hD⟩
  · rw [hL.h1]
    rcases n with p | p | t
    · exact (hsq' p).symm
    · exact (hmA (k := .tritSq p) trivial).symm
    · exact (hmA (k := .testSq t) trivial).symm
  · rw [hL.h2 n hn]
    rcases n with p | ⟨c, h⟩ | t
    · exact (hcu' p).symm
    · exact (hmS (k := .sum c h) (ne_one_of_l2_sum hn)).symm
    · exact (hmA (k := .testA t) trivial).symm
  · rw [hL.h3]; exact (hmA (k := .times n.1 n.2) trivial).symm
  · rw [hL.h4]; exact (h4' c).symm
  · rw [hL.h5 n hn]
    have := hmS (k := vmask n) (ne_one_of_l5 hn)
    rw [tvKept_vmask, tvKept_vmask] at this
    exact this.symm
  · rw [hL.h6, hD]
  · rw [hL.h7 k hk]; exact (hmS (k := .form 0 k) (ne_one_of_lS hk)).symm
  · rw [hL.h8, hT']
  · rw [hL.h9 k hk]; exact (hmS (k := .form 1 k) (ne_one_of_lS hk)).symm
  · rw [hL.h10, hT']
  · rw [hL.h11 k hk]; exact (hmS (k := .form 2 k) (ne_one_of_lS hk)).symm
  · rw [hL.h12, hT']
  · rw [hL.h13 k hk]; exact (hmS (k := .e k) (ne_one_of_lS hk)).symm
  · rw [hd, moveTo, Ahead.hIdx_moved A formsOf _ rho0_good omega_cube omega_ne (pickFirst_good _ _) hf g, Ahead.idxNew]
    abel
end Transfer

/-! ## Moving back, and the values of the moved lane -/

section Back
variable {κ : ℕ} {A : Mat} {z : ℕ → Fq} {an : Ans κ} {s : Fin κ} {f : Fin (5 * 256) → Fin 1292}
  {g : Fin (6 * 256) → Fin 1550}

/-- Moving the moved lane back to the old hidden values gives the old lane. -/
theorem laneMove_back (hL : LaneOk A z an s f g) (δ : Draw) :
    laneMove A (laneMove A z f g (moveTo A z f g δ) κ) f g
      (moveTo A (laneMove A z f g (moveTo A z f g δ) κ) f g (Ahead.hIdx ρ0 Gyre.Circuit.ω (drawOf z) f)) κ = z := by
  set z' := laneMove A z f g (moveTo A z f g δ) κ
  have hz := hL.nonZero
  obtain ⟨_, hδ, _⟩ := laneOk_move (κ := κ) hL δ
  have hd : drawOf z' = moveTo A z f g δ := drawOf_eq (fresh_laneMove A z f g _ κ)
  have hback : moveTo A z' f g (Ahead.hIdx ρ0 Gyre.Circuit.ω (drawOf z) f) = drawOf z := by
    rw [moveTo, hδ, hd, moveTo, show Ahead.hIdx ρ0 Gyre.Circuit.ω (drawOf z) f - δ =
      -(δ - Ahead.hIdx ρ0 Gyre.Circuit.ω (drawOf z) f) by abel]
    exact Ahead.moved_back A formsOf _ rho0_good omega_cube omega_ne (pickFirst_good _ _) (pickFirst_good _ _) hL.pickX
      hL.pickR
  rw [hback]
  have e1 : tvKept A (laneFresh z' (drawOf z)) f g = tvKept A z f g :=
    tvKept_congr A (fun p => by rw [fresh_laneFresh, freshOf_drawOf hz]) f g
  have e2 : tvKept A z' f g = tvKept A (laneFresh z (moveTo A z f g δ)) f g := tvKept_laneMove A z f g _ κ
  funext i
  unfold laneMove
  split_ifs with h1 h2
  · rw [fresh_laneMove, freshOf_drawOf hz]
    simp only [z', laneMove, if_pos h1]
    ring
  · rw [e1]
    simp only [z', laneMove, if_neg h1, if_pos h2]
    rw [← e2]
    ring
  · simp only [z', laneMove, if_neg h1, if_neg h2]
end Back
end GyreHelped.Engine.Circuit
