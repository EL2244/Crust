import Stateless.Proof.CanComplete
/-!
# An attempt with a mask other than 0 that passes

Under the key 0, for every matrix there is a short d other than 0 such that an attempt with the mask -d passes under
every challenge. There are more vectors with entries below 4 than cells of a third of q in each place of 16 A y, so two share their
cells, and d is their difference.
-/
noncomputable section
namespace Refine.Stateless.Witness
open Common _root_.Stateless _root_.Stateless.Sessions _root_.Stateless.Sessions.Honest Classical Function Finset
open _root_.Nunatak (G cOf)

theorem short_image (A : Mat) : ∃ d : Vec 5 ℤ, modq d ≠ 0 ∧ (∀ i, -3 ≤ d i ∧ d i ≤ 3) ∧
    ∀ k, ∃ e : ℤ, -2793473 < e ∧ e < 2793473 ∧ 16 * A.app (modq d) k = e := by
  let v (y : Vec 5 (Fin 4)) : Vec 5 ℤ := fun i => (y i : ℕ)
  let f (y : Vec 5 (Fin 4)) : Vec 6 (Fin 3) := fun k => ⟨(16 * A.app (modq (v y)) k).val / 2793473, by
    have := ZMod.val_lt (16 * A.app (modq (v y)) k); simp only [q] at this; omega⟩
  obtain ⟨x, y, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_fun, Fintype.card_fin]; decide +kernel)
  have r (i) : -3 ≤ (v x - v y) i ∧ (v x - v y) i ≤ 3 := by
    have := (x i).isLt; have := (y i).isLt; simp only [v, Pi.sub_apply]; omega
  refine ⟨v x - v y, fun z => ne (funext fun i => ?_), r, fun k => ?_⟩
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (show (((v x - v y) i : ℤ) : Fq) = 0 from congrFun z i)
    have r := r i
    simp only [v, Pi.sub_apply, q] at this r
    exact Fin.ext (by omega)
  · have c : (16 * A.app (modq (v x)) k).val / 2793473 = (16 * A.app (modq (v y)) k).val / 2793473 :=
      congrArg Fin.val (congrFun e k)
    refine ⟨((16 * A.app (modq (v x)) k).val : ℤ) - (16 * A.app (modq (v y)) k).val, by omega, by omega, ?_⟩
    rw [show modq (v x - v y) = modq (v x) - modq (v y) from funext fun i => by simp [modq], app_sub]
    rw [Pi.sub_apply, mul_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
/-- The attempt pieces with the mask -d in piece 0. -/
def masked (d : Vec 5 ℤ) : Party → AttemptPiece := fun j =>
  if j = 0 then (fun i => .ofNat _ (126 - d i).toNat, fun _ => 9, fun _ => 0) else pieceZ
/-- Attempt 0 of each nonce has the mask -d, and the others have none. -/
def twice (d : Vec 5 ℤ) : Pieces := fun _ _ => (nonceZ, fun a => if a = 0 then masked d else fun _ => pieceZ)
variable {d : Vec 5 ℤ} (hd : ∀ i, -3 ≤ d i ∧ d i ≤ 3)
include hd in
theorem nonce_masked : nonceOf nonceZ (masked d) = modq d := by
  funext i
  have m : maskOf (masked d 0) i = -d i := by
    have := hd i
    simp only [maskOf, masked, if_true, Fin.val_ofNat]
    omega
  have z (j : Party) (h : j ≠ 0) : maskOf (masked d j) i = 0 := by rw [masked, if_neg h, maskOf_Z]; rfl
  simp only [nonceOf, modq, gOf_Z, Pi.zero_apply, ZMod.val_zero, top_Z, Fin.sum_univ_four, m, z 1 (by decide), z 2 (by decide),
    z 3 (by decide)]
  simp
theorem cast_mod (a : ℕ) : ((a % (16 * q) : ℕ) : Fq) = a :=
  (ZMod.natCast_eq_natCast_iff' ..).2 (Nat.mod_mod_of_dvd _ (Dvd.intro_left 16 rfl))
include hd in
theorem passes_masked (A : Mat) (c : Fin 256 → ℤ) (h : ∀ k, ∃ e : ℤ, -2793473 < e ∧ e < 2793473 ∧ 16 * A.app (modq d) k = e) :
    Passes (image A 0) c (w1At A nonceZ (masked d), psi'At A nonceZ (masked d) c 0, psiAt nonceZ c 0) := by
  have u (j k) : ((masked d j).2.2 k : ℕ) = 0 := by unfold masked; split <;> rfl
  have m : mask'Sum (masked d) = 0 := by
    funext k
    refine sum_eq_zero fun j _ => ?_
    unfold masked; split <;> rfl
  have low' (k) : ∃ e : ℤ, -2793473 < e ∧ e < 2793473 ∧ ((psi'At A nonceZ (masked d) c 0 k).val : ℤ) = 8 * G + e := by
    obtain ⟨e, e₁, e₂, he⟩ := h k
    have hs := congrFun (sum_w A nonceZ (masked d)) k
    rw [nonce_masked hd, m, modq_zero, add_zero] at hs
    simp only [Pi.add_apply, Finset.sum_apply] at hs
    refine ⟨e, e₁, e₂, ?_⟩
    have : psi'At A nonceZ (masked d) c 0 k = ((8 * G + e : ℤ) : Fq) := by
      simp only [psi'At, shift_val, commit_val, cast_mod, u, Prod.snd_zero, modq_zero, scale_zero, Pi.zero_apply]
      push_cast
      simp only [ZMod.natCast_zmod_val, ← he, ← hs, add_zero, ← Finset.mul_sum]
      ring_nf
    rw [this, int_val_of (by simp only [G]; omega) (by simp only [G, q]; omega)]
  have t : scale c (low (image A 0)) = 0 := by
    rw [image_zero, show low (0 : Vec 6 Fq) = 0 from funext fun k => by simp [low_form, modpm]]; exact scale_zero _
  refine ⟨⟨fun k => ?_, ?_⟩, fun i => ?_⟩
  · obtain ⟨e, _, _, he⟩ := low' k
    unfold InLowWindow
    simp only [G, q] at *
    constructor <;> omega
  · unfold FewHints
    dsimp only
    refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _)
    obtain ⟨e, _, _, he⟩ := low' k
    have := ZMod.val_lt (w1At A nonceZ (masked d) k)
    rw [t]
    simp only [G, Pi.zero_apply] at *
    omega
  · have e : psiAt nonceZ c 0 i = ((8 * G : ℤ) : Fq) := by
      simp only [psiAt, nonceZ, Fin.sum_univ_four, Prod.fst_zero, modq_zero, scale_zero, Pi.zero_apply]
      simp only [show ((1 : Party) = 0) = False by decide, show ((2 : Party) = 0) = False by decide,
        show ((3 : Party) = 0) = False by decide, if_true, if_false, ZMod.val_zero, val_8G]
      push_cast; ring
    have h : ((psiAt nonceZ c 0 i).val : ℤ) = 8 * G := by
      rw [e, int_val_of (by simp only [G]; omega) (by simp only [G, q]; omega)]
    unfold InResponseWindow
    simp only [G, q] at *
    constructor <;> omega

end Refine.Stateless.Witness
