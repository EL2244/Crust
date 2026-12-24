import Pingo.Coin.Statement.Masks
import Common.Tools.Mean

/-! # Kept bits, and Lemma 9 (a) for one attempt -/
noncomputable section
namespace Pingo.Coin.Proof
open Common Finset Function Classical

section Bits
variable {T f : ℕ}

lemma maskBit_lt (i : Fin T) (b : Sets T f → Bool) : maskBit i b < 2 := Nat.mod_lt _ two_pos

lemma mask_eq (i : Fin T) (b : Fin 13 → Sets T f → Bool) :
    mask i b = (finFunctionFinEquiv fun l : Fin 13 => (⟨maskBit i (b l), maskBit_lt i _⟩ : Fin 2)).val := by
  rw [finFunctionFinEquiv_apply, mask]
  exact sum_congr rfl fun l _ => mul_comm _ _

lemma mask_lt (i : Fin T) (b : Fin 13 → Sets T f → Bool) : mask i b < 2 ^ 13 := by
  rw [mask_eq]
  exact Fin.is_lt _

/-- The sum of bits is the kept bit plus the sum over the other sets. -/
lemma bitSum_update {i : Fin T} (b : Sets T f → Bool) {U : Sets T f} (hU : i ∉ U.1) (x : Bool) :
    bitSum i (update b U x) = x.toNat + ∑ V ∈ univ.erase U, without i (fun V => (b V).toNat) V := by
  rw [bitSum, value, ← add_sum_erase _ _ (mem_univ U)]
  congr 1
  · simp [without, hU]
  · exact sum_congr rfl fun V hV => by simp only [without, update_of_ne (ne_of_mem_erase hV)]

lemma kept_bijective {i : Fin T} (b : Fin 13 → Sets T f → Bool) {kept : Fin 13 → Sets T f} (hk : ∀ l, i ∉ (kept l).1) :
    Bijective fun x : Fin 13 → Bool => (mask i fun l => update (b l) (kept l) (x l) : Score) := by
  have inj : Injective fun x : Fin 13 → Bool => (mask i fun l => update (b l) (kept l) (x l) : Score) := by
    intro x y h
    have h1 := congrArg ZMod.val h
    simp only [ZMod.val_cast_of_lt (mask_lt i _)] at h1
    rw [mask_eq, mask_eq] at h1
    have h2 := finFunctionFinEquiv.injective (Fin.ext h1)
    funext l
    have h3 := congrArg Fin.val (congrFun h2 l)
    simp only [maskBit, bitSum_update _ (hk l)] at h3
    cases hx : x l <;> cases hy : y l <;> simp only [hx, hy, Bool.toNat_true, Bool.toNat_false] at h3 ⊢ <;> omega
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by
    rw [ZMod.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]⟩

theorem keptBits : KeptBits := fun _ _ => ⟨mask_lt, fun _ _ _ _ b _ hk =>
  unif_map_equiv (Equiv.piCongrRight fun x => Equiv.ofBijective _ (kept_bijective (b x) (hk x)))⟩
end Bits

/-- A distribution that each shift keeps is uniform. -/
lemma eq_unif_of_shift {G : Type} [AddGroup G] [Fintype G] (p : PMF G) (h : ∀ y, p.map (· + y) = p) : p = unif G := by
  refine ext_mean fun g => ?_
  calc mean p g = mean (unif G) fun y => mean (p.map (· + y)) g := by simp only [h, mean_const]
    _ = mean p fun x => mean ((unif G).map (x + ·)) g := by
        simp only [mean_map]
        exact mean_comm ..
    _ = mean (unif G) g := by simp only [unif_map_add, mean_const]

variable {ι : Type} [DecidableEq ι] {A H : Finset ι}

lemma masked_joined (hH : H ⊆ A) (E : ℤ) (ρ known : ι → Score) :
    masked E A (joined H ρ known) = E + ∑ i ∈ H, ρ i + ∑ j ∈ A \ H, known j := by
  have a : ∑ j ∈ A \ H, joined H ρ known j = ∑ j ∈ A \ H, known j := sum_congr rfl fun j hj => if_neg (mem_sdiff.1 hj).2
  have b : ∑ j ∈ H, joined H ρ known j = ∑ j ∈ H, ρ j := sum_congr rfl fun j hj => if_pos hj
  rw [masked, ← sum_sdiff hH, a, b]
  ring

theorem hides : Hides := by
  intro ι Ω _ _ A H l known μ E n hH hl
  refine ⟨congrArg μ.bind (funext fun ω => ?_), fun ω ρ => ?_⟩
  · have key : (unif (ι → Score)).map (fun ρ =>
        (masked (E ω) A (joined H ρ known), fun i : H.erase l => shown (n ω i) (ρ i))) = unif _ := by
      refine eq_unif_of_shift _ fun y => ?_
      let e : ι → Score := fun i => if h : i ∈ H.erase l then -y.2 ⟨i, h⟩ else y.1 + ∑ j, y.2 j
      have sum : ∑ i ∈ H, e i = y.1 := by
        rw [← add_sum_erase _ _ hl, ← sum_coe_sort (H.erase l)]
        have a : e l = y.1 + ∑ j, y.2 j := dif_neg (notMem_erase l H)
        have b : ∀ j : H.erase l, e j = -y.2 j := fun j => dif_pos j.2
        simp only [a, b, sum_neg_distrib, add_neg_cancel_right]
      conv_rhs => rw [← unif_map_add e]
      rw [PMF.map_comp, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun ρ => ?_)
      refine Prod.ext ?_ (funext fun j => ?_)
      · simp only [comp, Prod.fst_add, masked_joined hH, Pi.add_apply, sum_add_distrib, sum]
        ring
      · have b : e j = -y.2 j := dif_pos j.2
        simp only [comp, Prod.snd_add, Pi.add_apply, shown, b]
        ring
    rw [← key, PMF.map_comp]
    rfl
  · rw [masked_joined hH, ← add_sum_erase _ ρ hl, ← add_sum_erase _ (n ω) hl]
    simp only [shown, sum_sub_distrib]
    push_cast
    ring

end Pingo.Coin.Proof
