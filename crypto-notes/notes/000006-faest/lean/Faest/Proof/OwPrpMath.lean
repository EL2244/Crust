import Faest.Proof.ProbBasic
import Faest.Spec.Games
/-! Counting lemmas for the reduction from one-wayness to PRP security. -/
namespace Faest
open Prog Enum

/-- An injective map into a larger type loses at most the ratio of the sizes. -/
theorem avg_inj_le {α β : Type} [Enum α] [Enum β] [Nonempty α] [Nonempty β] (e : α → β)
    (hi : ∀ a b, e a = e b → a = b) {g : β → Rat} (hg : ∀ b, 0 ≤ g b) :
    avg (fun a => g (e a)) ≤ (card β : Rat) / card α * avg g := by
  have h := lsum_le_of_subset (l₁ := (elems : List α).map e) (l₂ := elems)
    (nodup_map_of_inj nodup hi) (fun b _ => complete b) (f := g) (fun b _ => hg b)
  rw [lsum_map] at h
  have ha := card_pos' (α := α); have hb := card_pos' (α := β)
  have : (card β : Rat) / card α * avg g = lsum elems g / card α := by
    simp only [avg]; grind
  rw [this]; exact div_le_div_right' (Rat.le_of_lt ha) h

/-- The probability that the inverter returns the very key used, against a uniform image. -/
theorem avg_same_key {K Y : Type} [Enum K] [Enum Y] [Nonempty K] [Nonempty Y] (F : K → Y)
    (I : Y → Prog Sig.empty K) (V : Y → K → Prop) (hV : ∀ y k, V y k → F k = y) :
    avg (fun y => (I y).expect fun k' => ind (V y k')) =
      (card K : Rat) / card Y * avg fun k => (I (F k)).expect fun k' => ind (V (F k) k' ∧ k' = k) := by
  have h1 : ∀ k, ((I (F k)).expect fun k' => ind (V (F k) k' ∧ k' = k)) =
      lsum elems fun y => (I y).expect fun k' => ind (k = k') * ind (V y k') := by
    intro k
    have : ∀ y, ((I y).expect fun k' => ind (k = k') * ind (V y k')) =
        ind (y = F k) * (I (F k)).expect fun k' => ind (V (F k) k' ∧ k' = k) := by
      intro y
      by_cases hy : y = F k
      · subst hy
        rw [ind_true rfl, Rat.one_mul]
        congr 1; funext k'
        rw [← ind_and]; exact ind_congr ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩
      · rw [ind_false hy, Rat.zero_mul, ← expect_const (I y) 0]
        congr 1; funext k'
        rw [← ind_and]; exact ind_false fun h => hy (by rw [h.1]; exact (hV _ _ h.2).symm)
    simp only [this, lsum_mul_right]
    rw [lsum_ind_eq_of_nodup nodup, ind_true (complete _), Rat.one_mul]
  have h2 : lsum elems (fun k => (I (F k)).expect fun k' => ind (V (F k) k' ∧ k' = k)) =
      lsum elems fun y => (I y).expect fun k' => ind (V y k') := by
    simp only [h1]
    rw [lsum_comm]
    refine lsum_congr fun y _ => ?_
    rw [← expect_lsum]
    congr 1; funext k'
    rw [lsum_mul_right, lsum_ind_eq_of_nodup nodup, ind_true (complete _), Rat.one_mul]
  have ha := card_pos' (α := K); have hb := card_pos' (α := Y)
  simp only [avg, h2]; grind

theorem keyGen_le (C : Ctx) (hl : 2 ≤ C.P.lam) {g : C.Key × PK C.P → Rat} (hg : ∀ a, 0 ≤ g a) :
    (C.keyGen (S := Sig.empty)).expect g ≤
      4 / 3 * avg fun x : BitVec C.P.nx => avg fun k : C.Key => g (k, ⟨x, C.owf x k⟩) := by
  simp only [Ctx.keyGen, expect_unif, expect_bind, expect_bits, expect_pure]
  rw [avg_comm (fun (x : BitVec C.P.nx) (k : C.Key) => g (k, ⟨x, C.owf x k⟩))]
  have hp : 2 ^ C.P.lam = 4 * 2 ^ (C.P.lam - 2) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hl
    rw [hn, Nat.pow_add, Nat.add_sub_cancel_left]
  have h := avg_inj_le (fun p : Fin 3 × BitVec (C.P.lam - 2) =>
      (BitVec.ofNat C.P.lam (4 * p.2.toNat + p.1.val) : C.Key)) (fun a b hab => by
      have := congrArg BitVec.toNat hab
      have ha := a.2.isLt; have hb := b.2.isLt; have := a.1.isLt; have := b.1.isLt
      simp only [BitVec.toNat_ofNat] at *
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at *
      exact Prod.ext (Fin.ext (by omega)) (BitVec.eq_of_toNat_eq (by omega)))
    (g := fun k => avg fun x : BitVec C.P.nx => g (k, ⟨x, C.owf x k⟩)) fun k => avg_nonneg fun _ => hg _
  rw [avg_prod] at h
  have hc : (card C.Key : Rat) / card (Fin 3 × BitVec (C.P.lam - 2)) = 4 / 3 := by
    have : (0 : Rat) < (2 ^ (C.P.lam - 2) : Nat) := Rat.natCast_pos.2 (Nat.two_pow_pos _)
    simp only [card_prod, card_fin, card_bitVec, hp, Rat.natCast_mul]
    simp only [Rat.natCast_ofNat] at *
    grind
  rw [hc] at h; exact h

end Faest
