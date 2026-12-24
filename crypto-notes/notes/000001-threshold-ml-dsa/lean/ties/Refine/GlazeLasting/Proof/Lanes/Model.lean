import Refine.GlazeLasting.Proof.Lanes.Lane
/-! # A lane on numbered values is the model's lane -/
noncomputable section
namespace Refine.GlazeLasting.Lanes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical
open Glaze (F Four Runs Flow cshake stream firstKept draws)
open Glaze.Argument (sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Coin (Has word_zero word_one)

open _root_.Glaze.Lasting (root Sq Draw seven_no_square)
open Finset

theorem card_below {n m : ℕ} (p : ℕ → Prop) {d : DecidablePred p} (T : Finset (Fin n)) (hT : ∀ i, i ∈ T ↔ p i.val ∧ i.val < m) (h : m ≤ n) : T.card = Nat.count p m := by
  rw [Nat.count_eq_card_filter_range, ← card_image_of_injective T Fin.val_injective]
  congr 1
  ext x
  simp only [mem_image, mem_filter, mem_range, hT]
  exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi.symm, fun hx => ⟨⟨x, by omega⟩, hx.symm, rfl⟩⟩
theorem placeOf_inl {ns nm i : ℕ} (p : ℕ → Prop) (h : i < ns) : placeOf ns nm p i = Nat.count p nm + i := by
  rw [placeOf, if_neg (by omega), Nat.count_of_forall (n := i) fun j hj x => by omega]
theorem placeOf_inr {ns nm m : ℕ} (p : ℕ → Prop) : placeOf ns nm p (ns + m) = if p m then Nat.count p m else Nat.count p nm + ns + Nat.count (¬ p ·) m := by
  rw [placeOf, Nat.add_sub_cancel_left, Nat.count_add, Nat.count_of_forall (n := ns) fun j hj x => by omega, Nat.add_assoc]
  refine if_congr (by simp) rfl ?_
  congr 3
  funext k; simp
variable {L : Layout}
theorem all_map {α : Type} (g : Sq L.sources L.masks → α) (G : ℕ → α) (h : ∀ s, g s = G (L.number s)) : L.all.map g = (List.range L.squares).map G := by
  have e (n : ℕ) (f : ℕ → α) : (List.finRange n).map (fun i => f i.val) = (List.range n).map f := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl
  unfold Layout.all Layout.squares
  rw [List.range_add, List.map_append, List.map_append, List.map_map, List.map_map, List.map_map, ← e, ← e]
  congr 1 <;> exact List.map_congr_left fun i _ => h _

variable (f : List (ℕ → F)) (ρ : Draw Moulin.P L.sources (L.masks + 1))
/-- The formulas and the words as numbered values. -/
def flat (L : Layout) (x : ℕ) : F := f[x / L.atoms]! (x % L.atoms)
def psiOf (o : ℕ) : F := if h : o < L.masks + 1 then ρ.1 ⟨o, h⟩ else 0
def omegaOf (s : ℕ) : F := if h : s < L.sources then ρ.2 ⟨s, h⟩ else 0
theorem sumAt_eq {x} (hx : x < L.atoms) : sumAt L (flat f L) (psiOf ρ) x = ∑ o : Fin (L.masks + 1), ρ.1 o * f[o.val]! x := by
  unfold sumAt
  rw [← Fin.sum_univ_eq_sum_range (fun j => psiOf ρ j * flat f L (j * L.atoms + x))]
  refine sum_congr rfl fun o _ => ?_
  rw [psiOf, dif_pos o.2, flat, Nat.add_comm (o.val * L.atoms), Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, Nat.zero_add]
theorem quad_eq (m : Fin L.masks) : sumAt L (flat f L) (psiOf ρ) (L.one + 1 + m) = ∑ o, ρ.1 o * (L.coin f).quad o m :=
  sumAt_eq f ρ (by have := m.2; unfold Layout.atoms; omega)
theorem times_eq : times L (flat f L) (psiOf ρ) = (L.coin f).scale 7 ρ := by
  unfold times Glaze.Lasting.Coin.scale
  exact if_congr (by rw [card_below (fun j => ¬ IsSquare (sumAt L (flat f L) (psiOf ρ) (L.one + 1 + j))) _ (fun i => by simp [quad_eq]) le_rfl]) rfl rfl
theorem gAt_eq (m : Fin L.masks) : gAt L (flat f L) (psiOf ρ) m = (L.coin f).onMask 7 ρ m := by
  rw [gAt, times_eq, quad_eq, Glaze.Lasting.Coin.onMask_eq]
theorem odd_iff (m : Fin L.masks) : m ∈ (L.coin f).odd 7 ρ ↔ ¬ IsSquare (gAt L (flat f L) (psiOf ρ) m) := by
  simp [Glaze.Lasting.Coin.odd, gAt_eq]
theorem place_eq (h : L.masks / 2 ≤ L.sources) (s) : (L.coin f).place 7 ρ s = placeAt L (flat f L) (psiOf ρ) (L.number s) := by
  have c0 := (L.coin f).card_odd_le ρ seven_no_square
  unfold placeAt
  rcases s with i | m
  · have := i.2
    rw [Glaze.Lasting.Coin.place_inl, Layout.number, placeOf_inl _ this, ← card_below _ ((L.coin f).odd 7 ρ) (fun i => by simp [odd_iff]) le_rfl]
    split <;> omega
  · have := m.2
    rw [Glaze.Lasting.Coin.place_inr, Layout.number, placeOf_inr]
    by_cases c : m ∈ (L.coin f).odd 7 ρ
    · rw [if_pos c, if_pos ((odd_iff f ρ m).1 c)]
      exact card_below _ _ (fun i => by rw [mem_filter, odd_iff]; rfl) this.le
    · rw [if_neg c, if_neg fun x => c ((odd_iff f ρ m).2 x), ← card_below _ ((L.coin f).odd 7 ρ) (fun i => by simp [odd_iff]) le_rfl,
        ← card_below _ (((L.coin f).odd 7 ρ)ᶜ.filter (· < m)) (fun i => by rw [mem_filter, mem_compl, odd_iff]; rfl) this.le]
      omega
theorem sc_eq (h : L.masks / 2 ≤ L.sources) (s) : (L.coin f).sc 7 ρ s = scaleAt L (flat f L) (psiOf ρ) (omegaOf ρ) (L.number s) := by
  unfold scaleAt
  rcases s with i | m
  · rw [Layout.number, if_pos i.2, omegaOf, dif_pos i.2]; rfl
  · have c0 := (L.coin f).card_odd_le ρ seven_no_square
    rw [Layout.number, if_neg (by omega), Nat.add_sub_cancel_left, gAt_eq]
    show root ((L.coin f).onMask 7 ρ m / Glaze.Lasting.spareWeight 7 L.masks ((L.coin f).place 7 ρ (.inr m))) = _
    rw [Glaze.Lasting.Coin.place_inr, Glaze.Lasting.spareWeight, ← gAt_eq]
    by_cases c : m ∈ (L.coin f).odd 7 ρ
    · rw [if_pos c, if_pos ((Glaze.Lasting.rank_lt c).trans_le c0), if_pos ((odd_iff f ρ m).1 c), div_eq_mul_inv]
    · rw [if_neg c, if_neg (by omega), if_neg fun x => c ((odd_iff f ρ m).2 x), div_one]
theorem weighed_eq {x} (hx : x < L.atoms) : ∑ o : Fin (L.masks + 1), (L.coin f).ψ 7 ρ (.inr o) * f[o.val]! x = times L (flat f L) (psiOf ρ) * sumAt L (flat f L) (psiOf ρ) x := by
  rw [sumAt_eq f ρ hx, times_eq, mul_sum]
  exact sum_congr rfl fun o _ => mul_assoc ..
theorem number_lt (s : Sq L.sources L.masks) : L.number s < L.squares := by
  rcases s with i | m
  · have := i.2; unfold Layout.number Layout.squares; dsimp only; omega
  · have := m.2; unfold Layout.number Layout.squares; dsimp only; omega
theorem lane_eq (h : L.masks / 2 ≤ L.sources) (q t : ℕ → F) : Lane.of L (L.coin f) ρ q t =
    ⟨(List.range L.squares).map (scaleAt L (flat f L) (psiOf ρ) (omegaOf ρ)), (List.range L.squares).map (placeAt L (flat f L) (psiOf ρ)),
      (List.range (L.squares + 1)).map fun s => -(times L (flat f L) (psiOf ρ) * sumAt L (flat f L) (psiOf ρ) s),
      constantOf L (flat f L) (psiOf ρ) (omegaOf ρ) q t⟩ := by
  have ea : L.atoms = L.squares + 2 + L.masks := rfl
  unfold Lane.of
  congr 1
  · exact all_map _ _ (sc_eq f ρ h)
  · exact all_map _ _ (place_eq f ρ h)
  · rw [List.range_succ, List.map_append, List.map_singleton, ← weighed_eq f ρ (by omega)]
    congr 1
    exact all_map _ _ fun s => by rw [← weighed_eq f ρ (by have := number_lt s; omega)]; rfl
  · unfold Glaze.Lasting.Coin.Lf constantOf
    have e1 : ∑ o : Fin (L.masks + 1), (L.coin f).ψ 7 ρ (.inr o) * (L.coin f).rest o 0 0 = times L (flat f L) (psiOf ρ) * sumAt L (flat f L) (psiOf ρ) L.one := by
      rw [← weighed_eq f ρ (by unfold Layout.one; omega)]
      exact sum_congr rfl fun o _ => by simp [Glaze.Lasting.Coin.rest, Layout.coin]
    have e2 : ∑ o : Fin (L.masks + 1), (L.coin f).ψ 7 ρ (.inr o) * t o = times L (flat f L) (psiOf ρ) * ∑ j ∈ range (L.masks + 1), psiOf ρ j * t j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => psiOf ρ j * t j), times_eq, mul_sum]
      exact sum_congr rfl fun o _ => by rw [psiOf, dif_pos o.2, ← mul_assoc]; rfl
    have e3 : ∑ i : Fin L.sources, (L.coin f).ψ 7 ρ (.inl i) * q i =
        ∑ s ∈ range L.sources, L.weight (placeAt L (flat f L) (psiOf ρ) s) * omegaOf ρ s * omegaOf ρ s * q s := by
      rw [← Fin.sum_univ_eq_sum_range (fun s => L.weight (placeAt L (flat f L) (psiOf ρ) s) * omegaOf ρ s * omegaOf ρ s * q s)]
      refine sum_congr rfl fun i _ => ?_
      rw [omegaOf, dif_pos i.2, ← show _ = placeAt L (flat f L) (psiOf ρ) i.val from place_eq f ρ h (.inl i), mul_assoc (L.weight _), ← sq]; rfl
    rw [Fintype.sum_sum_type, e1]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e2, e3]; ring
theorem placeAt_lt (h : L.masks / 2 ≤ L.sources) : ∀ i ∈ (List.range L.squares).map (placeAt L (flat f L) (psiOf ρ)), i < L.squares := by
  rw [← all_map _ _ (place_eq f ρ h)]
  intro i hi
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hi
  exact (L.coin f).place_lt ρ seven_no_square h s

end Refine.GlazeLasting.Lanes
