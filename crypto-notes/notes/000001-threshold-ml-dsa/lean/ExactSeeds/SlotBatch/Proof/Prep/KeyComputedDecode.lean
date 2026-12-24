import ExactSeeds.SlotBatch.Proof.Prep.KeyComputedLines
import ExactSeeds.Prep.Proof.ComputedDecode
import Common.Regularity.Proof.Ring
/-! # The openings of a run of key generation, read back from their replies -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key.Values
open Classical Finset Function KeyBatch Lines Matrix Key.Design
open Common hiding shown part weight
open ExactSeeds.Prep (Ring)
open ExactSeeds.Prep.Key.Design (since through line)
open SeedEngine.Setting (known)
open ExactSeeds.Proof
open ExactSeeds.Prep.Design (bits)
open scoped BigOperators
open ExactSeeds.Proof.KeyBatch
open ExactSeeds.Prep.Proof (bits_num bits_eq)

variable {D : Design}
theorem decode_congr {e e' : D.setting.Replies} (a : ∀ x, e (.opens x) = e' (.opens x)) (b : ∀ l, e (.cube l) = e' (.cube l))
    (c : ∀ j, e (.diff j) = e' (.diff j)) (d : ∀ i k, e (.seed i k) = e' (.seed i k)) (f : ∀ k, e (.image k) = e' (.image k)) :
    D.decode e = D.decode e' := by
  simp only [decode, a, b, c, d, f]
theorem decode_pub (y : D.Order) (e : D.setting.Replies) : D.decode ((flat y).pub e) = D.decode e :=
  decode_congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl
theorem through_in (o v ρ i) : D.through o v ρ (.inl i) = v i := by cases ρ <;> rfl
theorem through_node (o v) {ρ : ℕ} {n : D.Node} (h : D.round n ≤ ρ) :
    D.through o v ρ (.inr n) = D.through o v (D.round n) (.inr n) := by
  induction h with
  | refl => rfl
  | @step m b ih => exact (if_neg (by have : D.round n ≤ m := b; omega)).trans ih

/-- All openings as far as they stand before round `ρ`. -/
def seen (D : Design) (o : Opened D.c D.g) (ρ : ℕ) : Opened D.c D.g := D.decode fun p => if D.when p < ρ then D.read o p else 0
variable (x : Run D.c D.g) {ρ : ℕ}
theorem seen_cube (h : 2 < ρ) : (seen D x.opened ρ).cube = x.cube :=
  funext fun _ => (congrArg D.toQ.symm (if_pos h)).trans (D.toQ.symm_apply_apply _)
theorem seen_diff (h : D.times.diff < ρ) : (seen D x.opened ρ).diff = x.diff :=
  funext fun _ => (congrArg D.toQ.symm (if_pos h)).trans (D.toQ.symm_apply_apply _)
theorem seen_t (h : D.times.seed + 1 < ρ) : (seen D x.opened ρ).t = some (x.opened.t.getD 0) :=
  congrArg some (funext fun _ => (congrArg D.toQ.symm (if_pos h)).trans (D.toQ.symm_apply_apply _))
theorem bit_rho (i : Fin 32) (k : Fin 8) : bit (x.rho i) k = x.ξ.bits i k := by
  rw [Run.rho, Fin.val_ofNat, Nat.mod_eq_of_lt (show number _ < 256 from num_lt 8 _), number, bit_num, below, if_pos k.2, dif_pos k.2]
theorem seen_rho (h : D.times.seed < ρ) : (seen D x.opened ρ).rho = x.rho :=
  funext fun i => congrArg (fun b => Fin.ofNat 256 (number b)) (funext fun k => (if_pos h).trans (bit_rho x i k))
theorem top_some {i : Fin (D.g * 5)} {s : ℕ} (e : x.early.top i = some s) : s = x.ten i ∧ s / 2 ^ 6 % 2 ^ 4 = s / 2 ^ 6 ∧ s / 2 ^ 6 ≠ 0 := by
  obtain ⟨a, b⟩ := shown_some (show shown 0 (x.ten i) = some s from e)
  have lt : x.ten i < 2 ^ 10 := Nat.mod_lt _ (by decide)
  omega
theorem high_eq (h : D.times.high < ρ) (i : Fin (D.g * 5)) : bits 4 (fun k : Fin 4 =>
    if D.when (.opens (i, .inl k)) < ρ then D.read x.opened (.opens (i, .inl k)) else 0) =
      (x.early.top i).getD 0 / 2 ^ 6 % 2 ^ 4 := by
  rw [← num_bit]
  exact bits_num le_rfl _ _ fun k _ => (if_pos h).trans (bit_div ..).symm
theorem seen_kept (h : D.times.high < ρ) (i : Fin (D.g * 5)) : (seen D x.opened ρ).top i ≠ none ↔ x.early.top i ≠ none := by
  simp only [seen, decode, high_eq x h]
  cases e : x.early.top i with
  | none => simp
  | some s => rw [Option.getD_some, (top_some x e).2.1, if_neg (top_some x e).2.2]; simp
theorem seen_top (h : D.times.high + 1 < ρ) : (seen D x.opened ρ).top = x.early.top := by
  funext i
  have low : bits 6 (fun k : Fin 6 => if D.when (.opens (i, .inr k)) < ρ then D.read x.opened (.opens (i, .inr k)) else 0) =
      (x.early.top i).getD 0 % 2 ^ 6 := by
    rw [← num_bit]
    exact bits_num le_rfl _ _ fun k _ => if_pos h
  simp only [seen, decode, high_eq x (Nat.lt_of_succ_lt h), low]
  cases e : x.early.top i with
  | none => simp
  | some s => rw [Option.getD_some, (top_some x e).2.1, if_neg (top_some x e).2.2, Nat.div_add_mod]
theorem seen_early (hT : D.times.Ok) (h : D.times.high + 1 < ρ) : (seen D x.opened ρ).toEarly = x.early := by
  obtain ⟨a, b, c, -⟩ := hT
  have := (a .wide).2.2
  show (⟨_, _, _⟩ : Early _ _) = ⟨_, _, _⟩
  exact congr (congr (congrArg _ (seen_cube x (by omega))) (seen_diff x (by omega))) (seen_top x h)
theorem seen_full (hT : D.times.Ok) (h : D.times.high < ρ) : (seen D x.opened ρ).Full ↔ x.early.Full := by
  obtain ⟨a, b, c, -⟩ := hT
  have := (a .wide).2.2
  simp only [Early.Full, seen_cube x (show 2 < ρ by omega), seen_kept x h]
  rfl

/-! ## Places of the key -/

/-- The sum over the coefficients that stand at a place is the entry of the list of kept values. -/
theorem sum_stands {R : Type} [AddCommMonoid R] {o : Early D.c D.g} (f : o.Full) (v : Fin (D.g * 5) → R) (k : ℕ) :
    ∑ i, (if Stands o i k then v i else 0) = (marked (o.top · ≠ none) v).getD k 0 := by
  rw [getD_rank]
  exact sum_congr rfl fun i _ => @if_congr _ _ _ (_) (_) _ _ _ _ (and_iff_right f) rfl rfl
theorem getD_lay {R : Type} [Zero R] (o : Early D.c D.g) (v : Fin (D.g * 5) → R) (k : Fin 2816) :
    (List.ofFn (o.lay v).1 ++ List.ofFn (o.lay v).2).getD k 0 = (marked (o.top · ≠ none) v).getD k 0 := by
  rw [lay_eq]
  by_cases a : k.val < 1280
  · rw [List.getD_append _ _ _ _ (by rwa [List.length_ofFn]), List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega),
      List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
    exact congrArg (List.getD _ · 0) (by simp only [List.length_ofFn]; omega)
/-- The form of a place of `t` on the wires of the coefficients. -/
theorem image_eq (k : Fin (6 * 256)) : ∑ i, (∑ z : Fin (5 * 256) with Stands x.early i z.val, (x.expandA x.rho).app (Pi.single z 1) k +
    if Stands x.early i (1280 + k) then 1 else 0) * x.wire i = x.opened.t.getD 0 k := by
  by_cases f : x.early.Full
  · have e (w : Vec 5 Fq) : (x.expandA x.rho).app w k = ∑ z, w z * (x.expandA x.rho).app (Pi.single z 1) k := by
      conv_lhs => rw [pi_eq_sum_univ' w, Regularity.app_sum, Finset.sum_apply]
      exact sum_congr rfl fun t _ => by rw [Regularity.app_smul]; rfl
    simp only [Run.opened, Run.key, if_pos f, Option.map_some, Option.getD_some, Pi.add_apply, lay_eq]
    rw [e]
    simp only [← sum_stands f, add_mul, sum_add_distrib, sum_mul, sum_filter, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    simp only [mul_comm (x.wire _)]
  · simp only [Run.opened, Run.key, if_neg f, Option.map_none, Option.getD_none, Pi.zero_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [if_neg fun a => f a.1, sum_eq_zero fun z hz => (f (mem_filter.1 hz).2.1).elim, add_zero, zero_mul]
/-- The form of a difference on the wires of the coefficients. -/
theorem packed_eq {g : ℕ} (s : ℕ → Fq) (j : Fin g) :
    ∑ i : Fin (g * 5), (if i.divNat = j then 16 ^ i.modNat.val else 0) * s i + (4 * 69905 + 2 ^ 20 - 8191) = packed s j := by
  have e : ∑ i : Fin (g * 5), (if i.divNat = j then 16 ^ i.modNat.val else 0) * s i = ∑ e : Fin 5, 16 ^ e.val * s (5 * j + e) := by
    have a (z : Fin g × Fin 5) : (finProdFinEquiv z).divNat = z.1 := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply z)
    have b (z : Fin g × Fin 5) : (finProdFinEquiv z).modNat = z.2 := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply z)
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_eq_single j]
    · refine sum_congr rfl fun e _ => ?_
      rw [a, b, if_pos rfl]
      exact congrArg (fun n => _ * s n) (Nat.add_comm ..)
    · exact fun j' _ ne => sum_eq_zero fun e _ => by rw [a, if_neg ne, zero_mul]
    · simp
  rw [e, packed]
  simp only [Fin.sum_univ_five, Fin.coe_ofNat_eq_mod]
  ring
end ExactSeeds.SlotBatch.Prep.Key.Values
