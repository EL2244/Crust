import Refine.FrazilLarge.Statement.Model
import Refine.FrazilLarge.Proof.List.Small
import Refine.FrazilLarge.Proof.Profile.Seats
import Common.Tools.RingConj
/-! # The response is that of the model -/
noncomputable section
namespace Refine.FrazilLarge.Model
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open Common (Vec scale)
open Common.Negacyclic (mul ringMul_eq elt)
open _root_.LargeTables.Wire (Rings Mine part)
open _root_.MoulinCores (Chal)
open Finset

variable {π : LargeTables.Profile} {R : Rings π}
/-- Each coefficient of c meets one turn at one place. -/
theorem part_sum (z : 0 < R.κz) (c : Chal) (F : Fin R.κz → Fin 256 → Fq) :
    ∑ ς, ∑ e, F ς e * (part c ς e : ℤ) = ∑ e : Fin 256, (c e : Fq) * F ⟨e % R.κz, Nat.mod_lt _ z⟩ ⟨e - e % R.κz, by omega⟩ := by
  have one (ς : Fin R.κz) (e : Fin 256) : F ς e * (part c ς e : ℤ) =
      ∑ d : Fin 256, if R.κz ∣ e.val ∧ d.val = e.val + ς.val then c d * F ς e else 0 := by
    unfold LargeTables.Wire.part
    split
    · simp only [sum_filter, Int.cast_sum, mul_sum, true_and, *]
      exact sum_congr rfl fun d _ => by split <;> simp [mul_comm]
    · simp [*]
  simp only [one]
  rw [sum_congr rfl fun ς _ => sum_comm, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  have a := Nat.mod_le d.val R.κz
  rw [sum_eq_single ⟨d % R.κz, Nat.mod_lt _ z⟩, sum_eq_single ⟨d - d % R.κz, by omega⟩, if_pos ⟨Nat.dvd_sub_mod _, by simp only; omega⟩]
  · exact fun e _ ne => if_neg fun h => ne (Fin.ext (by have := h.2; simp only at this ⊢; omega))
  · simp
  · refine fun ς _ ne => sum_eq_zero fun e _ => if_neg fun h => ne (Fin.ext ?_)
    obtain ⟨⟨k, hk⟩, h⟩ := h
    simp only [h, hk, Nat.mul_add_mod, Nat.mod_eq_of_lt ς.isLt]
  · simp
/-- The word that respond reads. -/
theorem word_at {κ n : ℕ} (h : κ = 1 ∧ n = 256 ∨ κ = 2 ∧ n = 128 ∨ κ = 4 ∧ n = 64 ∨ κ = 8 ∧ n = 32 ∨ κ = 16 ∧ n = 16) {x v : ℕ → Fq}
    (T : ∀ τ < κ, ∀ l < 5, ∀ a < n, ∀ d < n, v (2 * n * (5 * τ + l) + n + a - d) =
      if d ≤ a then x (n * (5 * τ + l) + a - d) else -x (n * (5 * τ + l) + a + n - d))
    {i e k : ℕ} (hi : i < 1280) (he : e < 256) (hk : k = (256 - (e - e % κ) + i % 256) % 256 + 256 * (i / 256)) :
    (if e - e % κ ≤ i % 256 then (if κ ∣ k then x (5 * n * (e % κ) + k / κ) else 0) else -(if κ ∣ k then x (5 * n * (e % κ) + k / κ) else 0)) =
      if κ ∣ i then v (2 * n * (5 * (e % κ) + i / κ / n) + n + i / κ % n - e / κ) else 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    rw [T _ (by omega) _ (by omega) _ (by omega) _ (by omega)]
    split_ifs
    all_goals first | omega | (congr 2; omega) | simp
/-- **The response.** -/
theorem response_eq {p : Profile} (hp : Listed p) (z : R.κz = turnsOf p) (m : Mine R) (a) (c : Chal) (μ x v : List U32) (hμ : μ.length = bundles p)
    (hv : Laid (256 / turnsOf p) x v) (e : (m.attempt a).μ = spread (turnsOf p) (res μ[·]!))
    (ht : ∀ ς, m.key.turn ς = spread (turnsOf p) fun b => res x[bundles p * ς + b]!) :
    m.response a c = spread (turnsOf p) fun b => ((respond (.ofFn c) μ v).getD b 0 : ℕ) := by
  obtain ⟨s, hs, es⟩ := hp.seated.turns_pow
  have T := Lists.turns s hs x v (es ▸ hv)
  have cs := hp.seated.bundles_cases
  rw [← es] at T
  generalize turnsOf p = κ at *
  obtain ⟨n, hn⟩ : ∃ n, n = 256 / κ := ⟨_, rfl⟩
  have h : κ = 1 ∧ n = 256 ∨ κ = 2 ∧ n = 128 ∨ κ = 4 ∧ n = 64 ∨ κ = 8 ∧ n = 32 ∨ κ = 16 ∧ n = 16 := by
    rcases cs with e | e | e | e | e <;> simp [hn, e.1]
  have b : bundles p = 5 * n ∧ 256 / n = κ := by rcases h with e | e | e | e | e <;> simp_all
  rw [← hn] at T
  subst z
  funext i
  have lt : i.val / R.κz < μ.length := by rcases h with e | e | e | e | e <;> rw [hμ, b.1, e.1, e.2] <;> omega
  have five : μ.length / 5 = n := by omega
  simp only [Mine.response, Pi.add_apply, Finset.sum_apply, scale, ringMul_eq]
  simp only [Common.Negacyclic.mul_comm' _ (elt _ _)]
  simp only [mul]
  rw [part_sum (by omega) c fun ς e => if e ≤ i.modNat then elt (m.key.turn ς) i.divNat (i.modNat - e) else -elt (m.key.turn ς) i.divNat (i.modNat - e)]
  simp only [ht, e, elt, spread, b.1]
  refine (congrArg (_ + ·) (sum_congr rfl fun d _ => congrArg ((c d : Fq) * ·)
    (word_at h (x := fun j => res x[j]!) (v := fun j => res v[j]!) T i.isLt d.isLt rfl))).trans ?_
  split
  · simp only [respond, five, b.2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some,
      ZMod.natCast_zmod_val, sum_range, List.getElem?_ofFn, Fin.isLt, dif_pos, Fin.eta]
  · simp

end Refine.FrazilLarge.Model
