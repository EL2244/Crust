import Refine.RimeStamped.Abs
/-! # The bytes of commitments and totals -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
open Common Rust Rime.Mldsa87.Encoding Joined
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {r K : ℕ}
def topBytes (x : Mldsa87.Bound r) : Bytes := bitPack (23 - r) fun i => (x i).val
theorem topBytes_length (x : Mldsa87.Bound r) : (topBytes x).length = 256 * (23 - r) := by rw [topBytes, bitPack_length]; omega
theorem tops_row (x : Fin K → Mldsa87.Bound r) : tops x = (List.finRange K).flatMap fun k => B.bytes (fix (256 * (23 - r)) (topBytes (x k))) := by
  simp only [bytes_fix_self _ (topBytes_length _), tops, List.ofFn_eq_map, List.flatMap_map]; rfl
theorem tops_length (x : Fin K → Mldsa87.Bound r) : (tops x).length = 256 * (23 - r) * K := by rw [tops_row, row_length]; simp
theorem field_tops (x : Fin K → Mldsa87.Bound r) (k : Fin K) (i : Fin (8 * 256)) :
    (streamOf (tops x)).field 0 (23 - r) (2048 * k + i) = (x k i).val := by
  have e : ((tops x).drop (256 * (23 - r) * k)).take (256 * (23 - r)) = topBytes (x k) := by
    rw [tops_row, row_slot _ _ (j := k) (by simp), bytes_fix_self _ (topBytes_length _)]
  rw [show 2048 * k.val + i.val = 8 * (256 * k) + i by ring, field_shift,
    field_congr (o' := streamOf (topBytes (x k))) (a' := 0) (n := 256) (by omega) i.isLt fun p hp => by
      rw [← e, show 0 + (23 - r) * (256 * k.val) = 256 * (23 - r) * k by ring]
      simp [streamOf, List.getD_eq_getElem?_getD, show p < 256 * (23 - r) by omega]]
  exact field_bitPack (n := 256) (by omega) (fun i => (x k i).val) (fun i => (x k i).isLt) i
/-- The values of all parts in a row, packed at once. -/
theorem bitPack_tops (x : Fin K → Mldsa87.Bound r) (f : ℕ → ℕ) (h : ∀ (k : Fin K) (i : Fin (8 * 256)), f (2048 * k + i) = (x k i).val)
    {n : ℕ} (hn : n = 8 * (256 * K)) : bitPack (23 - r) (fun i : Fin n => f i) = tops x := by
  subst hn
  rw [← bitPack_field (n := 256 * K) (b := 23 - r) (by omega) (tops x) (by rw [tops_length]; ring)]
  congr 1; funext i
  have := i.isLt
  have e := h ⟨i / 2048, by omega⟩ ⟨i % 2048, by omega⟩
  rw [← field_tops, Nat.div_add_mod] at e
  exact e
theorem tops_of (y : Bytes) (hy : y.length = 256 * (23 - r) * K) : ∃ x : Fin K → Mldsa87.Bound r, tops x = y :=
  ⟨fun k i => ⟨(streamOf y).field 0 (23 - r) (2048 * k + i), field_lt ..⟩, by
    rw [← bitPack_tops _ (fun i => (streamOf y).field 0 (23 - r) i) (fun k i => rfl) rfl]
    exact bitPack_field (n := 256 * K) (by omega) y (by rw [hy]; ring)⟩
theorem tops_inj {x y : Fin K → Mldsa87.Bound r} (h : tops x = tops y) : x = y :=
  funext fun k => funext fun i => Fin.ext (by rw [← field_tops, h, field_tops])
theorem totalBytes_length (hρ : ρ ∈ served) (x : Wh ρ) : (totalBytes x).length = 2560 * ρ.K + 4608 * ρ.m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, nu, -⟩ := sizes ρ hρ
  rw [totalBytes, List.length_append, tops_length, tops_length, nu]
theorem totalBytes_of (hρ : ρ ∈ served) (y : Bytes) (hy : y.length = 2560 * ρ.K + 4608 * ρ.m) : ∃ x : Wh ρ, totalBytes x = y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, nu, -⟩ := sizes ρ hρ
  obtain ⟨a, ha⟩ := tops_of (r := 13) (K := ρ.K) (y.take (2560 * ρ.K)) (by rw [List.length_take]; omega)
  obtain ⟨b, hb⟩ := tops_of (r := ρ.nu) (K := ρ.m) (y.drop (2560 * ρ.K)) (by rw [List.length_drop, nu]; omega)
  exact ⟨(a, b), by rw [totalBytes, ha, hb, List.take_append_drop]⟩
theorem totalBytes_inj {x y : Wh ρ} (h : totalBytes x = totalBytes y) : x = y := by
  obtain ⟨a, b⟩ := List.append_inj h (by rw [tops_length, tops_length])
  exact Prod.ext (tops_inj a) (tops_inj b)
end Rime.Mldsa87.StampedTie
