import Refine.RimeOpen.Proof.Links
import Refine.Rime.Proof.SessionBytes
/-! # Padded values of any width -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
variable {t K : ℕ}
theorem wrapBytes_len (x : Wrap t) : (wrapBytes x).length = 192 * bits t := by
  simp only [wrapBytes, bitPack_length]; omega
theorem wraps_row_t (x : Fin K → Wrap t) : wraps x = (List.finRange K).flatMap fun k => B.bytes (fix (192 * bits t) (wrapBytes (x k))) := by
  simp only [bytes_fix_self _ (wrapBytes_len _), wraps, List.ofFn_eq_map, List.flatMap_map]
theorem wraps_len_t (x : Fin K → Wrap t) : (wraps x).length = 192 * bits t * K := by rw [wraps_row_t, row_length]; simp
theorem wrap_lt_t (x : ZMod (2 ^ bits t)) : x.val < 2 ^ bits t := ZMod.val_lt x
theorem wrap_val_t (o : Stream) (a : ℕ) (i) : (o.wrap t a i).val = o.field a (bits t) i := by
  rw [Stream.wrap, ZMod.val_natCast, Nat.mod_eq_of_lt (field_lt ..)]
theorem field_wraps_t (hb : bits t ≤ 25) (x : Fin K → Wrap t) (k : Fin K) (i : Fin (6 * 256)) :
    (streamOf (wraps x)).field (192 * bits t * k) (bits t) i = (x k i).val := by
  have e : ((wraps x).drop (192 * bits t * k)).take (192 * bits t) = wrapBytes (x k) := by
    rw [wraps_row_t, row_slot _ _ (j := k) (by simp), bytes_fix_self _ (wrapBytes_len _)]
  rw [field_congr (o' := streamOf (wrapBytes (x k))) (a' := 0) (n := 192) hb i.isLt fun p hp => by
    rw [← e]; simp [streamOf, List.getD_eq_getElem?_getD, show p < 192 * bits t by rw [mul_comm]; exact hp]]
  exact field_bitPack (n := 192) hb (fun i => (x k i).val) (fun i => wrap_lt_t _) i
theorem bitPack_wraps_t (hb : bits t ≤ 25) (x : Fin K → Wrap t) (f : ℕ → ℕ) (h : ∀ (k : Fin K) (i : Fin (6 * 256)), f (1536 * k + i) = (x k i).val)
    {n : ℕ} (hn : n = 8 * (192 * K)) : bitPack (bits t) (fun i : Fin n => f i) = wraps x := by
  subst hn
  rw [← bitPack_field (n := 192 * K) (b := bits t) hb (wraps x) (by rw [wraps_len_t]; ring)]
  congr 1; funext i
  have := i.isLt
  have e := h ⟨i / 1536, by omega⟩ ⟨i % 1536, by omega⟩
  rw [← field_wraps_t hb, Nat.div_add_mod] at e
  rw [e]; dsimp only
  conv_rhs => rw [show i.val = 8 * (192 * (i / 1536)) + i % 1536 by omega, field_shift]
  congr 1; ring
theorem wraps_of_t (hb : bits t ≤ 25) (y : Bytes) (hy : y.length = 192 * bits t * K) :
    wraps (fun k : Fin K => (streamOf y).wrap t (192 * bits t * k)) = y := by
  rw [← bitPack_wraps_t hb _ (fun i => (streamOf y).field 0 (bits t) i) (fun k i => ?_) rfl]
  · exact bitPack_field (n := 192 * K) hb y (by rw [hy]; ring)
  · rw [wrap_val_t, show 1536 * k.val + i.val = 8 * (192 * k) + i by ring, field_shift]; congr 1; ring
theorem wraps_inj_t (hb : bits t ≤ 25) {x y : Fin K → Wrap t} (h : wraps x = wraps y) : x = y :=
  funext fun k => funext fun i => ZMod.val_injective _ (by rw [← field_wraps_t hb, h, field_wraps_t hb])
end Rime.Tie.OpenTie
