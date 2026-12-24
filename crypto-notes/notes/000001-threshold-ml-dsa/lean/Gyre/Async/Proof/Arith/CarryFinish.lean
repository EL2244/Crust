import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Proof.Arith.CarryDigits
import Gyre.Async.Proof.Arith.Plan
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith
open Classical Finset

namespace Carry

theorem unpack (a : Vec 6 ℕ) (ha : ∀ k, a k < 16) (k : Fin (6 * 256)) :
    (nth (pack 308 5 16 fun k => ((a k : ℕ) : Fq)) (k / 5)).val / 16 ^ (k % 5 : ℕ) % 16 = a k := by
  have hk : (k : ℕ) / 5 < 308 := by omega
  have hn (j : ℕ) : nth (fun k => ((a k : ℕ) : Fq)) j = (nth a j : ℕ) := by
    unfold nth
    split_ifs <;> simp
  have hlt (i : ℕ) : nth a (5 * (k / 5) + i) < 16 := nth_lt (by norm_num) ha _
  have : nth (pack 308 5 16 fun k => ((a k : ℕ) : Fq)) (k / 5) =
      ((∑ i ∈ range 5, 16 ^ i * nth a (5 * (k / 5) + i) : ℕ) : Fq) := by
    rw [nth, dif_pos hk, pack, Nat.cast_sum]
    exact sum_congr rfl fun i _ => by rw [hn, nsmul_eq_mul, Nat.cast_mul]
  rw [this, ZMod.val_cast_of_lt ((sum_lt hlt 5).trans (by norm_num)), digit_sum hlt (Nat.mod_lt _ (by norm_num)),
    Nat.div_add_mod, nth_val]

theorem w1_back (d : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) :
    (fun k : Fin (6 * 256) => (((nth (pack 308 5 16 (digits d w1)) (k / 5)).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1
      - (d k).val : ZMod 16)) = w1 := by
  funext k
  have := unpack (fun k => (w1 k + (d k).val - 1).val) (fun k => ZMod.val_lt _) k
  unfold digits
  rw [this, ZMod.natCast_zmod_val]
  ring

theorem whole_hash {β : Type} (H : Bytes → Coin.P Out) (x : Bytes) (f : (Op.hash x : Op Fq).Reply → Circ Fq β) :
    whole H (Coin.call (Op.hash x) >>= f) = H x >>= fun o => whole H (f o) := rfl

theorem discard_bind {α β : Type} (c : Circ Fq α) (c' : Circ Fq β) :
    (discard c >>= fun _ => c') = c >>= fun _ => c' :=
  bind_assoc c (fun _ => pure PUnit.unit) fun _ => c'

end Carry

end Gyre.Async.Arith
