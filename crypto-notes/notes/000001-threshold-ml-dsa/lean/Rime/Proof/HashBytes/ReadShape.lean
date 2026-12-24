import Rime.Proof.HashBytes.ReadBase
open Common Rime.Encoding
noncomputable section
namespace Rime.Whole
open Classical Finset Function Shared.Games Rime.Encoding
variable {A : Type} {L : ℕ}
structure Packs (law : PMF A) (read : Encoding.Stream → A) (pack : A → Bytes) (L : ℕ) : Prop where
  back : ∀ o a, At o 0 (pack a) → read o = a
  short : ∀ a, (pack a).length ≤ L
  law : (law.bind fun a => (unif (B L)).map fun r (i : Fin L) => (pack a).getD i (r i)) = unif (B L)
theorem packs_of [Fintype A] [Nonempty A] {read : Encoding.Stream → A} {pack : A → Bytes} (m : ℕ) (len : ∀ a, (pack a).length = m)
    (hm : m ≤ L) (back : ∀ o a, At o 0 (pack a) → read o = a) (card : Fintype.card A = 256 ^ m) : Packs (unif A) read pack L :=
  ⟨back, fun a => len a ▸ hm, law_of_pack pack len hm (fun a a' e => by
    have h := at_fill (L := L) (l := pack a) (len a ▸ hm) 0
    exact (back _ a h).symm.trans (back _ a' (e ▸ h))) card⟩
theorem card_B (n : ℕ) : Fintype.card (B n) = 256 ^ n := by simp
theorem pow_bits {b n m : ℕ} (h : b * n = 8 * m) : (2 ^ b) ^ n = 256 ^ m := by
  rw [← pow_mul, h, pow_mul]; norm_num
theorem card_vec {S : Type} [Fintype S] {b m : ℕ} (c : Fintype.card S = 2 ^ b) (h : m = 192 * b) : Fintype.card (Vec 6 S) = 256 ^ m := by
  rw [Fintype.card_fun, c, Fintype.card_fin]; exact pow_bits (by omega)
theorem card_wide {m : ℕ} (h : m = 4416) : Fintype.card Wide = 256 ^ m := card_vec (b := 23) (Fintype.card_fin _) (by omega)
theorem card_wrap (t : ℕ) : Fintype.card (Wrap t) = 256 ^ (192 * bits t) := card_vec (ZMod.card _) rfl
theorem card_head {S : Type} [Fintype S] {m k : ℕ} (c : Fintype.card S = 256 ^ m) :
    Fintype.card (Dig × (Fin k → S)) = 256 ^ (64 + m * k) := by
  rw [Fintype.card_prod, card_B, Fintype.card_fun, c, Fintype.card_fin, pow_add, pow_mul]
theorem packs_one {n : ℕ} (h : n ≤ L) : Packs (unif (B n)) (·.cut 0 n) B.bytes L :=
  packs_of n bytes_length h (fun _ _ h => h.cut) (card_B n)
theorem packs_two {n m : ℕ} (h : n + m ≤ L) :
    Packs (unif (B n × B m)) (fun o => (o.cut 0 n, o.cut n m)) (fun a => a.1.bytes ++ a.2.bytes) L :=
  packs_of (n + m) (by simp) h (fun _ _ h => Prod.ext h.left.cut (h.right (by simp)).cut) (by rw [Fintype.card_prod, card_B, card_B, pow_add])
theorem card_three (a b c : ℕ) : Fintype.card (B a × B b × B c) = 256 ^ (a + (b + c)) := by
  rw [Fintype.card_prod, Fintype.card_prod, card_B a, card_B b, card_B c, pow_add, pow_add]
theorem packs_three (h : 160 ≤ L) : Packs (unif (Dig × Key × Dig)) (fun o => (o.cut 0 64, o.cut 64 32, o.cut 96 64))
    (fun a => a.1.bytes ++ a.2.1.bytes ++ a.2.2.bytes) L :=
  packs_of (64 + (32 + 64)) (by simp) h (fun _ _ h => Prod.ext h.left.left.cut (Prod.ext (h.left.right (by simp)).cut (h.right (by simp)).cut))
    (card_three ..)
theorem card_many {S : Type} [Fintype S] {m k : ℕ} (c : Fintype.card S = 256 ^ m) : Fintype.card (Fin k → S) = 256 ^ (m * k) := by
  rw [Fintype.card_fun, c, Fintype.card_fin, pow_mul]
theorem packs_keys {k : ℕ} (h : 32 * k ≤ L) :
    Packs (unif (Fin k → Key)) (fun o j => o.cut (32 * j) 32) (fun a => flat (List.ofFn a)) L :=
  packs_of (32 * k) (fun a => by rw [flat, flat_len _ 32 bytes_length, List.length_ofFn]) h
    (fun _ _ h => funext fun j => by have := (At.each bytes_length h j).cut; rwa [zero_add] at this)
    (card_many (card_B 32))
theorem packs_image {k : ℕ} (h : 64 + 4416 * k ≤ L) : Packs (unif (Dig × (Fin k → Wide)))
    (fun o => (o.cut 0 64, fun j => o.wide (64 + 4416 * j))) (fun a => a.1.bytes ++ (List.ofFn a.2).flatMap wide) L :=
  packs_of (64 + 4416 * k) (fun a => by rw [List.length_append, bytes_length, flat_len _ 4416 wide_len, List.length_ofFn]) h
    (fun _ _ h => Prod.ext h.left.cut (funext fun j => (At.each wide_len (h.right (m := 64) (by simp)) j).wide))
    (card_head (card_wide rfl))
theorem packs_wraps {t k : ℕ} (ht : bits t ≤ 25) (h : 64 + 192 * bits t * k ≤ L) : Packs (unif (Dig × (Fin k → Wrap t)))
    (fun o => (o.cut 0 64, fun j => o.wrap t (64 + 192 * bits t * j))) (fun a => a.1.bytes ++ wraps a.2) L :=
  packs_of (64 + 192 * bits t * k) (fun a => by rw [List.length_append, bytes_length, wraps, flat_len _ _ wrap_len, List.length_ofFn]) h
    (fun _ _ h => Prod.ext h.left.cut (funext fun j => (At.each wrap_len (h.right (m := 64) (by simp)) j).wrap ht))
    (card_head (card_wrap t))
theorem packs_pt {G : Setting} (h : 100 + 4416 * (pieceSets G).length + 32 * G.width ≤ L) (x : Point G) :
    Packs x.law (Encoding.read · x) (packPt x) L := by
  cases x with
  | draw _ _ x => cases x <;> exact packs_one (by omega)
  | dealDraw _ x => cases x <;> exact packs_one (by omega)
  | pad => exact packs_keys (by omega)
  | rootKey => exact packs_two (by omega)
  | rho => exact packs_two (by omega)
  | image _ i => exact packs_image (by have : (dealtBy i).length ≤ (pieceSets G).length := List.length_filter_le ..; omega)
  | _ => exact packs_one (by omega)
theorem packsOpen {ℓ : Line} {W : World ℓ.n} (ht : bits ℓ.t ≤ 25) (h : 100 + 192 * bits ℓ.t * (ℓ.K + 4) ≤ L) (h' : 160 ≤ L)
    (x : Open.Point ℓ W) : Packs x.law (readOpen · x) (packOpen x) L := by
  cases x with
  | ns => exact packs_three h'
  | cs => exact packs_two (by omega)
  | nonce => exact packs_two (by omega)
  | cm => exact packs_wraps ht (by omega)
  | _ => exact packs_one (by omega)
theorem packsMasked {ρ : Row} {W : World ρ.n} (h : 100 + 192 * bits 1 * (ρ.K + 4) ≤ L)
    (x : Masked.Point ρ W) : Packs x.law (readMasked · x) (packMasked x) L := by
  cases x with
  | commit => exact packs_wraps (by decide) (by rw [mul_add] at h; omega)
  | _ => exact packs_one (by omega)
end Rime.Whole
