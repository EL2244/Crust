import Rime.Mldsa87.Proof.HashBytes.ReadBase
open Common Rime.Mldsa87.Encoding
noncomputable section
namespace Rime.Mldsa87.Whole
open Classical Finset Function Shared.Games Rime.Mldsa87.Encoding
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
theorem card_vec {S : Type} [Fintype S] {b m : ℕ} (c : Fintype.card S = 2 ^ b) (h : m = 256 * b) : Fintype.card (Vec 8 S) = 256 ^ m := by
  rw [Fintype.card_fun, c, Fintype.card_fin]; exact pow_bits (by omega)
theorem card_wide {m : ℕ} (h : m = 5888) : Fintype.card Wide = 256 ^ m := card_vec (b := 23) (Fintype.card_fin _) (by omega)
theorem card_head {S : Type} [Fintype S] {m k : ℕ} (c : Fintype.card S = 256 ^ m) :
    Fintype.card (Dig × (Fin k → S)) = 256 ^ (64 + m * k) := by
  rw [Fintype.card_prod, card_B, Fintype.card_fun, c, Fintype.card_fin, pow_add, pow_mul]
theorem packs_one {n : ℕ} (h : n ≤ L) : Packs (unif (B n)) (·.cut 0 n) B.bytes L :=
  packs_of n bytes_length h (fun _ _ h => h.cut) (card_B n)
theorem packs_two {n m : ℕ} (h : n + m ≤ L) :
    Packs (unif (B n × B m)) (fun o => (o.cut 0 n, o.cut n m)) (fun a => a.1.bytes ++ a.2.bytes) L :=
  packs_of (n + m) (by simp) h (fun _ _ h => Prod.ext h.left.cut (h.right (by simp)).cut) (by rw [Fintype.card_prod, card_B, card_B, pow_add])
theorem card_many {S : Type} [Fintype S] {m k : ℕ} (c : Fintype.card S = 256 ^ m) : Fintype.card (Fin k → S) = 256 ^ (m * k) := by
  rw [Fintype.card_fun, c, Fintype.card_fin, pow_mul]
theorem packs_keys {k : ℕ} (h : 32 * k ≤ L) :
    Packs (unif (Fin k → Key)) (fun o j => o.cut (32 * j) 32) (fun a => flat (List.ofFn a)) L :=
  packs_of (32 * k) (fun a => by rw [flat, flat_len _ 32 bytes_length, List.length_ofFn]) h
    (fun _ _ h => funext fun j => by have := (At.each bytes_length h j).cut; rwa [zero_add] at this)
    (card_many (card_B 32))
theorem packs_image {k : ℕ} (h : 64 + 5888 * k ≤ L) : Packs (unif (Dig × (Fin k → Wide)))
    (fun o => (o.cut 0 64, fun j => o.wide (64 + 5888 * j))) (fun a => a.1.bytes ++ (List.ofFn a.2).flatMap wide) L :=
  packs_of (64 + 5888 * k) (fun a => by rw [List.length_append, bytes_length, flat_len _ 5888 wide_len, List.length_ofFn]) h
    (fun _ _ h => Prod.ext h.left.cut (funext fun j => (At.each wide_len (h.right (m := 64) (by simp)) j).wide))
    (card_head (card_wide rfl))
theorem packs_pt {G : Setting} (h : 100 + 5888 * (pieceSets G).length + 32 * G.width ≤ L) (x : Point G) :
    Packs x.law (Encoding.read · x) (packPt x) L := by
  cases x with
  | draw _ _ x => cases x <;> exact packs_one (by omega)
  | dealDraw _ x => cases x <;> exact packs_one (by omega)
  | pad => exact packs_keys (by omega)
  | rootKey => exact packs_two (by omega)
  | rho => exact packs_two (by omega)
  | image _ i => exact packs_image (by have : (dealtBy i).length ≤ (pieceSets G).length := List.length_filter_le ..; omega)
  | _ => exact packs_one (by omega)
end Rime.Mldsa87.Whole
