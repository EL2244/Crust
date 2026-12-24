import Rime.Mldsa87.Masked.Statement.Bytes
import Rime.Mldsa87.Proof.HashBytes.OrderBase
import Rime.Mldsa87.Proof.HashBytes.Read
open Rime.Mldsa87.MaskedForm.Masked
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Joined
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Encoding Rime.Mldsa87.Whole
variable {ρ : Row} {W : World ρ.n} {t k L a : ℕ} {o : Encoding.Stream}

def wrapBytes (x : Wrap t) : Bytes := bitPack (bits t) fun i => (x i).val
theorem wraps_eq (x : Fin k → Wrap t) : wraps x = (List.ofFn x).flatMap wrapBytes := rfl
theorem wrap_len (x : Wrap t) : (wrapBytes x).length = 256 * bits t := by rw [wrapBytes, bitPack_length]; omega
theorem wraps_inj (ht : 0 < t) : Injective (wraps (t := t) (k := k)) := fun x y e => by
  have hb : 0 < bits t := Nat.size_pos.2 (by omega)
  refine List.ofFn_injective (flat_inj wrapBytes (256 * bits t) (by omega) wrap_len (fun a b h => ?_) e)
  exact funext fun i => ZMod.val_injective _
    (congrFun (bitPack_inj (b := bits t) (by omega) (fun i => ZMod.val_lt _) (fun i => ZMod.val_lt _) h) i)
theorem at_wrap (ht : bits t ≤ 25) {x : Wrap t} (h : At o a (wrapBytes x)) : wrapAt o t a = x := funext fun i => by
  rw [wrapAt, At.field (by omega) ht (fun i => ZMod.val_lt _) h i, ZMod.natCast_zmod_val]
theorem card_wrap (t : ℕ) : Fintype.card (Wrap t) = 256 ^ (256 * bits t) := card_vec (ZMod.card _) rfl
theorem packs_wraps (ht : bits t ≤ 25) (h : 64 + 256 * bits t * k ≤ L) : Packs (unif (Dig × (Fin k → Wrap t)))
    (fun o => (o.cut 0 64, fun j => wrapAt o t (64 + 256 * bits t * j))) (fun a => a.1.bytes ++ wraps a.2) L :=
  packs_of (64 + 256 * bits t * k) (fun a => by rw [List.length_append, bytes_length, wraps_eq, flat_len _ _ wrap_len, List.length_ofFn]) h
    (fun _ _ h => Prod.ext h.left.cut (funext fun j => at_wrap ht (At.each wrap_len (h.right (m := 64) (by simp)) j)))
    (card_head (card_wrap t))
theorem packs (h : 64 + 256 * bits 1 * ρ.K ≤ L) (x : Masked.Point ρ W) : Packs x.law (read · x) (pack x) L := by
  cases x with
  | commit => exact packs_wraps (by decide) h
  | _ => exact packs_one (by omega)
theorem wraps_le (ht : t ≤ 8) (hk : k ≤ 1000) (x : Fin k → Wrap t) : (wraps x).length ≤ 2 ^ 40 := by
  have hb : bits t ≤ 13 := Nat.size_le.2 (by omega)
  rw [wraps_eq, flat_len _ _ wrap_len, List.length_ofFn]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 256 hb) hk).trans (by norm_num)

def place (b : ℕ) : Masked.Point ρ W → ℕ
  | .handle .. => b + 0 | .token .. => b + 1 | .nonce .. => b + 2 | .coin .. => b + 3 | .mask .. => b + 4 | .commit .. => b + 5
  | .session .. => b + 6 | .challenges .. => b + 7
theorem session {pre : String} (h : MaskedForm pre) (x : Masked.Point ρ W) : let k := place (sess pre) x
    (k < 71 ∧ (45 ≤ k ∧ k < 53 ∨ 63 ≤ k)) ∧ ∃ p, p ≠ [] ∧ input pre x = frame (head k) p := by
  rcases h with rfl | rfl
  · rw [show sess "rime/masked-87/" = 45 from if_neg (by decide)]
    cases x <;> exact ⟨by simp [place], _, List.cons_ne_nil _ _, rfl⟩
  · rw [show sess "rime/flags-87/" = 63 from if_pos rfl]
    cases x <;> exact ⟨by simp [place], _, List.cons_ne_nil _ _, rfl⟩
theorem input_inj (hn : ρ.n ≤ 8) (ht : 0 < ρ.t) (hK : ρ.K ≤ 2 ^ 16) {b pre} (x y : Masked.Point ρ W) (hx : Sized x) (hy : Sized y)
    (t : place b x = place b y) (l : (input pre x).length < 2 ^ 64) (e : input pre x = input pre y) : x = y := by
  have seat {i j : Party (Masked.setting ρ W)} := party_inj (G := Masked.setting ρ W) hn (i := i) (j := j)
  cases x <;> cases y <;> simp only [place] at t <;> (try omega) <;>
    replace e := frame_parts l e <;> simp only [List.cons.injEq, and_true, bytes_inj] at e
  case handle => rw [e]
  case token => rw [e.1, seat e.2.1, e.2.2.1, e.2.2.2]
  case nonce => rw [e.1, index_inj hK e.2]
  case coin => rw [e.1, e.2.1, index_inj hK e.2.2]
  case mask => rw [e.1, index_inj hK e.2]
  case commit => rw [e.1, seat e.2.1, e.2.2]
  case session =>
    obtain ⟨rfl, rfl, s, m, v⟩ := e
    obtain rfl := Subtype.ext (setNo_inj hn s)
    rw [members_inj _ m, wraps_inj Nat.one_pos v]
  case challenges c d c' d' =>
    have : (List.finRange ρ.K).flatMap d = (List.finRange ρ.K).flatMap d' := by
      simpa only [List.flatMap_def, ← List.ofFn_eq_map] using e.2
    rw [e.1, funext fun k => each_eq _ _ _ (fun k => (hx k).trans (hy k).symm) this k (List.mem_finRange _)]
theorem input_size (hn : ρ.n ≤ 8) (ht : ρ.t ≤ 8) (hk : ρ.K ≤ 900) {pre : String} (hf : pre.length ≤ 16) (x : Masked.Point ρ W) (s : Sized x)
    (h : ∀ gid mu S cms sealed, x = .session gid mu S cms sealed → mu.length = 64) : (input pre x).length < 2 ^ 64 := by
  have hd (s : String) (l : s.length ≤ 48) : (padded (pre ++ s)).length = 64 := by
    simp only [padded, ascii, List.length_append, List.length_map, String.length_toList, List.length_replicate, String.length_append]; omega
  cases x <;> refine frame_lt (hd _ (by decide)) (by simp) ?_ <;>
    simp only [List.forall_mem_cons, bytes_length, le16_length, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  case session => exact ⟨by omega, (h _ _ _ _ _ rfl).le.trans (by omega), by omega, members_le hn .., wraps_le (by decide) (hk.trans (by decide)) _⟩
  case challenges => exact ⟨by omega, cts_le (by omega) s⟩
  all_goals omega
theorem row_small : ∀ ρ ∈ allowed, 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 8 ∧ 1 ≤ ρ.K ∧ ρ.K ≤ 900 := by decide +kernel
theorem sizes (h : ρ ∈ allowed) {w : Wire (Masked.setting ρ W)} (i : WiredMasked w) : Sizes w :=
  ⟨i.1, i.2.1, (row_small ρ h).2.2.1, i.2.2.short⟩
theorem sound (h : ρ ∈ allowed) {w : Wire (Masked.setting ρ W)} (i : WiredMasked w) : (code w).Sound := by
  obtain ⟨a, b, c, -, d⟩ := row_small ρ h
  have z := sizes h i
  have L : (code w).L = 1000 + 5888 * (pieceSets (Masked.setting ρ W)).length + 32 * (Masked.setting ρ W).width + 256 * bits 1 * ρ.K := rfl
  refine sound_from _ z.fits c z.pre (b := role w.pre) ((by omega : 16 ≤ 26).trans (role_ge _))
    (fun k => 45 ≤ k ∧ k < 53 ∨ 63 ≤ k) (fun x s => ?_) (place (sess w.pre)) (session i.2.2)
    (input_inj c (by omega) (by omega)) (by omega) (packs (by omega)) fun x => by cases x <;> infer_instance
  obtain ⟨u, p⟩ := framedMasked i.2.2 x (not_other s)
  exact ⟨by omega, p⟩
end Rime.Mldsa87.MaskedForm.Joined
