import Rime.BoundSessions.Model.SessionEncoding
import Rime.Proof.HashBytes.CleanSize
import Rime.Proof.HashBytes.ReadShape
open Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Finset Function Shared.Games Rime.Encoding Rime.Whole
variable {ρ : Row} {W : World ρ.n}
def noMasked (b : ℕ) : Masked.Point ρ W → ℕ
  | .handle .. => b + 0 | .token .. => b + 1 | .nonce .. => b + 2 | .coin .. => b + 3 | .mask .. => b + 4 | .commit .. => b + 5
  | .session .. => b + 6 | .challenges .. => b + 7
theorem masked_inj (hn : ρ.n ≤ 5) (ht : 0 < ρ.t) (hK : ρ.K < 1000) {x y : Masked.Point ρ W} (hx : SizedMasked x) (hy : SizedMasked y)
    {b pre} (t : noMasked b x = noMasked b y) (l : (inputMasked pre x).length < 2 ^ 64) (e : inputMasked pre x = inputMasked pre y) : x = y := by
  have seat {i j : Party (Masked.setting ρ W)} := party_inj (G := Masked.setting ρ W) hn (i := i) (j := j)
  cases x <;> cases y <;> simp only [noMasked] at t <;> (try omega) <;>
    replace e := frame_parts l e <;> simp only [List.cons.injEq, and_true, bytes_inj] at e
  case handle => rw [e]
  case token gid i u z gid' i' u' z' =>
    obtain ⟨⟨s, S, h⟩, r⟩ := z; obtain ⟨⟨s', S', h'⟩, r'⟩ := z'
    obtain ⟨rfl, q, rfl, rfl, k, m, rfl⟩ := e
    obtain rfl := seat q
    dsimp only at k m ⊢
    obtain rfl := Subtype.ext (setNo_inj hn k)
    rw [members_inj _ m]
  case nonce => rw [e.1, index_inj hK e.2]
  case coin => rw [e.1, e.2.1, index_inj hK e.2.2]
  case mask => rw [e.1, index_inj hK e.2]
  case commit => rw [e.1, seat e.2.1, e.2.2]
  case session =>
    obtain ⟨rfl, rfl, s, m, v, m'⟩ := e
    obtain rfl := Subtype.ext (setNo_inj hn s)
    rw [members_inj _ m, wraps_inj Nat.one_pos v, members_inj _ m']
  case challenges c d c' d' =>
    have : (List.finRange ρ.K).flatMap d = (List.finRange ρ.K).flatMap d' := by
      simpa only [List.flatMap_def, ← List.ofFn_eq_map] using e.2
    rw [e.1, funext fun k => each_eq _ _ _ (fun k => (hx k).trans (hy k).symm) this k (List.mem_finRange _)]
theorem sizeMasked (hn : ρ.n ≤ 5) (_ : ρ.t ≤ 5) (hk : ρ.K ≤ 900) {pre : String} (hf : pre.length ≤ 16)
    (x : Masked.Point ρ W) (s : SizedMasked x)
    (h : ∀ gid mu S cms sealed hds, x = .session gid mu S cms sealed hds → mu.length = 64) : (inputMasked pre x).length < 2 ^ 64 := by
  have hd (s : String) (l : s.length ≤ 48) : (padded (pre ++ s)).length = 64 :=
    padded_length (by rw [String.length_append]; omega)
  cases x <;> refine frame_lt (hd _ (by decide)) (by simp) ?_ <;>
    simp only [List.forall_mem_cons, bytes_length, le16_length, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  case token => exact ⟨by omega, by omega, by omega, by omega, by omega, members_le hn .., by omega⟩
  case session => exact ⟨by omega, (h _ _ _ _ _ _ rfl).le.trans (by omega), by omega, members_le hn .., wraps_le (by decide) (by omega) _,
    members_le hn ..⟩
  case challenges => exact ⟨by omega, cts_le (by omega) s⟩
  all_goals omega
theorem packsMasked {L : ℕ} (h : 100 + 192 * bits 1 * (ρ.K + 4) ≤ L)
    (x : Masked.Point ρ W) : Packs x.law (readMasked · x) (packMasked x) L := by
  cases x with
  | commit => exact packs_wraps (by decide) (by rw [mul_add] at h; omega)
  | _ => exact packs_one (by omega)
end Rime.BoundSessions.Whole
