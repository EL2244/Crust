import Sylvanite.Proof.Impl.Ind.ShippedRecDefs
import Sylvanite.Proof.Impl.BridgeCodec
import Sylvanite.Spec.Lemmas.Eqns.Impl.HashView
/-! The laws of records. -/
open Aeneas Aeneas.Std sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Impl Impl.Hold Impl.Bridge

theorem text_inj {p c p' c'} (a : p < 2 ^ 64) (b : c < 2 ^ 64) (a' : p' < 2 ^ 64) (b' : c' < 2 ^ 64)
    (h : text p c = text p' c') : p = p' ∧ c = c' := by
  unfold text at h
  obtain ⟨h, h'⟩ := List.append_inj h (by simp)
  exact ⟨Bridge.le_inj (by omega) (by omega) h, Bridge.le_inj (by omega) (by omega) h'⟩

theorem text_ne {p c} : text p c ≠ [] := fun h => by simpa [text] using congrArg List.length h

theorem digits_le (k p) : Nat.ofDigits 256 ((bytesV (le k p)).map (·.toNat)) = p % 256 ^ k := by
  induction k generalizing p with
  | zero => simp [le, bytesV, Nat.mod_one]
  | succ k ih =>
    rw [le_succ, bytesV, List.map_cons, List.map_cons, Nat.ofDigits_cons, ← bytesV, ih, pow_succ', Nat.mod_mul]
    show (BitVec.ofNat 8 p).toNat + _ = _
    rw [BitVec.toNat_ofNat]

theorem Holds.read {r : Bridge.Buf} {p c rec} (h : Holds r.val p c) (z : Read (some r) rec) :
    ∃ x, rec = some x ∧ x.period.val = p ∧ x.count.val = c := by
  have s := h.small
  cases rec with
  | none =>
    refine (z r ⟨⟨.ofNat 64 p⟩, ⟨.ofNat 64 c⟩⟩ rfl ?_).elim
    have a : (⟨.ofNat 64 p⟩ : U64).val = p := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt s.1)
    have a' : (⟨.ofNat 64 c⟩ : U64).val = c := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt s.2)
    simp only [Says, a, a']
    exact h.text
  | some x =>
    obtain ⟨_, ⟨⟩, t⟩ := z
    refine ⟨x, rfl, ?_⟩
    rcases t with t | t <;> rcases h.text with e | e
    · simp [t.2.1, t.2.2, e.2.1, e.2.2]
    · exact (text_ne (e.symm.trans t.1)).elim
    · exact (text_ne (t.symm.trans e.1)).elim
    · exact text_inj (by scalar_tac) (by scalar_tac) s.1 s.2 (t.symm.trans e)

theorem Holds.words {r : Bridge.Buf} {p c} (h : Holds r.val p c) : word r 0 = p ∧ word r 1 = c := by
  have s := h.small
  unfold word b
  rcases h.text with ⟨e, rfl, rfl⟩ | e <;> rw [e]
  · exact ⟨rfl, rfl⟩
  have l : ∀ n, (bytesV (le 8 n)).length = 8 := fun n => by simp [bytesV]
  have t : bytesV (Hold.text p c) = bytesV (le 8 p) ++ (bytesV (le 8 c) ++ []) := by simp [Hold.text, bytesV]
  rw [t, List.drop_zero, List.take_left' (l _), List.drop_left' (l _), List.take_left' (l _), digits_le, digits_le]
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

end Sylvanite.Ind.Shipped
