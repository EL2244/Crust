import Rime.Proof.Box.BuiltLeaf
import Rime.Proof.Box.Many
open Common.Hop
noncomputable section
namespace Rime.Core
open Classical Finset Function Shared.Games Shared.GamesRime Common
def Single.passing (ℓ : Line) (_ : Unit) : (x : Tries.Call ℓ) → Prog (Call (.carry ℓ.t) ⊕ Empty) (Two Call.Reply Nothing) x.Reply
  | .f y => call (Sum.inl (Call.f y)) | .tries | .deal _ | .bind .. | .sign _ => pure none | .load .. => pure false
def Many.passing (ρ : Row) (W : World ρ.n) (_ : Unit) : (x : Sums.Call ρ W) → Prog (Call (.cells ρ.t) ⊕ Empty) (Two Call.Reply Nothing) x.Reply
  | .f y => call (Sum.inl (Call.f y)) | .tries | .deal _ | .bind .. | .sign .. => pure none | .load .. | .start .. => pure false
def Passing : Prop :=
  (∀ (ℓ : Line) (W : World ℓ.n) mark, let L := Single.toIdeal ℓ W mark
    L.Reads Tries.Call.isOra Call.isOra (fun _ => ()) (Single.passing ℓ) id ∧
    L.Steps Tries.Call.isOra (Sum.elim Call.isOra fun _ => true) (fun _ => True) 0 ∧
    L.Steps Tries.Call.isOra (onBelow (!Call.isOra ·)) (fun _ => True) (max 1 ℓ.K)) ∧
  ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)), let L := Many.toIdeal C'
    L.Reads Sums.Call.isOra Call.isOra (fun _ => ()) (Many.passing ρ W) id ∧
    L.Steps Sums.Call.isOra (Sum.elim Call.isOra fun _ => true) (fun _ => True) 0 ∧
    L.Steps Sums.Call.isOra (onBelow (!Call.isOra ·)) (fun _ => True) (max 1 ρ.K)
variable {t : Rounding} {c : Call t ⊕ Empty → Bool} {b : ℕ}
def Light (c : Call t ⊕ Empty → Bool) (b : ℕ) : Prop := ∀ x : Call t, ¬ x.isOra → (c (.inl x)).toNat ≤ b
theorem Light.one (h : Light c b) {x : Call t} (hx : ¬ x.isOra) :
    Law.Calls c (call (Sum.inl x) : Prog (Call t ⊕ Empty) (Two Call.Reply Nothing) _) b := calls_call _ (h x hx)
theorem single_host {ℓ : Line} (W : World ℓ.n) (mark) {c : Call (.carry ℓ.t) ⊕ Empty → Bool} (h : Light c b) (x s) (hx : ¬ Tries.Call.isOra x) :
    Law.Calls c ((Single.toIdeal ℓ W mark).host x s) (max 1 ℓ.K * b) := by
  have u : b ≤ max 1 ℓ.K * b := Nat.le_mul_of_pos_left _ (by omega)
  have v : ℓ.K * b ≤ max 1 ℓ.K * b := Nat.mul_le_mul_right _ (le_max_right ..)
  cases x with
  | f y => exact (hx rfl).elim
  | tries => trivial
  | load j e => trivial
  | deal rest => exact calls_if (calls_map _ (Law.calls_mono (h.one nofun) u)) trivial
  | bind r mu pick off =>
    simp only [Single.toIdeal]
    split
    · exact calls_if (calls_le (m := 0) (calls_each fun _ => h.one nofun) (fun _ => fun _ _ => trivial) v) trivial
    · trivial
  | sign n =>
    simp only [Single.toIdeal]
    split
    · exact calls_le (m := 0) (calls_each fun _ => h.one nofun) (fun _ => trivial) v
    · trivial
theorem many_host {ρ : Row} {W : World ρ.n} (C') {c : Call (.cells ρ.t) ⊕ Empty → Bool} (h : Light c b) (x s) (hx : ¬ Sums.Call.isOra x) :
    Law.Calls c ((Many.toIdeal (ρ := ρ) (W := W) C').host x s) (max 1 ρ.K * b) := by
  have u : b ≤ max 1 ρ.K * b := Nat.le_mul_of_pos_left _ (by omega)
  have v : ρ.K * b ≤ max 1 ρ.K * b := Nat.mul_le_mul_right _ (le_max_right ..)
  cases x with
  | f y => exact (hx rfl).elim
  | tries => trivial
  | load j e => trivial
  | start S mu => trivial
  | deal rest => exact calls_if (calls_map _ (Law.calls_mono (h.one nofun) u)) trivial
  | bind m i off =>
    simp only [Many.toIdeal]
    split
    · exact calls_if (calls_if (calls_le (m := 0) (calls_each fun _ => h.one nofun) (fun _ => trivial) v)
        (calls_map _ (calls_sample _))) trivial
    · trivial
  | sign m i c₀ =>
    simp only [Many.toIdeal]
    split
    · refine calls_if (calls_map _ ?_) trivial
      split
      · exact calls_map _ (Law.calls_mono (calls_each fun _ => h.one nofun) v)
      · exact calls_map _ (calls_sample _)
    · trivial
theorem light_calls : Light (t := t) (Sum.elim Call.isOra fun _ => true) 0 := fun x h => by simp [h]
theorem light_messages : Light (t := t) (onBelow (!Call.isOra ·)) 1 := fun _ _ => Bool.toNat_le _
theorem passing : Passing := by
  refine ⟨fun ℓ W mark => ⟨⟨fun s x h => ?_, fun _ x k h => ?_⟩, ⟨fun _ _ _ => trivial, fun x s h _ => ?_, fun _ _ _ => trivial⟩,
      ⟨fun _ _ _ => trivial, fun x s h _ => ?_, fun _ _ _ => trivial⟩⟩,
    fun ρ W C' => ⟨⟨fun s x h => ?_, fun _ x k h => ?_⟩, ⟨fun _ _ _ => trivial, fun x s h _ => ?_, fun _ _ _ => trivial⟩,
      ⟨fun _ _ _ => trivial, fun x s h _ => ?_, fun _ _ _ => trivial⟩⟩⟩
  · cases x <;> first | rfl | cases h
  · cases x <;> first | exact weigh_below rfl le_rfl | cases h
  · exact spends_of (single_host W mark light_calls x s h) (leaves_true _)
  · exact spends_of (Law.calls_mono (single_host W mark light_messages x s h) (by omega)) (leaves_true _)
  · cases x <;> first | rfl | cases h
  · cases x <;> first | exact weigh_below rfl le_rfl | cases h
  · exact spends_of (many_host C' light_calls x s h) (leaves_true _)
  · exact spends_of (Law.calls_mono (many_host C' light_messages x s h) (by omega)) (leaves_true _)
end Rime.Core
