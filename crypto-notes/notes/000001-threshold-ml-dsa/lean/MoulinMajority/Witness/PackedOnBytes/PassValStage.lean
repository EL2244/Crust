import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.CallStage
import MoulinMajority.Witness.Packed.Build
import MoulinMajority.Witness.PackedOnBytes.PassPack
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Val
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit at')
open MoulinMajority.Packed.Call (replyOf)

variable (key : KeyInfo) (T : Table Tri) (ν : Sit → Bytes) (f : Sit → ℕ) (rid : Dig)
def rA (t : Task Tri) : ℕ → Broadcast Tri := fun _ => { audited := range t.audits }
def oF : Sit → PartyState Tri := Wit.oOf (tP key) (rA (tP key)) T (dithP (tP key))
def bodiesAt (n : ℕ) (l : List (Broadcast Tri)) (j : Sit) : Message Tri := (sentAt (tP key) (replyOf l) j (n + 1)).body (oF key T j)
def clearAt (n : ℕ) (l : List (Broadcast Tri)) : Vals :=
  if n = 10 then (past (tP key) (replyOf l) (oF key T)).clear (tP key) (said (tP key) (replyOf l) (oF key T) 11) else 0
def gotAt (n : ℕ) (l : List (Broadcast Tri)) : Broadcast Tri :=
  heardP (tP key) (at' (tP key) n) (bodiesAt key T n l) ν (clearAt key T n l) (List.ofFn rid) (if n = 0 then some f else none)
def stage : ℕ → List (Broadcast Tri)
  | 0 => []
  | n + 1 => stage n ++ [gotAt key T ν f rid n (stage n)]
def scriptOf (g : Oracles) : PkScript where
  g := g
  key := key
  T := T
  B n := bodiesAt key T n (stage key T ν f rid n)
  given n := due (tP key) (replyOf (stage key T ν f rid 18)) (oF key T) (n + 1)
  X n := clearAt key T n (stage key T ν f rid n)
  p n j := ((tP key).plan.party (tP key) j).after (heardOf (stage key T ν f rid n))
  κ _ := ended (tP key) (replyOf (stage key T ν f rid 17))
  ν := ν
  f := f
  rid := rid

variable {key T ν f rid}
theorem stage_length (n : ℕ) : (stage key T ν f rid n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stage, ih]
theorem got_eq (g : Oracles) (n : ℕ) : (scriptOf key T ν f rid g).got n = gotAt key T ν f rid n (stage key T ν f rid n) := rfl
theorem stage_getD {m n : ℕ} (h : m < n) : (stage key T ν f rid n).getD m {} = gotAt key T ν f rid m (stage key T ν f rid m) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [stage]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [List.getD_append _ _ _ _ (by rw [stage_length]; exact h), ih h]
    · rw [List.getD_append_right _ _ _ _ (by rw [stage_length]), stage_length, Nat.sub_self]; rfl
theorem replyOf_stage {m n : ℕ} (h1 : 1 ≤ m) (h : m ≤ n) :
    replyOf (stage key T ν f rid n) m = gotAt key T ν f rid (m - 1) (stage key T ν f rid (m - 1)) := by
  unfold replyOf; exact stage_getD (by omega)
theorem replyOf_agree {n N : ℕ} (h1 : 1 ≤ n) (h : n ≤ N) {e : ℕ} (he : e ≤ n) :
    replyOf (stage key T ν f rid n) e = replyOf (stage key T ν f rid N) e := by
  unfold replyOf; rw [stage_getD (by omega), stage_getD (by omega)]
end MoulinMajority.ByteMove.PkWit.Pass.Val
