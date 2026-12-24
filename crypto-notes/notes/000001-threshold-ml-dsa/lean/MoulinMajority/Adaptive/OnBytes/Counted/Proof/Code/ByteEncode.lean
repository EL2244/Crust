-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ByteEncode`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteRep
import MoulinMajority.Counted.Proof.Programs.ByteEncode
namespace MoulinMajority.Adaptive.OnBytes.Code
namespace Byte
end Byte
export MoulinMajority.Adaptive.Code (opening)
export MoulinMajority.Counted.Programs (exact named)
namespace Byte
export MoulinMajority.Byte (encode_cons le_length lenBytes)
end Byte
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Byte
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' d : Code} {a b j k m m' n s x y B D N W : ℕ}
open MoulinMajority.Byte (lenBytes encode_cons le_length)


def useTag : Use → ℕ | .point _ => 0 | .deal _ => 1 | .opening _ => 2 | .rounding => 3 | .online => 4
def useArg : Use → ℕ | .point b | .deal b => b.toNat | .opening n => n | _ => 0
theorem use_code (u : Use) : (code u).fst.nat + (code u).nat = useTag u ∧ (code u).fst.nat < 2 ^ 3 ∧ (code u).nat < 2 ^ 3 ∧
    (code u).snd = num (useArg u) ∧ useArg u < 2 ^ 5 := by
  rcases u with b | b | n | _ | _ <;> refine ⟨rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl, ?_⟩
  exacts [by cases b <;> decide, by cases b <;> decide, n.isLt, by decide, by decide]
theorem input_eq (x : StreamId) : x.input = if useTag x.1 ≤ 1 then some (if useTag x.1 = 0 then "point" else "deal",
      [le 2 x.2.2.1, le 2 x.2.2.2, text (if useArg x.1 = 1 then "kept" else "plain"), le 8 (modulus x.2.1)])
    else if useTag x.1 = 2 ∧ x.2.1 = false ∨ useTag x.1 = 3 then
      some (if useTag x.1 = 2 then "show pad" else if x.2.1 = true then "field pad" else "round pad",
        [le 2 x.2.2.1, le 2 x.2.2.2, le 2 (useArg x.1)]) else none := by
  obtain ⟨u, h, i, j⟩ := x
  rcases u with b | b | n | _ | _ <;> cases h <;> (try cases b) <;> rfl
theorem input_made : Made 2000 fun g => ∀ E (x : StreamId) w, w = code x →
    Ev E w x.input (maybe (_root_.Cost.both named (many (sized 98) 4))) g (2 ^ 13) := by
  apply Exists.intro; refine ⟨fun E x w h => ?_, ?_⟩
  · subst h
    obtain ⟨h1, h2, h3, h4, h5⟩ := use_code x.1
    have h2 := Nat.size_le.2 h2; have h3 := Nat.size_le.2 h3
    have A : Ev E (code x) (useTag x.1) (sized 5) (.comp (ap .add .fst .id) .fst) 20 :=
      ⟨num ((code x.1).fst.nat + (code x.1).nat), 1 + (3 + ((code x.1).fst.nat.size + (code x.1).nat.size + 1) + 1) + 1, rfl,
        sized_num.2 ⟨by rw [h1], size_lt.2 (by cases x.1 <;> simp [useTag])⟩, by omega⟩
    have B : Ev E (code x) (useArg x.1) (sized 6) (.comp .snd .fst) 3 := ⟨(code x.1).snd, _, rfl, sized_num.2 ⟨h4, size_lt.2 h5⟩, le_rfl⟩
    have C : Ev E (code x) x.2.1 (sized 2) (.comp .fst .snd) 3 := ⟨_, _, rfl, ⟨rfl, Small.out x.2.1⟩, le_rfl⟩
    have I : Ev E (code x) x.2.2.1.val (sized 17) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, ⟨rfl, size_lt.2 x.2.2.1.isLt⟩, le_rfl⟩
    have J : Ev E (code x) x.2.2.2.val (sized 17) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, ⟨rfl, size_lt.2 x.2.2.2.isLt⟩, le_rfl⟩
    rw [input_eq]
    exact (Ev.into' inferInstance).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Byte
