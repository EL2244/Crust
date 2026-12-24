import Aggregate.Circuit.Proof.Gates.WF
import Aggregate.Circuit.Proof.Slot.CountList
import Aggregate.Unregistered.Statement.Key.WideDefs

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Close

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Rounds.Circ.Ball8

theorem pairUp_half : ∀ l : List AndW, 2 * (pairUp l).length ≤ l.length + 1
  | [] => by simp [pairUp]
  | [_] => by simp [pairUp]
  | x :: y :: rest => by simp only [pairUp, List.length_cons]; have := pairUp_half rest; omega

theorem blockAnds_length : blockAnds.length = 665 := by decide +kernel

theorem block_rows : blockCirc.genRows.length ≤ 1024 := by
  have h := pairUp_half blockAnds
  rw [blockAnds_length] at h
  show (pairUp blockAnds).length ≤ 1024
  omega

theorem pre_length : (row0 [] ++ glueAnds ++ selAnds ++ sibAnds8 sLF).length ≤ 700 := by decide +kernel

theorem decodeList_length : decodeList.length ≤ 500 := by decide +kernel

theorem countList_length : countList.length ≤ 200 := by decide +kernel

theorem ands_length : (ands []).length ≤ 2000 := by
  have h0 := pre_length
  rw [← sL_eq] at h0
  have h1 := linear_length (row0 [] ++ glueAnds ++ selAnds ++ sibAnds8 sL) (linCol sL.proj) 49
  have h2 := linear_length (linear (row0 [] ++ glueAnds ++ selAnds ++ sibAnds8 sL) (linCol sL.proj) 49) (linSp sL.proj) 49
  have h3 := linear_length (linear (linear (row0 [] ++ glueAnds ++ selAnds ++ sibAnds8 sL) (linCol sL.proj) 49)
    (linSp sL.proj) 49) (linSign sL.proj) 49
  have hA : (andsA []).length ≤ 850 := by unfold andsA; omega
  have hB : b3Ands.length ≤ 700 := by
    have e : b3Ands = decodeAnds ++ countAnds := by simp only [b3Ands, decodeAnds, countAnds]
    rw [e, List.length_append, decodeAnds_eq, countAnds_eq]
    have := decodeList_length
    have := countList_length
    omega
  unfold ands
  rw [List.length_append]
  omega

theorem sig_rows : sigCirc.genRows.length ≤ 1024 := by
  have h := pairUp_half (ands [])
  have h2 := ands_length
  have e : sigCirc.genRows.length = (pairUp (ands [])).length := by simp only [sigCirc, pairCirc, List.length_map]
  omega

theorem block_steps : blockCirc.units.map (·.t0) = [0, 24, 48, 72, 96] := by decide +kernel

theorem sig_steps : sigCirc.units.map (·.t0) = [0, 24, 48, 72, 96, 128, 152, 176, 200, 224] := by decide +kernel

theorem full_tl : fullCirc.tl = 12 := by simp only [fullCirc]

end Aggregate.Circuit.Unregistered.Close
