import Gyre.Async.Witness.Control.BaseOut

namespace Gyre.Async

namespace Wit

open Gyre.Async.ControlBase

def bentGive (v : Z) (js : List ℕ) : List (St → List Ac) :=
  upToStates g4 [0, 1, 2] ++ deciding (fun _ => g4) (.deal 1) (fun σ => dealA σ g4 [0, 1, 2] [4]) ++
  [fun _ => ([0, 1, 2].flatMap fun a => gives g4 a [1, 2, 3]) ++ [.inject 0 3 (.give g4 1 [(v, 0), (v, 0), (v, 0)])],
    fun _ => .loc 0 (.out (.decode g4 js)) ::
      ([1, 2].map fun a => .loc a (.out (.decode g4 (List.range' 1 js.length)))) ++
      [0, 1, 2].map fun a => .loc a (.out (.ack g4))] ++
  deciding (fun _ => g4) .fix (fun σ => .fix g4 (acksOf σ g4)) ++ opens g4 .coms (List.range js.length) ++
  [shows g4 [0, 1], keeps g4 0 [1, 2]]

theorem not_outputsTrue_of_falseShare (σ : St) (h : falseShareB σ = true) : ¬ one3.OutputsTrue Faults.none σ := by
  intro hO
  obtain ⟨o, ho, e⟩ := heldB_sound h
  obtain ⟨-, -, ys, -, -, sh, hT, hR⟩ := hO (par_bitsOk _) o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  rw [hR 1 0 e.1.1 rfl, Option.any_some, hT.2 1 e.1.2] at e
  exact absurd e.2 (by decide)

theorem outputsTrue_needs_givers : one3.Fails (Faults.only .decodeShort) (one3.OutputsTrue Faults.none) :=
  fails (ps := bentGive 1 [4, 1]) (t := falseShareB) (by decide +kernel) not_outputsTrue_of_falseShare

theorem outputsTrue_needs_giveDegree : one3.Fails (Faults.only .decodeAnyDegree) (one3.OutputsTrue Faults.none) :=
  fails (ps := bentGive 1 [4, 1, 2]) (t := falseShareB) (by decide +kernel) not_outputsTrue_of_falseShare

theorem outputsTrue_needs_distinctGivers : one3.Fails (Faults.only .giveRepeats) (one3.OutputsTrue Faults.none) :=
  fails (ps := bentGive 0 [4, 4, 4]) (t := falseShareB) (by decide +kernel) not_outputsTrue_of_falseShare

end Wit

end Gyre.Async
