import Coordinator.Stage
import Moulin.Heard
import Coordinator.Terms
/-! A dispute names no honest party. With more than 2f good ones it leaves out as late none whose value is true, and a claim that was made has a finding. -/
namespace Threshold.Moulin.Out
open Skel E2E Terms Classical
noncomputable section

/-- The committee, a number of waves, the public part of a stored share, an index (a row) or a claim with its ticket, a hint and an answer. -/
structure Plaint where
  d : Num
  wait : Fin 128
  (file inp hint ans : Octets)
variable (code : Entry → Lang.Proc) (m : Nat → Machine XQ Lang.Store) (R : Coordinator) (W : Num → Com) (c : Plaint) (w : World Lang.Store)
/-- Party p answers from its newest stored share with the name in the call, as in the game: on the machine m p.2, or by the program text. -/
def answerOn (p : Id) (a : Bytes) : Orc (Bytes × Unit × Bool) := match w.input W p .batch 0 a with
  | some x => ((m p.2).exec .hear ([], []) ⟨a, x.1, x.2, []⟩).map fun l => (heard l, (), wrong l)
  | none => .ret ([], (), false)
def hearAt := answerOn (fun _ => codeMachine code) W w
/-- Party j would show its key on a note of i: value and fingerprint in the claim st are true at j. -/
def shows (d : Num) (st : Bytes) : Orc Bool := do
  let name := cut st 1 64; let i := st.getD 65 0; let j := st.getD 66 0
  let dg ← hash .cshake ([71, 0, 0] ++ st) 64
  let cx ← hash .cshake (input (.pub (.ctx d (yAt name 0) (yAt dg 0))) 0) 64
  let t ← hash .cshake (input (.key (keyTo ((w.input W (d, j) .batch 0 name).getD ([], [])).2 i)
    (RO.noteCall (yAt cx 0) (.ofNat 256 i) (.ofNat 256 j) (.ofNat 256 i))) 0) 32
  let a ← hearAt code W w (d, j) (name ++ [j, 3] ++ st ++ (List.range (W d).N).flatMap fun _ => t)
  return a.1 ≠ []
/-- A move in a dispute. A call that is not for hear (entry 13) counts as a fault, and so does a report that takes back byte 0 (made). -/
def sit {τ : Type} (d : Num) (y : Runner) (s : Stage τ) (x : Move) : Orc ((Option Y × Stage τ) × Stage τ) :=
  (move R (fun z k a => (answerOn m W w (d, k) a.tail).map fun r => (r.1, z, r.2.2 || a.head? ≠ some 13)) (W d).N (fun k => Honest W (d, k)) s x y).map
    fun r => let t := { r.2 with flag := r.2.flag || (s.told.headD 0 ≠ 0 ∧ r.2.told.headD 0 = 0) }; ((r.1.1, t), t)
/-- If ans is not empty, the first wave, further waves without a deadline and this first answer of a corrupt i come before the moves of
B. A call has faulted, or the dispute is not over (byte 2) after four deadlines, three for a row and two if
nothing was made; or every session had a good party, the stored share has the head of the committee, and: an honest party is named; or more
than 2f parties are good and hold stored shares, and: one of them is left out as late, but for a j whose value is not true; or the dispute is over, and
a claim or row that a good i can make counts as not made, or neither is i named nor j out after a claim, or a corrupt i is not named
after a claim on a true value of a good j, or after a row that more than f good parties deny. -/
def misjudged (B : Player Unit) (y : Runner := Lang.Proc.events) : Orc Bool := do
  let row := c.inp.length = 1; let i := c.inp.nat.getD (if row then 0 else 65) 0; let j := c.inp.nat.getD 66 128; let name := c.file.nat.take 64
  let N := (W c.d).N; let hon := fun k => Honest W (c.d, k)
  let r ← Stage.run ⟨(.replicate (2 ^ 20) 0, []), (), fun _ => [], (List.range N).filter (hon ·), w.flag, [], 0, 0⟩ R.open c.inp.nat c.file.nat [] [] y
  let lead : List Move := if c.ans = [] then [] else .next c.hint :: .replicate c.wait (.next []) ++ [.hand i c.ans]
  let s ← ((lead.foldr (fun x k => .ask x fun _ => k) B : Player Unit).via (sit m R W w c.d y) r.2).map (·.2)
  let v ← shows code W w c.d (c.inp.nat.take (c.inp.length - if c.inp.nat[131]? = some 3 then 32 else 0))
  let a ← hearAt code W w (c.d, i) (name ++ i :: if row then [0] else 1 :: c.inp.nat)
  let dg ← hash .cshake ([71, 0, 0, 2] ++ name ++ i :: c.ans.nat.take (64 * (N - 1))) 64
  let no ← s.good.mapM fun l => hearAt code W w (c.d, l) (name ++ [l, 2, i, l] ++ dg ++ cut c.ans.nat (64 * (N - 1) + 32 * (l - if i < l then 1 else 0)) 32)
  let made := s.told.headD 0 ≠ 0; let over := s.told.getD 2 0 ≠ 0
  return decide (s.flag = true ∨ ((if ¬ made then 2 else if row then 3 else 4) ≤ s.lates ∧ ¬ over) ∨
    ¬ w.NoGood W ∧ c.file.length = 8813 ∧ cut c.file.nat 8800 12 = head W c.d ∧
    ((∃ k, hon k ∧ s.Names k) ∨ (2 * (W c.d).f < s.good.length ∧ ∀ k ∈ s.good, (w.input W (c.d, k) .batch 0 name).isSome) ∧
      ((∃ k ∈ s.good, s.Late k ∧ (k = j → v = true)) ∨ over ∧
        (i ∈ s.good ∧ a.1 ≠ [] ∧ ¬ made ∨ made ∧ ¬ row ∧ ¬ (s.Names i ∨ s.Names j ∨ s.Late j) ∨
        ¬ hon i ∧ ¬ s.Names i ∧ if row then c.ans.length = 96 * (N - 1) ∧ (W c.d).f < no.countP (·.1 = [0])
          else c.ans.length = 32 * (N - 1) ∧ j ∈ s.good ∧ v = true ∧ cut c.inp.nat 1 64 = name))))
def Judges (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans Plaint → (n k r g : Nat) → KemAdv) : Prop :=
  Bounded code red (misjudged code (fun _ => codeMachine code) R)
end
end Threshold.Moulin.Out
