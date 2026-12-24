import Refine.MoulinCore.Proof.Encode.Math
import Refine.MoulinCore.Proof.Field.Fp
import Refine.MoulinCore.Proof.Field.Fq
import Refine.MoulinCore.Proof.Fips.BitsMath
import Refine.MoulinCore.Proof.Stream.Kept
import Refine.MoulinMajority.Statement.Sessions
import Shared.Games.Base.Mean
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup}

def enterKeep (t : MoulinMajority.Task G) (j : Party G) (out : OutputShares) (v share : Vals) : OutputShares := match t with
  | .keygen _ => out + Pi.single .wideMask v
  | .batch .. => Function.update out .key share
  | .reshare S .. => fun x => if j ∉ S then (if x = .keyMask then out x else 0) else match x with
      | .key => share | .pad => out .pad - out .part | .checkCoin | .blind => out x | _ => 0

def passOut (κ : PrepResult G) (j : Party G) (t : MoulinMajority.Task G) (o : PartyState G) : OutputShares :=
  κ.out j o + Pi.single .pad (padOver j t.parties o.streams .online)

def Here.passed (H : Here G) : Here G := if H.l.task.slots = 0 then { H with l := { H.l with runBelow := .inr 0 } } else
  { H with l := { H.l with runBelow := .inr 0, task := H.l.task.afterCommit, n := 17 }, past := (Transcript.afterCommit ⟨H.l.task, H.past⟩).past }
theorem Here.passed_of {H : Here G} (hk : H.l.task.slots = 0) : H.passed = { H with l := { H.l with runBelow := .inr 0 } } := if_pos hk

theorem pass_run (κ : PrepResult G) (share : Vals) (H : Here G) :
    (pass κ share).run H = (pure (enterKeep H.l.task H.l.party (passOut κ H.l.party H.l.task H.own) H.wide share, H.passed) : Prg _) := by
  simp only [pass, passOut, enterKeep, Here.passed, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind]
  cases H.l.task <;> rfl

theorem enter_eq {m : Type → Type 1} [Monad m] [LawfulMonad m] (η : Hooks G m) (e : Entry G) (s : State G) (v : Vals)
    (hw : ∀ b, η.wideMask b = pure v) :
    State.enter η e s = State.settle η s.runs.length (match e.transcript.task with
      | .keygen _ => (fun _ => none) <$> keygenFinish e.transcript.task e.party (e.transcript.reply 1).sid e.runNo e.keyNo
      | .batch _ key _ => some <$> openMaskedKey e.transcript.task e.party key (e.transcript.reply 4).word e.revealed
      | .reshare _ key ρ => (fun _ => none) <$> resharing e.transcript.task e.party key ρ e.runNo)
      { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, enterKeep e.transcript.task e.party e.out v ((s.share e.transcript.task e.party).getD 0)), [], none, none⟩] } := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t <;> simp [State.enter, hw, enterKeep]
  congr

theorem digest_after_of {d : Transcript G} (hk : d.task.slots = 0) : d.afterCommit = d := if_pos hk

theorem pass_eq {m : Type → Type 1} [Monad m] [LawfulMonad m] (w : World G) (μ : Mode G m) (a : PrepRun G) (κ : PrepResult G)
    (I : SessionId G) (hI : a.transcript.sid = some I) (hfirst : ∀ w a κ, μ.firstCommit w a κ = pure 0) (hz : ∀ x ∈ w.committed, x.2 = 0) :
    World.commit w μ a κ = (let w' := if (w.committed.lookup I).isSome then w else { w with committed := w.committed ++ [(I, 0)] }
      let no := (w'.committed.map (·.1)).idxOf I
      (·, w') <$> μ.enter ⟨a.party, a.transcript.afterCommit, no, (w'.committed.take no).countP (·.1.1 matches .keygen _), κ.revealed,
        passOut κ a.party a.transcript.task (w'.own a)⟩) := by
  have zero : ∀ l : List (SessionId G × (Party G → OutputShares)), (∀ x ∈ l, x.2 = 0) → (l.lookup I).getD 0 = 0 := by
    intro l h; induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.lookup]
      split
      · exact h x (by simp)
      · exact ih fun y hy => h y (by simp [hy])
  simp only [World.commit, hI, Option.elim]
  split_ifs with h
  · simp only [pure_bind, passOut]
    rw [zero w.committed hz]; simp; rfl
  · simp only [hfirst, map_pure, pure_bind, passOut]
    rw [zero (w.committed ++ [(I, 0)]) (by intro x hx; rcases List.mem_append.1 hx with hx | hx; exacts [hz x hx, by simp at hx; simp [hx]])]
    simp; rfl
end Refine.Moulin
