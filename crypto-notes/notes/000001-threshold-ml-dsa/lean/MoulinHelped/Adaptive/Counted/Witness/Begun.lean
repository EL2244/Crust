import MoulinHelped.Adaptive.Counted.Front
import MoulinHelped.Adaptive.Witness.Same
/-! # The front's list of runs is that of the game -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open MoulinHelped.Adaptive.Witness (leaves_bind leaves_map leaves_any leaves_mono real heads heads_set heads_stop)
variable {G : Setup} {β γ : Type} [Bad]

/-- Each result of p meets P, from each state. -/
def Always (p : StateT (State G) X β) (P : β → Prop) : Prop := ∀ s, Leaves (fun r => P r.1) (p s)
omit [Bad]
theorem Always.any (p : StateT (State G) X β) : Always p fun _ => True := fun _ => leaves_any _
theorem Always.bind {p : StateT (State G) X β} {f : β → StateT (State G) X γ} {P Q} (hp : Always p P) (hf : ∀ b, P b → Always (f b) Q) :
    Always (p >>= f) Q := fun s => leaves_bind (fun _ h => hf _ h _) (hp s)
theorem Always.map (p : StateT (State G) X β) {f : β → γ} {Q : γ → Prop} (h : ∀ b, Q (f b)) : Always (f <$> p) Q := by
  rw [map_eq_pure_bind]; exact (Always.any p).bind fun b _ _ => h b
variable [Bad]
theorem heads_settle (w : World G) (c) (a : PrepRun G) (p : PreCommit G (PrepResult G)) :
    Always (World.settle w real c a p) fun r => heads r.2 = (heads w).set c (a.party, a.transcript.task) := by
  cases p with
  | done κ =>
    simp only [World.settle, World.commit]
    cases a.transcript.sid with
    | none => exact fun _ => List.map_set ..
    | some I =>
      simp only [Option.elim]
      split <;> exact .bind (P := (heads · = _)) (fun _ => List.map_set ..) fun _ h => .map _ fun _ => h
  | ask x => exact x.elim
  | _ => exact fun _ => List.map_set ..
theorem heads_reply (w : World G) (c r p) : Always (answer Task.plan real (.reply c r p) w) fun y => heads y.2 = heads w := by
  simp only [answer]
  split
  · rename_i a ha
    repeat' split
    all_goals first | exact fun _ => rfl | exact fun _ => heads_stop ha | skip
    all_goals exact .bind (P := fun w' : World G => w'.runs = w.runs) (by first | exact fun _ => rfl | exact .map _ fun _ => rfl) fun w' e =>
      (Always.any _).bind fun _ _ s => leaves_mono (fun _ u => u.trans (by rw [heads, e]; exact heads_set (a := a) ha)) (heads_settle w' c _ _ s)
  · exact fun _ => rfl
omit [Bad] in
theorem begun : Front.Begun := fun G => ⟨rfl, fun x z => by
  let _ := Bad.of z.fallen
  cases x with
  | start j t l =>
    suffices h : Always (begin real j t z.w) fun r => (Call.start j t l).begun (heads z.w) r.1 = heads r.2 from leaves_map (fun _ h => by exact h) (h z.s)
    refine (Always.any _).bind fun b _ s => ?_
    split
    exacts [by simp [Plan.party, exchange, World.settle, Leaves, Call.begun, heads, Run.send, bind, PartySteps.bind, pure, StateT.pure], rfl]
  | reply c r p l =>
    simp only [Call.act, Stand.answer, Stand.move, host, Functor.map_map]
    exact leaves_map (fun _ h => by exact h.symm) (heads_reply z.w c r.read _ z.s)
  | abort c =>
    simp only [Call.act, Stand.answer, Stand.move, host, answer]
    split
    exacts [(heads_stop ‹_›).symm, rfl]
  | fall j =>
    simp only [Call.act, Stand.answer]
    split_ifs
    exacts [by simp [Leaves, pure, Call.begun, Front.begun, Stand.without, Function.comp_def], rfl]
  | look | watch => rfl
  | h | a | tie => exact fun _ => rfl
  | next =>
    simp only [Call.act, Stand.answer, Stand.move, host, answer, StateT.run_map, Functor.map_map]
    exact leaves_map (fun _ _ => by rfl) (leaves_any _)
  | peek =>
    simp only [Call.act, Stand.answer, Stand.move, host, answer, StateT.run_map, Functor.map_map]
    exact leaves_map (fun _ _ => by rfl) (leaves_any _)
  | sign | fastSign | fastNext => exact leaves_map (fun _ _ => by rfl) (leaves_any _)⟩
end MoulinHelped.Adaptive.Counted.Witness
