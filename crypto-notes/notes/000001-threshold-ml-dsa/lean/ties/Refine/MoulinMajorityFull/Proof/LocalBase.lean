import Refine.MoulinMajorityFull.Proof.AbsLine
import Refine.MoulinMajorityFull.Proof.ClaimBad
/-! # A run on bytes as a program, and what it means that translated code meets it

The proof models each run as a program that asks the oracles and the line, and nothing else. exec runs such a program
on a line at fixed tables, as the translated code runs on its line.

Meets says that a translated call does what a program does from the same line. Where the program ends with a value,
the call returns a related value. Where it halts, the call returns an error of the same kind, and where the line stops
at a trade, the call returns some error. In each case the call leaves the line as the program does.

*Limits.* Meets says nothing where the program asks spent, or where the line stops with no message because its next
answer is of another kind or a call finds no host. A chain's step replays its own answers and has a host, so such a
stop does not arise there. Meets also says nothing if the program reads an oracle answer that code and game read apart
(Bad in Proof.ClaimBad): an answer of H on 48 bytes that does not serve SampleInBall, or a stream on which some draw
can run out. This premise covers the points that Risky names, and leaves out the streams that the code reads as plain
bytes. The code does not go on past a spent draw, since the model of spend does not return. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)

/-- What a run asks beside its own computing: the oracles, a trade, a last message left for the caller, the calls on the
host, and spent. -/
inductive Query | fn (f : Fun) | ora (z : Ora) | trade (m : Option Bytes) | leave (m : Option Bytes)
  | fresh (p : ℕ) | lacks (a : Dig) | create (a : Dig) (x : Bytes) | filled (empty : Bool) | dec (ct : Bytes)
  /-- A point past which nothing is claimed. No run of a party asks it (Proof.JoinUnspent), and the coordinator's steps
  ask it at an answer that no whole round brings (Proof.CoordinatorLocal). -/
  | spent
/-- The answer to each question. A read of the source gives a stream, or none if it failed, and spent has no answer. -/
abbrev Query.Ans : Query → Type
  | .fn f => f.Ans | .ora z => z.Ans | .trade _ => Got | .leave _ => Unit | .fresh _ => Option MoulinMajority.Stream
  | .lacks _ | .create .. | .filled _ => Bool | .dec _ => Coins | .spent => Empty
/-- Why a run ends before its result: a failed test, a disclosure after End, a complaint, a failed source, or a disk that
does not take or confirm the stored share. -/
inductive Halt | fail | disclosed | complaint | source | disk deriving DecidableEq
/-- A run's program: it asks questions, and ends with a value or a halt. -/
abbrev Prg := ExceptT Halt (Prog Query Query.Ans)
/-- Asks the question q. -/
def query (q : Query) : Prg q.Ans := ExceptT.lift (.ask q .ret)
/-- Ends the run for the reason h. -/
def halt {α : Type} (h : Halt) : Prg α := throw h
/-- Goes on if p holds, and else halts with h, which is a failed test by default. -/
def need (p : Prop) [Decidable p] (h : Halt := .fail) : Prg Unit := if p then pure () else throw h

/-- How a program ends on a line: with a value, at a line that has stopped, or at spent. -/
inductive Exit (α : Type) | ok (a : α) | stop | spent
/-- Runs the program p on the line l at the tables X. A draw takes an arbitrary value of its support, and a call that
finds no answer of its kind stops the line. -/
def exec (X : Tables) {α : Type} : Prog Query Query.Ans α → Line → Exit α × Line
  | .ret a, l => (.ok a, l)
  | .draw p k, l => exec X (k p.support_nonempty.some) l
  | .ask q k, l => match q, k with
    | .fn f, k => exec X (k (X.call f)) l
    | .ora z, k => exec X (k (X.ora z)) l
    | .trade m, k => match l.trade m with | (some r, l') => exec X (k r) l' | (none, l') => (.stop, l')
    | .leave m, k => exec X (k ()) (l.leave m)
    | .fresh pu, k => match l.fresh pu with | (some (.fresh y), l') => exec X (k (y.map X.source)) l' | (_, l') => (.stop, l')
    | .lacks a, k => match l.lacks a with | (some (.lacks b), l') => exec X (k b) l' | (_, l') => (.stop, l')
    | .create a x, k => match l.create a x with | (some (.create b), l') => exec X (k b) l' | (_, l') => (.stop, l')
    | .filled e, k => match l.filled e with | (some (.sound b), l') => exec X (k b) l' | (_, l') => (.stop, l')
    | .dec ct, k => match l.dec X ct with | (some (.dec c), l') => exec X (k c) l' | (_, l') => (.stop, l')
    | .spent, _ => (.spent, l)

/-- The inputs of the oracles that p asks on the line l, in the order in which exec runs it. A read of the source adds
none. -/
def pointsAsked (X : Tables) {α : Type} : Prog Query Query.Ans α → Line → List Point
  | .ret _, _ => []
  | .draw p k, l => pointsAsked X (k p.support_nonempty.some) l
  | .ask q k, l => match q, k with
    | .fn f, k => .inr f :: pointsAsked X (k (X.call f)) l
    | .ora z, k => .inl z :: pointsAsked X (k (X.ora z)) l
    | .trade m, k => match l.trade m with | (some r, l') => pointsAsked X (k r) l' | (none, _) => []
    | .leave m, k => pointsAsked X (k ()) (l.leave m)
    | .fresh pu, k => match l.fresh pu with | (some (.fresh y), l') => pointsAsked X (k (y.map X.source)) l' | _ => []
    | .lacks a, k => match l.lacks a with | (some (.lacks b), l') => pointsAsked X (k b) l' | _ => []
    | .create a x, k => match l.create a x with | (some (.create b), l') => pointsAsked X (k b) l' | _ => []
    | .filled e, k => match l.filled e with | (some (.sound b), l') => pointsAsked X (k b) l' | _ => []
    | .dec ct, k => match l.dec X ct with | (some (.dec c), l') => pointsAsked X (k c) l' | _ => []
    | .spent, _ => []

/-- The inputs at which code and model may read an oracle apart: H on 48 bytes, which SampleInBall reads, and the streams
that draws read. These are all streams of G but those at "tie", "seed", "key" and "source", and all streams of the PRF
but those at "echo", "run" and "pair". -/
def Risky : Point → Prop
  | .inl (.h y) => y.length = 48
  | .inr (.g l _) => l ∉ [label "tie", label "seed", label "key", label "source"]
  | .inr (.prf _ l _) => l ∉ [label "echo", label "run", label "pair"]
  | _ => False

/-- The translated call c does what the program p does from the line l, if no Risky input that p asks is Bad. Where p ends
with a value, c returns a value related by R. Where p halts, c returns an error of that kind, and where the line stops
at a trade, some error. In these cases c leaves the line as p does, and in the others nothing is claimed. -/
def Meets {T L β : Type} (X : Tables) (line : L → Line) (kind : T → Halt → Prop) (c : Aeneas.Std.Result (T × L))
    (p : Prg β) (l : Line) (R : T → L → β → Prop) : Prop :=
  (∀ z ∈ pointsAsked X p.run l, Risky z → ¬ Bad X z) → match exec X p.run l with
  | (.ok (.ok b), l') => ∃ t L', c = .ok (t, L') ∧ line L' = l' ∧ R t L' b
  | (.ok (.error h), l') => ∃ t L', c = .ok (t, L') ∧ line L' = l' ∧ kind t h
  | (.stop, l') => l'.out ≠ none → ∃ t L', c = .ok (t, L') ∧ line L' = l' ∧ ∃ h, kind t h
  | (.spent, _) => True

theorem exec_pure (X : Tables) {α : Type} (a : α) (l : Line) : exec X (pure a : Prog Query Query.Ans α) l = (.ok a, l) := rfl
theorem exec_bind (X : Tables) {α β : Type} (p : Prog Query Query.Ans α) (f : α → Prog Query Query.Ans β) (l : Line) :
    exec X (p >>= f) l = match exec X p l with
      | (.ok a, l') => exec X (f a) l' | (.stop, l') => (.stop, l') | (.spent, l') => (.spent, l') := by
  induction p generalizing l with
  | ret a => rfl
  | draw p k ih => exact ih _ l
  | ask q k ih =>
    show exec X (.ask q fun r => k r >>= f) l = _
    cases q with
    | fn g => exact ih _ l
    | ora z => exact ih _ l
    | trade m =>
      simp only [exec]
      rcases l.trade m with ⟨_ | r, l'⟩
      · rfl
      · exact ih _ _
    | leave m => exact ih _ _
    | fresh pu =>
      simp only [exec]
      rcases l.fresh pu with ⟨_ | ⟨_⟩ | ⟨s⟩ | _ | _ | _ | _, l'⟩ <;> first | rfl | exact ih _ _
    | lacks a =>
      simp only [exec]
      rcases l.lacks a with ⟨_ | ⟨_⟩ | _ | ⟨b⟩ | _ | _ | _, l'⟩ <;> first | rfl | exact ih _ _
    | create a x =>
      simp only [exec]
      rcases l.create a x with ⟨_ | ⟨_⟩ | _ | _ | ⟨b⟩ | _ | _, l'⟩ <;> first | rfl | exact ih _ _
    | filled e =>
      simp only [exec]
      rcases l.filled e with ⟨_ | ⟨_⟩ | _ | _ | _ | ⟨b⟩ | _, l'⟩ <;> first | rfl | exact ih _ _
    | dec ct =>
      simp only [exec]
      rcases l.dec X ct with ⟨_ | ⟨_⟩ | _ | _ | _ | _ | ⟨c⟩, l'⟩ <;> first | rfl | exact ih _ _
    | spent => rfl
theorem pointsAsked_bind (X : Tables) {α β : Type} (p : Prog Query Query.Ans α) (f : α → Prog Query Query.Ans β) (l : Line) :
    pointsAsked X (p >>= f) l = pointsAsked X p l ++ match exec X p l with | (.ok a, l') => pointsAsked X (f a) l' | _ => [] := by
  induction p generalizing l with
  | ret a => simp only [pointsAsked, exec, List.nil_append]; rfl
  | draw p k ih => exact ih _ l
  | ask q k ih =>
    show pointsAsked X (.ask q fun r => k r >>= f) l = _
    cases q with
    | fn g => simp only [pointsAsked, exec, List.cons_append]; rw [ih]
    | ora z => simp only [pointsAsked, exec, List.cons_append]; rw [ih]
    | trade m =>
      simp only [pointsAsked, exec]
      rcases l.trade m with ⟨_ | r, l'⟩
      · rfl
      · exact ih _ _
    | leave m => exact ih _ _
    | fresh pu =>
      simp only [pointsAsked, exec]
      rcases l.fresh pu with ⟨_ | ⟨_⟩ | ⟨y⟩ | _ | _ | _ | _, l'⟩ <;> first | rfl | exact ih _ _
    | lacks a =>
      simp only [pointsAsked, exec]
      rcases l.lacks a with ⟨_ | ⟨_⟩ | _ | ⟨b⟩ | _ | _ | _, l'⟩ <;> first | rfl | exact ih _ _
    | create a x =>
      simp only [pointsAsked, exec]
      rcases l.create a x with ⟨_ | ⟨_⟩ | _ | _ | ⟨b⟩ | _ | _, l'⟩ <;> first | rfl | exact ih _ _
    | filled e =>
      simp only [pointsAsked, exec]
      rcases l.filled e with ⟨_ | ⟨_⟩ | _ | _ | _ | ⟨b⟩ | _, l'⟩ <;> first | rfl | exact ih _ _
    | dec ct =>
      simp only [pointsAsked, exec]
      rcases l.dec X ct with ⟨_ | ⟨_⟩ | _ | _ | _ | _ | ⟨c⟩, l'⟩ <;> first | rfl | exact ih _ _
    | spent => rfl
end Refine.MoulinMajorityFull
