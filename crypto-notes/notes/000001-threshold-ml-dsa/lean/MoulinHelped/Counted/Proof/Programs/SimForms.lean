import MoulinHelped.Counted.Proof.Programs.SimTag
import MoulinHelped.Counted.Proof.Programs.SimTotal
import MoulinHelped.Counted.Proof.Programs.SimTry
import MoulinHelped.Counted.Proof.Programs.SimVeil
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Counted.Programs.Simulator
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
variable {G : Setup} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

def summedTries (z : Scene) (x : Step) : OverIdeal OutputShares := (∑ τ, · τ) <$> each 32 (tryAt z x)
theorem calls_eq (r : Row) (key : KeyInfo) (no ts msg tot x) : Sim.calls r key no ts msg tot x = summedTries (key.keyNo, no, ts, msg, tot, r) x := by
  cases x <;> rfl

def testTotals (s : State G) (a : OnlineRun G) : OutputShares := secretOf a.transcript.task.testers (G.f (G.committee a.party)) (s.sharesOf a.own.1)
def baseOf (s : State G) (of : ℕ) (X : Vals) : Vals := (s.fast.drawn.lookup (of, 0)).getD (cut (2944, 1280) X)
def drawnOn (s : State G) (no k of : ℕ) (base y : Vals) : List ((ℕ × ℕ) × Vals) :=
  ((no, k), y) :: (if k < 5 then [] else [((of, 0), base)]) ++ s.fast.drawn
def retagged (s : State G) (a : OnlineRun G) (k of : ℕ) (base y : Vals) : State G := { s with
  fast.drawn := drawnOn s a.own.1 k of base y
  runs := s.runs.map fun b => if b.own.1 = a.own.1 ∧ b.party ∈ a.transcript.task.testers then
    { b with own := (a.own.1, b.own.2 + Pi.single .tagTest (vanishing (G.committee a.party) b.party • y)) } else b }
def retagAt (s : State G) (a : OnlineRun G) (k of : ℕ) (sums : Vals) (tot : OutputShares) (X : Vals) (U : Fin 128 → Twin) : State G :=
  retagged s a k of (baseOf s of X) (gained ((k, a.transcript.task.receivers ≠ ∅), ((X, baseOf s of X), tot .tagTest, cut (16, 32) sums), U))
theorem only_congr {p p' : ℕ → Prop × Prop} (h : ∀ n, ((p n).1 ↔ (p' n).1) ∧ ((p n).2 ↔ (p' n).2)) (u : Vals) : only p u = only p' u := by
  rw [show p = p' from funext fun n => Prod.ext (propext (h n).1) (propext (h n).2)]
theorem picked_eq (k : ℕ) (hand : Prop) (e u : Vals) : picked ((k, hand), e, u) = only (fun n =>
    ((if k = 3 then n < 2 ∨ n = 6 ∧ hand else n = k) ∧ (k = 5 → ∃ g, (e g).1 ≠ 0),
      (if k = 3 then n < 2 ∨ n = 6 ∧ hand else n = k) ∧ (k = 5 → ∃ g, (e g).2 ≠ 0))) u := by
  have q {p : Prop} [Decidable p] {l : List ℕ} {n : ℕ} : n ∈ (if p then l else []) ↔ n ∈ l ∧ p := by split_ifs <;> simp [*]
  unfold picked onlyIn; exact only_congr (fun n => by simp only [q, mem_drawnAt, and_self]) _
theorem retag_eq (s : State G) (a k of x sums) : viaIdeal (s.retag a k of x sums) =
    if k = 2 ∨ (s.fast.drawn.lookup (a.own.1, k)).isSome then pure s else
      retagAt s a k of sums (testTotals s a) (x (testTotals s a)) <$> sample (unif (Fin 128 → Twin)) := by
  unfold State.retag; dsimp only
  rw [apply_ite viaIdeal]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine congrArg (Prog.draw _) (funext fun U => congrArg Prog.ret ?_)
  unfold retagAt gained kept; simp only [picked_eq, gapped, element_cut]; rfl

def withExtra (s : State G) (no : ℕ) (y : OutputShares) : State G := { s with fast.extra := Function.update s.fast.extra no (s.fast.extra no + y) }
theorem withExtra_zero (s : State G) (no : ℕ) : withExtra s no 0 = s := by simp [withExtra]
theorem totals_extra (s : State G) (a : OnlineRun G) (y : OutputShares) : (withExtra s a.own.1 y).secrets a = s.secrets a + y := by
  simp only [State.secrets, withExtra, Function.update_self, add_assoc]; rfl
def sentOn (s : State G) (d : Transcript G) : Party G → Vals := (s.fast.pads.lookup d).getD 0
def markedAs (s : State G) (a : OnlineRun G) (f : Outgoing G OutputShares) (x y : Vals) (N : List (Transcript G × Vals)) : Vals × State G :=
  State.formed { s with fast.pads := (a.transcript, Function.update (sentOn s a.transcript) a.party y) :: s.fast.pads, fast.notes := N } a f (y + x)
def fieldAt (s : State G) (a : OnlineRun G) (f : Outgoing G OutputShares) (j : Party G) : Vals :=
  (f.body (additiveShares a.transcript.task j (s.sharesOf a.own.1 j + vanishing a.transcript.task.committee j • s.fast.extra a.own.1))).sum
def lastAs (s : State G) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (T : OutputShares) (y : Vals) : Vals × State G :=
  markedAs s a f x (∑ j ∈ a.transcript.task.signers \ G.corrupt, fieldAt s a f j + y - ∑ j ∈ (a.transcript.task.signers \ G.corrupt).erase a.party, sentOn s a.transcript j)
    ((a.transcript, (f.body (Function.update T .part 0)).sum + y) :: s.fast.notes)
abbrev Noise := Fin (2 ^ 21) → Twin
theorem ideal_not {a : OnlineRun G} {f x s} (e : ¬ f.holds (s.last a)) : viaIdeal (State.ideal a f x s) = pure (0, s) := by
  unfold State.ideal; dsimp only; rw [if_neg e]; rfl
theorem ideal_other {a : OnlineRun G} {f x s} (e : f.holds (s.last a)) (e' : ¬ s.Last a) : viaIdeal (State.ideal a f x s) =
    (fun U : Noise => markedAs s a f x (nth U) s.fast.notes) <$> sample (unif Noise) := by
  unfold State.ideal; dsimp only; rw [if_pos e]; simp only [if_neg e']; rfl
theorem ideal_last {a : OnlineRun G} {f x s} (e : f.holds (s.last a)) (e' : s.Last a) : viaIdeal (State.ideal a f x s) =
    (fun U : Noise => lastAs s a f x (s.secrets a) (veilAt (shadeOf s a (s.secrets a) (nth U)) f.step)) <$> sample (unif Noise) := by
  unfold State.ideal; dsimp only; rw [if_pos e]; simp only [if_pos e', veil_eq]; rfl
section
variable {a : OnlineRun G} {f : Outgoing G OutputShares} {x : Vals} {s : State G}
theorem pad_other (e : a.transcript.task.cap.1 ≠ 1) : Sim.pad a f x s = pure (0, s) := by
  obtain ⟨_, ⟨t, past⟩, _⟩ := a; cases t; exacts [rfl, absurd rfl e, rfl]
theorem pad_batch {S key K} (e : a.transcript.task = .batch S key K) : Sim.pad a f x s =
    (if f.holds (s.last a) ∧ s.Last a then summedTries (key.keyNo, a.own.1, (a.transcript.past.getD 0 {}).request.1, (a.transcript.past.getD 0 {}).request.2,
      s.secrets a, a.transcript.task.row) f.step else pure 0) >>= fun y => viaIdeal (State.ideal a f x (withExtra s a.own.1 y)) := by
  obtain ⟨_, ⟨t, past⟩, _⟩ := a; subst e
  simp only [← calls_eq, show past.getD 0 {} = past.headD {} by cases past <;> rfl]
  unfold Sim.pad; dsimp only; split_ifs <;> rfl
theorem pad_not (e : ¬ f.holds (s.last a)) : Sim.pad a f x s = pure (0, s) := by
  cases q : a.transcript.task with
  | batch S key K => rw [pad_batch q, if_neg (fun g => e g.1)]; change viaIdeal (State.ideal a f x (withExtra s _ 0)) = _; rw [withExtra_zero, ideal_not e]
  | _ => exact pad_other (by rw [q]; simp [Task.cap])
theorem pad_early (e₀ : a.transcript.task.cap.1 = 1) (e : f.holds (s.last a)) (e' : ¬ s.Last a) : Sim.pad a f x s =
    (fun U : Noise => markedAs s a f x (nth U) s.fast.notes) <$> sample (unif Noise) := by
  cases q : a.transcript.task with
  | batch S key K => rw [pad_batch q, if_neg (fun g => e' g.2)]; change viaIdeal (State.ideal a f x (withExtra s _ 0)) = _; rw [withExtra_zero, ideal_other e e']
  | _ => rw [q] at e₀; cases e₀
def closing (s : State G) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (T y : OutputShares) : OverIdeal (Vals × State G) :=
  (fun U : Noise => lastAs (withExtra s a.own.1 y) a f x (T + y) (veilAt (shadeOf s a (T + y) (nth U)) f.step)) <$> sample (unif Noise)
theorem pad_last {S key K} (e₀ : a.transcript.task = .batch S key K) (e : f.holds (s.last a)) (e' : s.Last a) : Sim.pad a f x s =
    summedTries (key.keyNo, a.own.1, (a.transcript.past.getD 0 {}).request.1, (a.transcript.past.getD 0 {}).request.2, s.secrets a, a.transcript.task.row) f.step >>=
      closing s a f x (s.secrets a) := by
  rw [pad_batch e₀, if_pos ⟨e, e'⟩]
  refine congrArg (_ >>= ·) (funext fun y => ?_)
  rw [ideal_last (s := withExtra s a.own.1 y) e e', totals_extra]; rfl
end
theorem mem_marks {κ γ : Type} {_ : BEq κ} [LawfulBEq κ] {x : κ} : ∀ {l : List (κ × γ)}, x ∈ l.map (·.1) ↔ (l.lookup x).isSome
  | [] => by simp
  | (y, u) :: l => by
    by_cases e : x = y
    · simp [e]
    · simp [List.lookup_cons, beq_false_of_ne e, e, ← mem_marks (l := l)]

theorem addV : Made 400 fun g => ∀ E (z : Held (_root_.Cost.both vals vals)), Ev E z.w (z.a.1 + z.a.2) vals g (2 ^ 32) :=
  ⟨_, fun E z => (ev_into (r := vals)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem subV : Made 500 fun g => ∀ E (z : Held (_root_.Cost.both vals vals)), Ev E z.w (z.a.1 - z.a.2) vals g (2 ^ 32) :=
  ⟨_, fun E z => (ev_into (r := vals)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev overCode (c g : Code) : Code := walk c (.num 0) (.comp (.comp addV.code (.pair (.comp .fst .snd) (.comp g (.pair .fst (.comp .snd .snd)))))
  (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)))
theorem ev_over [Fair G] {S : Finset (Party G)} {x : Party G → Vals} {g : Code} (h : Ev E v S seatSet c m) (e : #S ≤ 128)
    (H : ∀ j ∈ S, Ev E (pair v (code j)) (x j) vals g n) : Ev E v (∑ j ∈ S, x j) vals (overCode c g) (m + 128 * (n + 2 ^ 32 + 60) + 20) := by
  rw [sum_sort, List.sum_eq_foldl, List.foldl_map]
  refine (Ev.foldl vals (k := 128) (r := fun j w => seat j w ∧ j ∈ S) (h.as fun _ p => (many_mem (seatSet_sort p e) fun j q => (mem_sort _).1 q).le
    (by simpa using e)) Ev.blank fun y => call2 (f := (· + ·)) (addV.spec E) (evAt (.comp .fst .snd) y.ok.1 rfl)
      (evAfter (c' := .pair .fst (.comp .snd .snd)) (y.ok.2.1.1 ▸ H _ y.ok.2.2) rfl)).le ?_
  simp only [nsz]; omega
end MoulinHelped.Counted.Programs.Simulator
