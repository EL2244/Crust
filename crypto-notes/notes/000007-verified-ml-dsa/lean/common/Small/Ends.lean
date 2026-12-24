import Small.RunFacts
import Small.Permute
import Small.Carry
import Small.Top
import Processor.ReplaceFacts
/-! The statements on the small machine as relations: each call ends. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Sponge
attribute [local irreducible] fuel

section
variable (c : Call) (k : Nat) (π : Sponge.St → Sponge.St)
/-- One step, with π at byte k of the image. -/
def Call.moveOn (s : State) : Option (Events × State) :=
  match (c.P.shell.drop 1).idxOf? s.ip with
  | some j => c.out (j + 1) s
  | none => if s.ip = c.P.code + k then c.permute π s else c.step s
/-- As Call.Runs. -/
inductive Call.RunsOn : State → Events → Prop
  | back {s} : s.ip = c.P.back → RunsOn s (c.last s)
  | stuck {s} : s.ip ≠ c.P.back → c.moveOn k π s = none → RunsOn s [.fault]
  | step {s t l r} : s.ip ≠ c.P.back → c.moveOn k π s = some (l, t) → RunsOn t r → RunsOn s (l ++ r)
end

namespace Ends
section
variable {ε : Type} (B : Binary ε) (code : ε → Proc) (F : ε → Place → Tr) (k : Nat)
def Implements : Prop :=
  ∀ e P ins junk s O, let c := B.call code e P ins junk true
    c.Ready s ins → Ev.fault ∉ trace O (code e) ins →
    ∃ u, c.Runs O s u ∧ noLeak u = marks O (code e) ins ∧ u = ((F e P).feed (trace O (code e) ins)).1
/-- With its own code for the hash functions, the binary has the events of the run under SHAKE, with G in the place of each call. -/
def Real (G : Dom → List Nat → List (List Nat)) : Prop :=
  ∀ e P ins junk s O, let c := B.call code e P ins junk
    (c true).Ready s ins → Ev.fault ∉ trace keccakOracle (code e) ins →
    ∃ u v, (c false).Runs O s u ∧ (c true).Runs keccakOracle s v ∧ u = replace G v
def Wipes : Prop :=
  ∀ e P ins junk s O, let c := B.call code e P ins junk false
    c.Ready s ins → Ev.fault ∉ trace keccakOracle (code e) ins → ∃ u, c.Runs O s u ∧ u.getLast? = some (.leak c.clean)
def Sponged (G : Dom → List Nat → List (List Nat)) : Prop :=
  ∀ π e P ins junk s, let c := B.call code e P ins junk true
    c.Ready s ins → Ev.fault ∉ trace (sponge π) (code e) ins → ∃ r v, c.RunsOn k π s r ∧ c.Runs (sponge π) s v ∧ r = replace G v
def Permutes (G : List Nat → List (List Nat)) : Prop :=
  ∀ e P ins junk s O, let c := B.call code e P ins junk false
    c.Ready s ins → Ev.fault ∉ trace keccakOracle (code e) ins → ∃ u r, c.Runs O s u ∧ c.RunsOn k keccakF s r ∧ u = fill G r
end

section
variable {c : Call} {k : Nat} {π : Sponge.St → Sponge.St} {s : State} {l l' : Events}
theorem runOn_move (n : Nat) : c.runOn k π (n + 1) s = if s.ip = c.P.back then c.last s else match c.moveOn k π s with
    | some (l, t) => l ++ c.runOn k π n t
    | none => [.fault] := by
  rw [Call.runOn]
  split
  · rfl
  · unfold Call.moveOn
    generalize (c.P.shell.drop 1).idxOf? s.ip = x
    cases x <;> rfl
/-- **A state has at most one run.** -/
theorem unique (h : c.RunsOn k π s l) (h' : c.RunsOn k π s l') : l = l' := by
  induction h generalizing l' with
  | back a => cases h' <;> first | rfl | contradiction
  | stuck a b =>
    cases h' with
    | back => contradiction
    | stuck => rfl
    | step _ e => rw [b] at e; cases e
  | step a b _ ih =>
    cases h' with
    | back => contradiction
    | stuck _ e => rw [b] at e; cases e
    | step _ e r => rw [b] at e; cases e; rw [ih r]
theorem runs_of_run (n : Nat) : ∀ s, Ev.fault ∉ c.runOn k π n s → c.RunsOn k π s (c.runOn k π n s) := by
  induction n with
  | zero => exact fun s h => absurd List.mem_cons_self h
  | succ n ih =>
    intro s h
    rw [runOn_move] at h ⊢
    split
    · next a => exact .back a
    · next a =>
      rw [if_neg a] at h
      split
      · next e => rw [e] at h; exact .step a e (ih _ fun m => h (List.mem_append_right _ m))
      · next e => exact .stuck a e
end

variable {c : Call} {O : Oracle} {s : State}
theorem run_ne (n : Nat) : ∀ s, Id.run (c.run (m := Id) O n s) ≠ [] := by
  induction n with
  | zero => exact fun _ => List.cons_ne_nil _ _
  | succ n ih =>
    intro s
    unfold Id.run
    rw [Call.run_move]
    split
    · unfold Call.last; split <;> exact List.cons_ne_nil _ _
    · split
      · exact fun e => ih _ (List.append_eq_nil_iff.1 e).2
      · exact List.cons_ne_nil _ _
/-- A run under a bound whose last event is leakage is a run. -/
theorem runs_of_last (n : Nat) {w} : ∀ s, (Id.run (c.run (m := Id) O n s)).getLast? = some (.leak w) →
    c.Runs O s (Id.run (c.run (m := Id) O n s)) := by
  induction n with
  | zero => intro s h; cases h
  | succ n ih =>
    intro s h
    unfold Id.run at h ⊢
    rw [Call.run_move] at h ⊢
    split
    · next a => exact .back a
    · next a =>
      rw [if_neg a] at h
      split
      · next l t e =>
        rw [e] at h
        refine .step a e (ih _ ?_)
        have z := run_ne (c := c) (O := O) n t
        dsimp only at h
        generalize Id.run (c.run (m := Id) O n t) = r at h z
        obtain ⟨y, x, rfl⟩ := List.eq_nil_or_concat r |>.resolve_left z
        simpa using h
      · next e => exact .stuck a e
theorem of_last {w} (h : (c.events O s).getLast? = some (.leak w)) : c.Runs O s (c.events O s) := runs_of_last fuel s h
theorem of_calm (h : Ev.fault ∉ c.events O s) : c.Runs O s (c.events O s) := Call.runs_of_run fuel s h

variable {ε : Type} {B : Binary ε} {code : ε → Proc} {F : ε → Place → Tr} {k : Nat}
theorem calm_ideal (h : Carries B code F) {e P ins junk s O} (r : (B.call code e P ins junk true).Ready s ins)
    (n : Ev.fault ∉ trace O (code e) ins) : Ev.fault ∉ (B.call code e P ins junk true).events O s :=
  calm_of (h.1 e P ins junk s O r n).1 n
theorem carries {G} (h : Carries B code F) (h2 : RealBy B code G) : Implements B code F ∧ Real B code G ∧ Wipes B code :=
  ⟨fun e P ins junk s O r n => ⟨_, of_calm (calm_ideal h r n), h.1 e P ins junk s O r n⟩,
    fun e P ins junk s O r n => ⟨_, _, of_last (h.2.2.1 e P ins junk s O { r with } n), of_calm (calm_ideal h r n), h2 e P ins junk s O r n⟩,
    fun e P ins junk s O r n => ⟨_, of_last (h.2.2.1 e P ins junk s O r n), h.2.2.1 e P ins junk s O r n⟩⟩
theorem sponged (h : Carries B code F) {G} (z : Small.Sponged k B code G) : Sponged B code k G := fun π e P ins junk s r n =>
  have y := z π e P ins junk s r n
  ⟨_, _, runs_of_run fuel s (by rw [y]; exact calm_of (noLeak_replace ..) (calm_ideal h r n)), of_calm (calm_ideal h r n), y⟩
theorem permutes (h : Carries B code F) {G} (z : Small.Permutes k B code G) : Permutes B code k G := fun e P ins junk s O r n => by
  have y := z e P ins junk s O r n
  obtain ⟨G', w⟩ := h.2.1
  have c : Ev.fault ∉ (B.call code e P ins junk false).events O s := by
    rw [show (B.call code e P ins junk false).events O s = _ from w e P ins junk s O { r with } n]
    exact calm_of (noLeak_replace ..) (calm_ideal h { r with } n)
  exact ⟨_, _, of_calm c, runs_of_run fuel s fun m => c (by rw [y]; exact fault_fill _ _ m), y⟩
end Ends
end Small
