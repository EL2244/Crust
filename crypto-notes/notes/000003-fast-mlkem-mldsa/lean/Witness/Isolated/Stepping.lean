import Witness.Isolated.Routines
/-! # Routines that only the two rules of `Steps` refuse -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Stepping
open Isa Isa.Sym Real Edge Edge.Claims Executions Isolated.Routines
open Isa.Core
open Isa.X86 hiding rsp rax

section
variable {env : Env} {I : (Nat → Loc → W) → State → State → List Event → Prop} {φ : Event → List Event → List Event}

theorem walked (done : ∀ {u s}, I u s s []) (next : ∀ {u s s1 e s' tr}, step env (u 0) s = some (s1, e) → I (fun t => u (t + 1)) s1 s' tr → I u s s' (φ e tr)) :
    ∀ {n u s s' t}, run env n u s = some (s', t) → I u s s' (t.foldr φ [])
  | 0, _, _, _, _, h => by cases h; exact done
  | n + 1, _, _, _, _, h => by
    rw [run] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i a _ _ _ b
    cases h
    exact next a (walked done next b)

/-- The rules are read from the constructors of `I`. The candidates for the last state are the states of the run, and these states
with the return address as instruction pointer. -/
@[reducible] def reached (done : ∀ {u s}, I u s s [])
    (next : ∀ {u s s1 e s' tr}, step env (u 0) s = some (s1, e) → I (fun t => u (t + 1)) s1 s' tr → I u s s' (φ e tr))
    {u s T} (leap : ∀ s', Shown (I u s s' [])) {ψ : State → Prop} [a : ∀ r : Later s, Shown (ψ r.state)] : Shown (∃ s', I u s s' T ∧ ψ s') :=
  let Ψ (s' : State) (t : List Event) := t.foldr φ [] = T ∧ ψ s' ∨ T = [] ∧ I u s { s' with rip := back } [] ∧ ψ { s' with rip := back }
  have b (r : Later s) (t) : Shown (Ψ r.state t) :=
    have := leap { r.state with rip := back }
    have : Shown (ψ { r.state with rip := back }) := a ⟨{ r.state with rip := back }, _, _, r.since.reg, r.since.mem⟩
    by dsimp only [Ψ]; infer_instance
  ⟨(List.range 80).any (after env u s false Ψ), fun h =>
    let ⟨_, _, h⟩ := List.any_eq_true.1 h
    (after_sound h).elim (nomatch ·.2) fun ⟨s', _, r, k⟩ => k.elim (fun k => ⟨s', k.1 ▸ walked (I := I) done next r, k.2⟩) fun k => ⟨_, k.1 ▸ k.2.1, k.2.2⟩⟩
end

instance {env u s T} {ψ : State → Prop} [∀ r : Later s, Shown (ψ r.state)] : Shown (∃ s', Steps env u s s' T ∧ ψ s') :=
  reached (env := env) .done .step fun _ => by first | exact ⟨true, fun _ => .done⟩ | exact .never

instance {p name a64 ins post P f x w} [Denied (P (x ++ [back]))] : Shown (LeafAt p name a64 ins post P f x w) :=
  let c := terms p name a64 ins post
  have : Tries ((Nat → W) → List W → List Event) := ⟨[fun _ _ => [], fun _ _ => trace (envOf p c) (start p c (x ++ [back]))]⟩
  by delta LeafAt; infer_instance

/-- Branches on a register that is not an input. -/
theorem branches : ¬LeafAt intel "enter_tells" false [] flags (fun _ => True) (fun _ => []) [] 3 := tells
/-- Does not return. -/
theorem spins : ¬At (EntersX86 faulty "enter_stays") rfl [0x1f80] := stays

/-- The search accepts the library's routine. -/
theorem twin : At (EntersX86 Code.edge_x86 "fastpq_edge_enter_x86") rfl [0x1f80] := by shown

end PQ.Isolated.Stepping
