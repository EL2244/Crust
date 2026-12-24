import NistP.Small.Step.Start
import NistP.Small.Check.Text
import NistP.Edge.QuietDef
/-! # Calls of the programs of any_time that end -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Text NistP.Small.Taint

/-- Calls of a program of any_time with these further arguments: cpu, PACE and MODE zero, the length, and CHOICE. -/
def textCalls (cpus : List (ℕ × ℕ)) (top : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [0, 1].flatMap fun v => cpus.flatMap fun c => [(v, 0, 0, c), (v, 5, 0, c), (v, 2, 0, c), (v, 2, top, c)]
def TextGoes (P : Program) (cpus : List (ℕ × ℕ)) (top : ℕ) : Prop := ∀ x ∈ textCalls cpus top, Tame (Far.says x.1).outside ["fastp_machine"] [] ∧ ∃ m seen,
  Runs P (Far.says x.1).outside (timing x.2.1).name (arguments P (8 * 31) (8 * 17) ++ [.int x.2.2.2.1, .int 0, .int 0, .int x.2.2.1, .int x.2.2.2.2]) (laidOut P [object (8 * 31) true [], object (8 * 17) true []]) (.int x.1) m seen
abbrev textJob (P : Program) (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Step.Job :=
  ⟨.ends (.says x.1) x.1 [], (timing x.2.1).name, arguments P (8 * 31) (8 * 17) ++ [.int x.2.2.2.1, .int 0, .int 0, .int x.2.2.1, .int x.2.2.2.2], [.coloured (8 * 31) true [], .coloured (8 * 17) true []]⟩
theorem text_goes {l : List Program} {cpus top} (h : Step.All l id fun _ P => (textCalls cpus top).map (textJob P)) : ∀ P ∈ l, TextGoes P cpus top := fun P hP x hx =>
  ⟨fun f hf _ _ _ _ e => by cases List.mem_singleton.1 hf; cases e; exact ⟨rfl, fun _ _ => rfl, fun _ _ h => absurd rfl h, nofun⟩,
    let ⟨m, s, r, _⟩ := (h P hP).runs (List.mem_map_of_mem hx) rfl; ⟨m, s, r⟩⟩

end NistP.Small.Watch
