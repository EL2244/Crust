import NistP.Small.Check.Steady
import NistP.Small.Check.Carry
import NistP.Small.Step.Start
/-! # The text of the crate around the assembly shows nothing of d, k and the digest, and leaves no copy of them in the objects that stay in memory in the IR

This is blind to what the machine is asked to run (see Watch.lean) and to values in variables. -/
namespace NistP.Small.Rust
open NistP.Edge NistP.Small.Text NistP.Small.Taint

structure Build where
  field : String
  crate : (ℕ → String) → String → Program
  lowered : String
  dump : ℕ → Dump
  head : ℕ → List ℕ × List ℕ
  pad : ℕ
  cpus : List ℕ

namespace Build
variable (b : Build) (cpu a n : ℕ)
def D := b.dump (cpu % 4096)
def plain (lowered := b.lowered) : Program :=
  handed s!"fastp_run_{b.field}" (b.crate (steady (b.D cpu) (b.head cpu).1 (b.head cpu).2 b.pad ((cpu + a) % 8) a n · ++ gate (b.D cpu) s!"fastp_run_{b.field}" a) (Llvm.carried lowered))
def text (lowered := b.lowered) : Program := lasting (b.plain cpu a n lowered)
/-- The public key and the signature are known; the shared secret is not. -/
def opens : Bool := a == 0 || a == 2
/-- The stack is shown, but after a digest with more bits than n, which lib.rs declares public. -/
def first : ℕ := if a = 2 ∧ (b.D cpu).form.bits < 8 * min n (b.D cpu).form.size then steadyOut (b.D cpu) a else steadyFirst (b.D cpu) a
/-- Two calls look alike, and there are calls that succeed and that fail. -/
def Steady (P : Program) : Prop :=
  (∀ X, Machine X "fastp_machine" (opens a) → Alike P X s!"fastp_call{a}_{n}" (steadyIn (b.D cpu) a n) (steadyOut (b.D cpu) a) (b.first cpu a n) (told a)) ∧
    ∀ w ∈ ways a, Goes P s!"fastp_call{a}_{n}" (steadyIn (b.D cpu) a n) (steadyOut (b.D cpu) a) w.1 w.2.1 w.2.2
/-- public_key, ecdh, ecdh_prepared and sign for each cpu; more lengths of digests for the first -/
def cases : List (ℕ × ℕ × ℕ) := b.cpus.flatMap (fun u => [(u, 0, 0), (u, 1, 0), (u, 5, 0), (u, 2, 64)]) ++ [0, 20, 32, 48, 65, 66, 128].map (b.cpus.headD 0, 2, ·)
def look (P : Program) (opens := opens a) (first := b.first cpu a n) (told := toldAt a (steadyIn (b.D cpu) a n)) : Step.Job :=
  Step.alike P "fastp_machine" opens s!"fastp_call{a}_{n}" (steadyIn (b.D cpu) a n) (steadyOut (b.D cpu) a) first told
def calls (P : Program) : List Step.Job := (ways a).map (Step.going P s!"fastp_call{a}_{n}" (steadyIn (b.D cpu) a n) (steadyOut (b.D cpu) a))
theorem steady {b : Build} {cpu a n P} (h : Step.Walks P (b.look cpu a n P :: b.calls cpu a n P)) : b.Steady cpu a n P := by
  refine ⟨fun _ => h.alike (.head _) fun r hr o h1 h2 _ => ?_, fun w hw => h.goes (.tail _ (List.mem_map_of_mem hw))⟩
  unfold toldAt at hr; unfold told
  split at hr <;> [skip; split at hr] <;> [skip; skip; cases hr] <;> cases List.mem_singleton.1 hr <;> simp_all <;> omega
abbrev jobs (c : ℕ × ℕ × ℕ) (P : Program) := b.look c.1 c.2.1 c.2.2 P :: b.calls c.1 c.2.1 c.2.2 P
/-- All that the walks take from a build. -/
def bare (dump : ℕ → Dump) (cpus : List ℕ) : Build := ⟨"", fun _ _ => ⟨[], []⟩, "", dump, fun _ => ([], []), 0, cpus⟩
theorem all {b : Build} {d u P} (hd : d = b.dump) (hu : u = b.cpus) (h : Step.All (bare d u).cases P (bare d u).jobs) : ∀ c ∈ b.cases, b.Steady c.1 c.2.1 c.2.2 (P c) := by
  subst hd hu; exact fun c hc => steady (h c hc)
/-- For tests. -/
def passes (P : Program) (opens := opens a) (first := b.first cpu a n) (told := toldAt a (steadyIn (b.D cpu) a n)) : Bool := Step.accepts P [b.look cpu a n P opens first told]
def ending (P : Program) : Bool := Step.accepts P (b.calls cpu a n P)
end Build

end NistP.Small.Rust
