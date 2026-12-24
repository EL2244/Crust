import Witness.Isolated.Leaves
/-! # The bounds of the stack area, the return address, and the trace and unspecified values of an interrupted run -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Limits
open Isa Isa.Core Isa.X86 Edge Executions Handlers
open Stack hiding ev
open Leaves (setting)

/-! ## One byte past a bound -/

def byte (d : W) : Instr := intel .mov [.mem { base := some 4, disp := d, size := 1 }, .imm 0]

theorem past_red_zone : ¬Calm false [byte (-129)] := disturbed (by decide +kernel)
theorem highest : ¬Calm true [arm (.st 1 1 (.off 32 (-1)))] := disturbed (by decide +kernel)
theorem lowest : ¬Calm true [arm (.st 1 1 (.off 32 (-512)))] := disturbed (by decide +kernel)
theorem descends : ¬Calm true [lower 513, arm .nop] := disturbed (by decide +kernel)

/-! ## Chosen states, handlers and unspecified values -/

/-- `Undisturbed` under the handler `h`. -/
abbrev Under (a64 : Bool) (l : List Instr) (u : Nat → Loc → W) (s : State) (h : Mem) : Prop :=
  ∀ s' t, Undisturbed (load l) (sig a64) (modes a64) u s on [[s', t, fun _ : Nat => h]]

/-- After `n` steps the interrupted run has broken a rule, or differs in the address or in rdx. -/
theorem not_under {a64 l u s h} (n : Nat) (k : (run (load l) n u s).any (fun x =>
      x.2.all (·.rip != if a64 then s.reg A64.link else s.mem.word (s.reg (sig a64).sp) 8 0) &&
      (trial (load l) (sig a64) (modes a64) (s.reg (sig a64).sp) x.2.length u (fun _ => h) s).all fun t => t.rip != x.1.rip || t.reg 2 != x.1.reg 2) = true) :
    ¬Under a64 l u s h := fun c => by
  simp only [Option.any_eq_true, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at k
  obtain ⟨x, e, away, k⟩ := k
  obtain ⟨t, I, r, rip, -⟩ := c x.1 x.2 (steps_iff.2 ⟨_, e⟩) away
  simp [trial_of I, r, rip] at k

/-- The word at the stack pointer, or the register that holds the return address on AArch64, is the address of the first instruction. -/
theorem linked : ¬Under true [arm (.st 8 1 (.off 32 (-16)))] (fun _ _ => 0) { first true with mem _ := 0 } fun _ => 1 := not_under 1 (by decide +kernel)
theorem stacked : ¬Under false [byte (-129)] (fun _ _ => 0) { first false with reg l := if l = A64.link then 0 else (first false).reg l } fun _ => 1 :=
  not_under 1 (by decide +kernel)

/-- A word waits below the red zone. -/
def waiting (v : W) : List Instr :=
  [intel .sub [.r 4 64, .imm 256], intel .mov [stack 0, .imm v], intel .add [.r 4 64, .imm 256], intel .sub [.r 4 64, .imm 256]]

section
variable {env : Env} {g : Sig} {fixed : List Loc} {top : W} {u : Nat → Loc → W} {h : Nat → Mem} {s : State} {tr : List Event} {φ : State → Prop}

/-- The events of up to `n` steps under the handlers. -/
def events (env : Env) (g : Sig) (top : W) : Nat → (Nat → Loc → W) → (Nat → Mem) → State → List Event
  | 0, _, _, _ => []
  | n + 1, u, h, s => ((step env (u 0) { s with mem := fun a => if g.exposed top s a then h 0 a else s.mem a }).map fun x =>
    x.2 :: events env g top n (fun t => u (t + 1)) (fun t => h (t + 1)) x.1).getD []

instance [∀ r : Later s, Shown (φ r.state)] : Shown (∃ t, (∃ tr, Interrupted env g fixed top u h s t tr) ∧ φ t) :=
  (Shown.among (φ := fun tr => ∃ t, Interrupted env g fixed top u h s t tr ∧ φ t) ((List.range 8).map (events env g top · u h s))).of
    fun ⟨_, t, i, k⟩ => ⟨t, ⟨_, i⟩, k⟩

instance [∀ r : Later s, Shown (φ r.state)] : Shown (∃ t, (∃ u, Interrupted env g fixed top u h s t tr) ∧ φ t) :=
  (Shown.among (φ := fun u => ∃ t, Interrupted env g fixed top u h s t tr ∧ φ t) [fun _ _ => 0, setting Loc.of]).of fun ⟨_, t, i, k⟩ => ⟨t, ⟨_, i⟩, k⟩
end

/-- The handler replaces the address 7 by 6, from where a no-op leads to 7. -/
theorem detours : ¬Under false (waiting 7 ++ [intel .ret [], intel .nop [], intel .nop []]) (fun _ _ => 0) (first false) fun a => if a = 3840 then 6 else 0 :=
  not_under 5 (by decide +kernel)

/-- The handler replaces the word 1 by 0, and OF, which `lzcnt` leaves unspecified, could make up the sum. -/
theorem makes_up : ¬Under false (waiting 1 ++ [intel .lzcnt [.r 1 64, .r 3 64], intel .adox [.r 2 64, stack 0]]) (fun _ _ => 0) (first false) fun _ => 0 :=
  not_under 6 (by decide +kernel)

/-- The stack pointer leaves the stack if `lzcnt` sets OF. -/
def trusting : List Instr := [intel .lzcnt [.r 1 64, .r 3 64], intel (.cmov .o) [.r 4 64, .r 2 64], intel .nop []]

abbrev TrustingAt (u : Nat → Loc → W) : Prop := Framed ⟨trusting, [], []⟩ ⟨0, [], [], [], [], .any, []⟩ (fun _ => True) (sig false) (modes false) on
  [[load trusting, (fun _ => 0 : Nat → W), ([] : List W), first false, u, 0]]

theorem trusts : ¬TrustingAt (setting Loc.of) := fun k =>
  not_under (h := fun _ => 0) 3 (by decide +kernel) fun _ _ =>
    k (by shown) ⟨nofun, nofun, nofun, nofun⟩ (fun _ => by decide) ⟨by decide, nofun⟩ ⟨rfl, nofun, nofun⟩ trivial _ _ _

open Real Edge.Claims Isolated.Routines in
theorem copy_far : ¬(FramedCopy Edge.Claims.intel false "copy_far" on
    [[envOf Edge.Claims.intel none', copy Edge.Claims.intel "copy_far" false 8232 0, setting Loc.of, 40, (Edge.Claims.intel.labels.lookup "copy_far").getD 0, 2 ^ 51]]) := fun k => by
  have k := k (copies (by decide +kernel) fun _ hl => ⟨_, _, _, _, _, _, _, far.parts hl⟩) (by decide +kernel) (loaded (by decide +kernel)) (by decide +kernel) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h : (run (envOf Edge.Claims.intel none') 12 (setting Loc.of) (copy Edge.Claims.intel "copy_far" false 8232 0)).any (fun x => x.2.all (·.rip != 4096) &&
      (trial (envOf Edge.Claims.intel none') { a64 := false, params := [] } (modes false) 4096 x.2.length (setting Loc.of) (fun _ _ => 1)
        (copy Edge.Claims.intel "copy_far" false 8232 0)).isNone) = true := by decide +kernel
  simp only [Option.any_eq_true, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at h
  obtain ⟨x, e, away, no⟩ := h
  obtain ⟨_, I, -⟩ := k x.1 x.2 (fun _ _ => 1) (steps_iff.2 ⟨_, e⟩) away
  cases no.symm.trans (trial_of I)

/-- The search accepts accesses and a stack pointer at the bounds, a word that waits in a frame, and `trusting` where OF is clear. -/
theorem twins : Calm false [byte (-128), byte (-513)] ∧ Calm true [lower 512, arm (.st 1 1 (.off 32 0))] ∧
    Under false ((waiting 1).take 2 ++ [intel .lzcnt [.r 1 64, .r 3 64], intel .adox [.r 2 64, stack 0]]) (fun _ _ => 0) (first false) (fun _ => 0) ∧
    TrustingAt fun _ _ => 0 := by shown

end PQ.Isolated.Limits
