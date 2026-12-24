import Runs.Run
/-! Runs of a call at the speed that tests need: registers and memory in arrays, and the instructions of the image decoded once. No theorem uses it. -/
namespace MlDsa.Processor.Fast
open Isa Isa.Core Machine
open Lang (Events Oracle)

/-- An instruction: whether it is listed, its effect, the address of the next one, the locations that it writes, and those among them that do not show. -/
structure Known where
  i : Instr
  ok : Bool
  μ : Micro
  next : W
  (writes hidden : List Loc)
def known (T : Target) (m : Mem) (a : W) : Option Known := do
  let (i, next) ← (T.fetch m).code a
  let μ ← sem (i.seenBy observer)
  let w := μ.sets.map (·.1) ++ μ.undef
  pure ⟨i, listed i ∧ plain i (load m a.toNat 4), μ, next, parity :: w, w.filter fun l => l < Loc.count ∧ l ∉ T.seen⟩
/-- Target.step, which tests keeps at the locations that are written. -/
def step (T : Target) (R : Rights) (code : Nat × Nat) (u : Loc → W) (s : State) (k : Known) : Option (List Nat × State) := do
  let (t, e) ← k.μ.step (fun _ => 0) k.next u s
  guard (k.ok ∧ inside [code] s.rip.toNat (k.next - s.rip).toNat ∧ R.allow (val s T.sp) (val t T.sp) e ∧
    ∀ l ∈ k.hidden, t.reg l = s.reg l ∨ l ∈ T.upper ∧ t.reg l = 0)
  pure (words e, { t with reg := fun l => if l = parity then shadow k.i e u s else t.reg l })
theorem setAll_other {l : Loc} : ∀ {p : List (Loc × W)} {ρ : Loc → W}, l ∉ p.map (·.1) → setAll ρ p l = ρ l
  | [], _, _ => rfl
  | (a, v) :: p, ρ, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [setAll, setAll_other h.2, if_neg h.1]
theorem step_eq {T : Target} (h : ∀ m, (T.fetch m).sym = fun _ => 0) (R code u s) :
    (known T s.mem s.rip).bind (step T R code u s) = T.step R code u s := by
  simp only [known, Target.step, stepM, Core.step, Env.seenBy]
  cases (T.fetch s.mem).code s.rip with
  | none => rfl
  | some x =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, h]
    cases sem (x.1.seenBy observer) with
    | none => rfl
    | some μ =>
      simp only [Option.bind_some, Option.pure_def, step, Option.bind_eq_bind]
      cases e : μ.step (fun _ => 0) x.2 u s with
      | none => rfl
      | some y =>
        have z : ∀ l, l ∉ μ.sets.map (·.1) ++ μ.undef → y.1.reg l = s.reg l := fun l n => by
          unfold Micro.step at e
          obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
          cases e
          exact setAll_other (by simpa [Function.comp_def] using n)
        have : (∀ l ∈ (μ.sets.map (·.1) ++ μ.undef).filter fun l => l < Loc.count ∧ l ∉ T.seen, y.1.reg l = s.reg l ∨ l ∈ T.upper ∧ y.1.reg l = 0) ↔
            T.keeps s y.1 = true := by
          simp only [Target.keeps, decide_eq_true_eq, List.mem_filter]
          refine ⟨fun a l c => ?_, fun a l c => (a l c.2.1).resolve_left c.2.2⟩
          by_cases n : l ∈ T.seen
          · exact .inl n
          · by_cases w : l ∈ μ.sets.map (·.1) ++ μ.undef
            · exact .inr (a l ⟨w, c, n⟩)
            · exact .inr (.inl (z l w))
        simp only [Option.bind_some, this, decide_eq_true_eq]

/-- Memory beyond the array is zero. -/
structure Held where
  reg : Array W
  mem : ByteArray
  rip : W
def Held.state (x : Held) : State := ⟨(x.reg.getD · 0), fun a => (x.mem.get! a.toNat).toBitVec, x.rip⟩
def hold (n : Nat) (s : State) : Held :=
  ⟨.ofFn (n := Loc.count) (s.reg ·), n.fold (fun a _ m => m.push ⟨s.mem (.ofNat 64 a)⟩) (.emptyWithCapacity n), s.rip⟩
/-- The image, which is not written, from its first byte on. -/
def table (c : Call) (s : State) : Array (Option Known) := (Array.range c.I.bytes.length).map fun k => known c.T s.mem (.ofNat 64 (c.P.code + k))
/-- What an instruction changes: the address, registers, and the bytes of its store. -/
@[noinline] def changes (writes : List Loc) (l : List Nat) (t : State) : W × List (Loc × W) × List (Nat × UInt8) :=
  (t.rip, writes.map fun r => (r, t.reg r), match l with
    | _ :: a :: n :: 1 :: _ => (List.range n).map fun j => (a + j, ⟨t.mem (.ofNat 64 (a + j))⟩)
    | _ => [])
/-- Call.move. Instructions in the table go by step, all else by the text of Call.move. -/
def move (c : Call) (R : Rights) (code : Array (Option Known)) (O : Oracle) (x : Held) : Option (Events × Held) := do
  let ip := x.rip.toNat
  let s := x.state
  let (e, t, writes) ← match if c.P.code ≤ ip ∧ ¬ (c.ideal ∧ (c.I.hooks.lookup (ip - c.P.code)).isSome) then code.getD (ip - c.P.code) none else none with
    | some k => (step c.T R (c.P.code, code.size) (c.junk s).reg s k).map fun (l, t) => ([Ev.leak l], t, k.writes)
    | none => (c.move O s).map fun (e, t) => (e, t, .range Loc.count)
  let [.leak l] := e | pure (e, hold x.mem.size t)
  let (rip, r, m) := changes writes l t
  let ⟨reg, mem, _⟩ := x
  pure (e, ⟨r.foldl (fun a p => a.setIfInBounds p.1 p.2) reg, m.foldl (fun a p => a.set! p.1 p.2) mem, rip⟩)

end MlDsa.Processor.Fast
