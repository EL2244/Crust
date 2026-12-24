import Runs.Finite
import Lang.Erase
/-! A program that asks only what a call asks: it takes as many steps as the longest of the finitely many runs. -/
namespace MlDsa.Processor
open Skel Lang Classical

universe u in
/-- The events of at most n steps from s. -/
def Call.run (c : Call) {m : Type → Type u} [Monad m] (ask : XQ → m Chunk) : Nat → State → m (List Ev)
  | 0, _ => pure [.fault]
  | n + 1, s => do
    if s.rip.toNat = c.P.back then return c.last s
    let next ← match (c.P.shell.drop 1).idxOf? s.rip.toNat, c.I.hooks.lookup (s.rip.toNat - c.P.code) with
      | some k, _ => pure (c.out (k + 1) s)
      | none, some (d, k) => if c.ideal ∧ c.P.code ≤ s.rip.toNat then (c.hash ask d k s).run else pure (c.step s)
      | none, none => pure (c.step s)
    match next with
    | some (l, t) => pure (l ++ (← Call.run c ask n t))
    | none => pure [.fault]
def relId (O : Oracle) : MRel Orc Id where
  R x y := Gives O x y
  pure _ := rfl
  bind hx hf := Gives.bind hx (hf _)
theorem hash_gives (O : Oracle) (c : Call) (d k s) :
    Gives O (c.hash (fun q => (Prog.ask q .ret : Orc Chunk)) d k s).run (c.hash (m := Id) O d k s).run := by
  refine (relId O).opt.bind ((relId O).pure _) fun _ => (relId O).opt.bind ?_ fun _ => (relId O).opt.bind
    ((relId O).lift ((relId O).xof (ask := fun q => Prog.ask q .ret) (ask' := O) (fun _ => rfl) ..)) fun _ => (relId O).opt.bind ((relId O).pure _) fun _ => (relId O).opt.pure _
  unfold guard; split
  · exact (relId O).opt.pure _
  · exact (relId O).fail
theorem run_gives (O : Oracle) (c : Call) (n : Nat) : ∀ s,
    Gives O (c.run (fun q => (Prog.ask q .ret : Orc Chunk)) n s) (Id.run (c.run (m := Id) O n s)) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro s
    unfold Call.run
    split
    · rfl
    · have last : ∀ x : Option (Events × State), (relId O).R
          (match x with | some (l, t) => do pure (l ++ (← c.run (fun q => (Prog.ask q .ret : Orc Chunk)) n t)) | none => pure [.fault])
          (match x with | some (l, t) => do pure (l ++ (← c.run (m := Id) O n t)) | none => pure [.fault]) := fun x => by
        match x with
        | some (l, t) => exact (relId O).bind (ih t) fun _ => (relId O).pure _
        | none => rfl
      split
      · exact (relId O).bind ((relId O).pure _) last
      · split
        · exact (relId O).bind (hash_gives O c ..) last
        · exact (relId O).bind ((relId O).pure _) last
      · exact (relId O).bind ((relId O).pure _) last

variable {c : Call} {O O' : Oracle} {s : State} {l : Events}
theorem Call.run_move (n : Nat) : c.run (m := Id) O (n + 1) s =
    if s.rip.toNat = c.P.back then c.last s else match c.move O s with
      | some (l, t) => l ++ Id.run (c.run (m := Id) O n t)
      | none => [.fault] := by
  rw [Call.run]
  unfold Call.move
  split
  · rfl
  · generalize (c.P.shell.drop 1).idxOf? s.rip.toNat = x
    generalize c.I.hooks.lookup (s.rip.toNat - c.P.code) = y
    match x, y with
    | some k, _ => dsimp only; cases c.out (k + 1) s <;> rfl
    | none, none => dsimp only; cases c.step s <;> rfl
    | none, some (d, k) =>
      dsimp only
      split
      · generalize (c.hash (m := Id) O d k s).run = z; cases z <;> rfl
      · cases c.step s <;> rfl
theorem Call.Runs.steps (h : c.Runs O s l) : ∃ k, ∀ n, k ≤ n → Id.run (c.run (m := Id) O n s) = l := by
  induction h with
  | back a => exact ⟨1, fun | n + 1, _ => by unfold Id.run; rw [Call.run_move, if_pos a]⟩
  | stuck a b => exact ⟨1, fun | n + 1, _ => by unfold Id.run; rw [Call.run_move, if_neg a, b]⟩
  | step a b _ ih =>
    obtain ⟨k, ih⟩ := ih
    exact ⟨k + 1, fun | n + 1, h => by unfold Id.run; rw [Call.run_move, if_neg a, b]; exact congrArg _ (ih n (by omega))⟩
theorem run_same (h : ∀ q ∈ Finite.points c, O q = O' q) (n : Nat) : ∀ s, Id.run (c.run (m := Id) O n s) = Id.run (c.run (m := Id) O' n s) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro s
    unfold Id.run
    rw [Call.run_move, Call.run_move, Finite.next_same h]
    simp only [ih]
theorem bounded_on (n : Nat) : ∀ g : List Chunk → Nat, ∃ N, ∀ ys, ys.length = n → g ys ≤ N := by
  induction n with
  | zero => exact fun g => ⟨g [], fun | [], _ => Nat.le_refl _⟩
  | succ n ih =>
    intro g
    have f := fun y => ih fun ys => g (y :: ys)
    refine ⟨((FinSum.univ Chunk).map fun y => choose (f y)).sum, fun | y :: ys, h => ?_⟩
    exact Nat.le_trans (choose_spec (f y) ys (Nat.succ.inj h)) (Finite.le_sum (List.mem_map_of_mem (f := fun y => choose (f y)) (FinSum.mem_univ y)))
theorem enough (c : Call) (s : State) : ∃ N, ∀ O l, c.Runs O s l → Id.run (c.run (m := Id) O N s) = l := by
  let P (ys : List Chunk) (k : Nat) := ∀ l, c.Runs (Finite.table (Finite.points c) ys) s l →
    ∀ n, k ≤ n → Id.run (c.run (m := Id) (Finite.table (Finite.points c) ys) n s) = l
  have p : ∀ ys, ∃ k, P ys k := fun ys => by
    by_cases h : ∃ l, c.Runs (Finite.table (Finite.points c) ys) s l
    · obtain ⟨l, r⟩ := h
      exact r.steps.imp fun _ z _ r' => r.unique r' ▸ z
    · exact ⟨0, fun l r => absurd ⟨l, r⟩ h⟩
  obtain ⟨N, b⟩ := bounded_on (Finite.points c).length fun ys => choose (p ys)
  exact ⟨N, fun O l r => (run_same (Finite.table_map O _) N s).trans
    (choose_spec (p _) l (Finite.runs_same (Finite.table_map O _) r) N (b _ (List.length_map _)))⟩
noncomputable def Call.program (c : Call) (s : State) : Orc Events := c.run (Prog.ask · .ret) (choose (enough c s)) s
theorem Call.Runs.gives (h : c.Runs O s l) : Gives O (c.program s) l := choose_spec (enough c s) O l h ▸ run_gives O c _ s
/-- The calls of binaries as such programs. -/
noncomputable def programs {ι ε : Type} (B : ι → Binary ε) (code : ε → Proc) : Callee ι ε :=
  fun x e ins => (x.2.call (B x.1) code e ins).program (x.2.start e ins)
theorem programs_play {ι ε : Type} (B : ι → Binary ε) (code : ε → Proc) : Plays B code (programs B code) := fun _ _ _ _ _ r => r.gives
end MlDsa.Processor
