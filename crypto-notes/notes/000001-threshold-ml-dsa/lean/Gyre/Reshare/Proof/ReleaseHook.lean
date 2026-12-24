import Gyre.Reshare.Proof.Change
import Gyre.Reshare.Proof.CarryDefs
import Gyre.Engine.Proof.Release
/-! # A release, in closed form -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Header Event View Members Plan Statement Coins Suite Note Ext opensOf Twin opensFrom keyVec
  serve_notes chain consumed addCalls nodup_eraseDups)
variable {p : Setup} {σ : Type}

abbrev HookFn (p : Setup) (σ : Type) := State p → Sid p → Party p → View p → Note → List Fq → σ → List Fq × σ
/-- The state after a release of y by member x of the batch, at a node of the given kind. -/
def State.released (s : State p) (n : ℕ) (x : Proc p) (sid : Sid p) (kind : ℕ) (locked : Bool) (k : ℕ) (y : List Fq) : State p :=
  let s' := if kind = 4 then s.next n x .told else s
  (if locked then s'.mark sid x.view k else s').say x.party sid (.shares x.view y)
/-- The new committee of a resharing. -/
def Kind.new : Kind p → Option (Committee p) | .reshare _ c => some c | _ => none
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def releaseOut (F : HookFn p σ) (ω : Coins p) (n : ℕ) (s : State p) (z : σ) : List Fq × State p × σ :=
  match s.procs[n]? with
  | none => ([], s, z)
  | some x => match x.members with
    | none => ([], s, z)
    | some M =>
      let c := node Γ H E ω s (x.task, M) x.party x.view
      if x.halted = false ∧ (c.1.front.1 = 3 ∨ c.1.front.1 = 4) then
        match (if c.1.front.1 = 4 then x.task.kind.new else none) with
        | some new => ((p.C ∩ new.members).toList.flatMap (slice c.1.front.2.1), s.released n x (x.task, M) 4 true 0 [], z)
        | none =>
          let y := if c.2 then F s (x.task, M) x.party x.view c.1.front.2.2 c.1.front.2.1 z else (c.1.front.2.1, z)
          (y.1, s.released n x (x.task, M) c.1.front.1 c.2 c.1.front.2.2.length y.1, y.2)
      else ([], s, z)
theorem answer_release {hook : Hook p Empty (fun _ => Unit) σ} {F : HookFn p σ}
    (hF : ∀ s sid j V note v z, hook s sid j V note v z = pure (F s sid j V note v z)) (ω : Coins p) (n s z) :
    answer Γ H E hook ω (.release n) (s, z) = pure (releaseOut Γ H E F ω n s z) := by
  unfold answer releaseOut
  dsimp only [Move.proc]
  generalize s.procs[n]? = o
  rcases o with _ | ⟨j, ⟨kind, r⟩, ms, V, hl, ow⟩
  · rfl
  rcases ms with _ | M
  · rfl
  dsimp only
  rw [Option.elim_some]
  unfold step
  dsimp only
  generalize node Γ H E ω s (⟨kind, r⟩, M) j V = y
  obtain ⟨c, locked⟩ := y
  cases hl
  · cases c <;> cases locked <;> cases kind <;>
      simp [Plan.front, hF, State.released, State.mark, State.say, State.next, Kind.new]
  · simp

variable {Γ} (G : Γ.Good)
abbrev Side (p : Setup) := (Cache p × ℕ) × ℕ × List Bytes
/-- The cache, the counts and the log after a release in a batch that signs under the planted key. -/
def sideAfter (N : ℕ) (k : KeyDraw) (δ : ℕ → G.Draw) (sid : Sid p) (V : View p) (note : Note) (z : Side p) : Side p :=
  if note = [] ∨ (∃ o, (sid, V, o) ∈ z.1.1) ∨ N < z.1.2 + note.length then z
  else ((script Γ sid (opensFrom H E G k δ z.2.1 note) z.1.1 Γ.joint V, z.1.2 + note.length), z.2.1 + note.length,
    (note.map (·.2)).reverse ++ z.2.2)
def eagerFn (g N : ℕ) (k : KeyDraw) (δ : ℕ → G.Draw) (ω : Coins p) : HookFn p (Side p) := fun s sid j V note v z =>
  match sid.1.kind with
  | .keygen _ => (if (s.born ++ [sid])[g]? ≠ some sid ∨ sid ∈ s.born.take g then v
      else moved Γ H E ω s sid V j (keyVec E k V), z)
  | .reshare .. => (v, z)
  | .sign name .. => if s.born[g]? ≠ some name.root.sid ∨ ¬ name.Fit then (v, z) else
      let z' := sideAfter H E G N k δ sid V note z
      (moved Γ H E ω s sid V j ((z'.1.1.find? fun y => y.1 = sid ∧ y.2.1 = V).elim [] (·.2.2)), z')
theorem eager_eq (g N : ℕ) (k : KeyDraw) (δ : ℕ → G.Draw) (ω : Coins p) (s sid j V note v z) :
    eager Γ H E G g N k δ ω s sid j V note v z = pure (eagerFn H E G g N k δ ω s sid j V note v z) := by
  unfold eager planted eagerFn
  rcases sid with ⟨⟨c | ⟨name, w, B⟩ | ⟨old, new⟩, r⟩, M⟩
  · rfl
  · dsimp only
    split
    · rfl
    · unfold sideAfter
      split
      · rfl
      · rw [serve_seq, serve_map, serve_notes]; rfl
  · rfl
omit G in
/-- The entries that a set adds do not depend on the name of the batch. -/
theorem mem_script (sid : Sid p) (sid₀ : Engine.Sid p) (os : List (List (List Fq))) (k : ℕ) (V : View p) (z z₀ y) :
    (∃ e : View p × List Fq, (sid₀, e) ∈ Engine.script Γ sid₀ os z₀ k V ∧ y = (sid, e)) ∨ y ∈ z ↔
      y ∈ script Γ sid os z k V ∨ ∃ e : View p × List Fq, (sid₀, e) ∈ z₀ ∧ y = (sid, e) := by
  induction k generalizing V z z₀ with
  | zero =>
    unfold script Engine.script
    cases os.find? (Γ.joint < ·.length) with
    | none => simp only [Option.elim]; exact or_comm
    | some o =>
      simp only [Option.elim, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · rintro (⟨e, rfl | h, rfl⟩ | h)
        exacts [.inl (.inl rfl), .inr ⟨e, h, rfl⟩, .inl (.inr h)]
      · rintro ((rfl | h) | ⟨e, h, rfl⟩)
        exacts [.inl ⟨_, .inl rfl, rfl⟩, .inr h, .inl ⟨e, .inr h, rfl⟩]
  | succ k ih =>
    unfold script Engine.script
    dsimp only
    have := ih (V ++ [.shown (os.flatMap (·.getD (Γ.joint - (k + 1)) []))])
      ((sid, V, os.flatMap (·.getD (Γ.joint - (k + 1)) [])) :: z) ((sid₀, V, os.flatMap (·.getD (Γ.joint - (k + 1)) [])) :: z₀)
    simp only [List.mem_cons, Prod.mk.injEq, true_and] at this
    have mono : ∀ (k V z), y ∈ z → y ∈ script Γ sid os z k V := by
      intro k
      induction k with
      | zero => intro V z h; unfold script; cases os.find? (Γ.joint < ·.length) <;> simp [h]
      | succ k ih => intro V z h; unfold script; exact ih _ _ (List.mem_cons_of_mem _ h)
    have mono₀ : ∀ (k V z₀ e), (sid₀, e) ∈ z₀ → (sid₀, e) ∈ Engine.script Γ sid₀ os z₀ k V := by
      intro k
      induction k with
      | zero => intro V z e h; unfold Engine.script; cases os.find? (Γ.joint < ·.length) <;> simp [h]
      | succ k ih => intro V z e h; unfold Engine.script; exact ih _ _ _ (List.mem_cons_of_mem _ h)
    constructor
    · rintro (h | h)
      · rcases this.1 (.inl h) with h₁ | ⟨e, rfl | h₂, rfl⟩
        · exact .inl h₁
        · exact .inl (mono _ _ _ List.mem_cons_self)
        · exact .inr ⟨e, h₂, rfl⟩
      · exact .inl (mono _ _ _ (List.mem_cons_of_mem _ h))
    · rintro (h | ⟨e, h, rfl⟩)
      · rcases this.2 (.inl h) with h | rfl | h
        exacts [.inl h, .inl ⟨_, mono₀ _ _ _ _ List.mem_cons_self, rfl⟩, .inr h]
      · exact .inl ⟨e, mono₀ _ _ _ _ (List.mem_cons_of_mem _ h), rfl⟩
end Gyre.Reshare
