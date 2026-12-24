import Gyre.Engine.Proof.After
import Gyre.Engine.Proof.Change
import Common.Tools.Prog
/-! # A release, in closed form -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {σ : Type}

abbrev HookFn (p : Setup) (σ : Type) := State p → Sid p → Party p → View p → Note → List Fq → σ → List Fq × σ
/-- The state after a release of y by member x of the batch, at a node of the given kind. -/
def State.released (s : State p) (n : ℕ) (x : Proc p) (sid : Sid p) (kind : ℕ) (locked : Bool) (k : ℕ) (y : List Fq) : State p :=
  let s' := if kind = 4 then s.next n x .told else s
  (if locked then s'.mark sid x.view k else s').say x.party sid (.shares x.view y)
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def releaseOut (F : HookFn p σ) (ω : Coins p) (n : ℕ) (s : State p) (z : σ) : List Fq × State p × σ :=
  match s.procs[n]? with
  | none => ([], s, z)
  | some x => match x.members with
    | none => ([], s, z)
    | some M =>
      let c := node Γ H E ω s (x.task, M) x.party x.view
      if x.halted = false ∧ (c.1.front.1 = 3 ∨ c.1.front.1 = 4) then
        let y := if c.2 then F s (x.task, M) x.party x.view c.1.front.2.2 c.1.front.2.1 z else (c.1.front.2.1, z)
        (y.1, s.released n x (x.task, M) c.1.front.1 c.2 c.1.front.2.2.length y.1, y.2)
      else ([], s, z)
theorem answer_release {hook : Hook p Empty (fun _ => Unit) σ} {F : HookFn p σ}
    (hF : ∀ s sid j V note v z, hook s sid j V note v z = pure (F s sid j V note v z)) (ω : Coins p) (n s z) :
    answer Γ H E hook ω (.release n) (s, z) = pure (releaseOut Γ H E F ω n s z) := by
  unfold answer releaseOut
  dsimp only [Move.proc]
  generalize s.procs[n]? = o
  rcases o with _ | ⟨j, tk, ms, V, hl, ow⟩
  · rfl
  rcases ms with _ | M
  · rfl
  dsimp only
  rw [Option.elim_some]
  unfold step
  dsimp only
  generalize node Γ H E ω s (tk, M) j V = y
  obtain ⟨c, locked⟩ := y
  cases hl
  · cases c <;> cases locked <;> simp [Plan.front, hF, State.released, State.mark, State.say, State.next]
  · simp

variable {Γ} (G : Γ.Good)
/-- The openings that the calls from number a on give. -/
def opensFrom (k : KeyDraw) (δ : ℕ → G.Draw) (a : ℕ) (note : Note) : List (List (List Fq)) :=
  note.mapIdx fun i x => opensOf G H E k x (δ (a + i))
abbrev Side (p : Setup) := (Cache p × ℕ) × ℕ × List Bytes
/-- The cache, the counts and the log after a release in a batch that signs under the planted key. -/
def sideAfter (N : ℕ) (k : KeyDraw) (δ : ℕ → G.Draw) (sid : Sid p) (V : View p) (note : Note) (z : Side p) : Side p :=
  if note = [] ∨ (∃ o, (sid, V, o) ∈ z.1.1) ∨ N < z.1.2 + note.length then z
  else ((script Γ sid (opensFrom H E G k δ z.2.1 note) z.1.1 Γ.joint V, z.1.2 + note.length), z.2.1 + note.length,
    (note.map (·.2)).reverse ++ z.2.2)
def keyVec (k : KeyDraw) (V : View p) : List Fq :=
  if V.getLast? = some .echoed then
    List.ofFn fun i : Fin 16 => ((nth k.2.2 (2 * i)).val + 256 * (nth k.2.2 (2 * i + 1)).val : ℕ)
  else List.ofFn (image (E k.2.2) k.key)
def eagerFn (g N : ℕ) (k : KeyDraw) (δ : ℕ → G.Draw) (ω : Coins p) : HookFn p (Side p) := fun s sid j V note v z =>
  match sid.1 with
  | .keygen => (if (s.born ++ [sid.2])[g]? ≠ some sid.2 ∨ sid.2 ∈ s.born.take g then v
      else moved Γ H E ω s sid V j (keyVec E k V), z)
  | .sign name .. => if s.born[g]? ≠ some name.members then (v, z) else
      let z' := sideAfter H E G N k δ sid V note z
      (moved Γ H E ω s sid V j ((z'.1.1.find? fun y => y.1 = sid ∧ y.2.1 = V).elim [] (·.2.2)), z')
theorem serve_notes (k : KeyDraw) (δ : ℕ → G.Draw) (note : Note) (l : ℕ × List Bytes) :
    (note.mapM (call (R := fun _ : List Fq × Bytes => List (List Fq)))).serve
      (fun x (l : ℕ × List Bytes) => (pure (opensOf G H E k x (δ l.1), l.1 + 1, x.2 :: l.2) : Prog Empty (fun _ => Unit) _)) l =
      pure (opensFrom H E G k δ l.1 note, l.1 + note.length, (note.map (·.2)).reverse ++ l.2) := by
  induction note generalizing l with
  | nil => rfl
  | cons x note ih =>
    rw [List.mapM_cons, serve_seq]
    change Prog.bind (Prog.ret _) _ = _
    simp only [Prog.bind, serve_seq, ih]
    change Prog.ret _ = Prog.ret _
    simp [opensFrom, List.mapIdx_cons, Nat.add_assoc, Nat.add_comm 1]
theorem eager_eq (g N : ℕ) (k : KeyDraw) (δ : ℕ → G.Draw) (ω : Coins p) (s sid j V note v z) :
    eager G H E g N k δ ω s sid j V note v z = pure (eagerFn H E G g N k δ ω s sid j V note v z) := by
  unfold eager planted eagerFn
  rcases sid with ⟨_ | ⟨name, w, B⟩, M⟩
  · rfl
  · dsimp only
    split
    · rfl
    · unfold sideAfter
      split
      · rfl
      · rw [serve_seq, serve_map, serve_notes]; rfl
end Gyre.Engine
