import Refine.Seed.Statement.SessionTop
import Refine.Seed.Proof.SessionTop.RareRound
import Refine.Seed.Proof.Session

/-! # The cells that a call of the code's game names -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Joins Dealing File dom runOf countedCtx echoCtx)
open _root_.Seed.Session.Real (In Secrets joinList)

variable {Pr : Type} {st : setup.Setup} {G : Given Pr}

variable (st G) in
/-- The inputs of the game's digests and of the table of H(post; ·). -/
abbrev Cell := In (frame st G) Dig ⊕ (Dig × Fin 256 × Head)
/-- The draws with the digests h, and the table of h. -/
def zOf (z : Z st G) (h : Cell st G → Dig) : Z st G := { z with hash := fun i => h (.inl i) }
def tOf (h : Cell st G → Dig) : Posts := fun a => h (.inr a)
def valOf (z : Z st G) (T : Posts) : Cell st G → Dig := Sum.elim z.hash T
theorem valOf_of (z : Z st G) (h : Cell st G → Dig) : valOf (zOf z h) (tOf h) = h := funext fun a => by cases a <;> rfl

variable (vk : Pr ⊕ Party → Vk) (z : Z st G) (T : Posts)
def tabCell (c : Dig) (j : ℕ) (head : List ℕ) : Option (Cell st G) :=
  if h : head.length < 2 ^ 64 then some (.inr (c, .ofNat 256 j, ⟨⟨_, h⟩, toBlock _ head⟩)) else none
/-- The cell of H(post; ·) on a head, read in the state m. -/
def postCell (m : Member (model st) (τ st G)) (c : Dig) (j : ℕ) (head : List ℕ) : Option (Cell st G) :=
  ((postIn vk z m c j head).map .inl).or (tabCell c j head)
theorem tabled_eq (c j head) : tabled T c j head = ((tabCell c j head).map (valOf z T)).getD 0 := by
  unfold tabled tabCell; split <;> rfl
theorem post_eq (m c j head) :
    (reading vk z T m).post c j head = ((postCell vk z m c j head).map (valOf z T)).getD 0 := by
  show ((postIn vk z m c j head).map z.hash).getD (tabled T c j head) = _
  rw [postCell, tabled_eq z]
  cases postIn vk z m c j head <;> rfl
/-- A message as the game's body, read by π in the state m. -/
def readUp (m : Member (model st) (τ st G)) (π : Pr) (j : F) (s : Log.Message) : Option (Body (model st) (τ st G)) :=
  (bodyOf (reading vk z T m) st (proc G π 0) (down vk z m) j s).map fun y =>
    bodyUp vk z (dom (p := model st) () m.joins) j y.1

/-- What holds of each state of a member, whatever the digests. -/
structure Good (G : Given Pr) (m : Member (model st) (τ st G)) : Prop where
  within : Within (parties st) m
  valid : ∀ j, ∀ k ∈ m.joins j, G.base.kemValid (ofBlock k.1)
  joined : 2 ≤ number m.last → st.t.val ≤ (dom (p := model st) () m.joins).card
  dealt : 5 ≤ number m.last → st.t.val ≤ (dom (p := model st) () m.counted).card

variable [Fintype Pr] (x : Secrets (frame st G))
abbrev qz : Plan (model st) (τ st G) := _root_.Seed.Session.Real.plan (w := secured x) (z.to _)
abbrev ez (π : Pr) (J : Joins (F := F) (τ st G)) : Env (model st) (τ st G) :=
  _root_.Seed.Session.Real.env (w := secured x) (z.to _) π J
def marks : List (Cell st G) := [.inl (.part none), .inl (.part (some (none, some 0))), .inl (.part (some (none, none)))]
/-- The inputs of the digests that name the contexts of m. -/
def ctxCells (π : Pr) (m : Member (model st) (τ st G)) : List (Cell st G) :=
  let n := names (qz z x) (ez z x π m.joins) m
  [.inl (.run ((), m.joins)), .inl (.counted n.1 n.2.1), .inl (.echoed n.2.2.1 n.2.2.2.1)]
def partCells (y : F → Option (Part (model st) (τ st G))) : List (Cell st G) :=
  (parties st).filterMap fun j => (y j).map fun a => .inl (.part (some a))
/-- The parts that came, and those that answers open again. -/
def inCells (m : Member (model st) (τ st G)) (i : Inbox (model st) (τ st G)) : List (Cell st G) :=
  partCells (fun j => (i j).bind (·.2.1)) ++ (parties st).flatMap fun j => match i j with
    | some (.answer a, _) => partCells fun l => (a l).bind fun r => (m.joins l).map fun k =>
        (((kem G).encaps k.1 r.1).1, r.2)
    | _ => []
def headCells (m : Member (model st) (τ st G)) (c : Dig) (b : List ℕ) : List (Cell st G) :=
  ((Log.entriesFrom b 0).getD []).filterMap fun e => postCell vk z m c (e.sender % 256) (Log.within b e.head)
/-- The cells of a post: its parts, its context and its head. -/
def outCells (π : Pr) : Outcome st G → List (Cell st G)
  | .post m y => partCells y.2.2.1 ++ ctxCells z x π m ++
      (postCell vk z m (digestOf G y.1) (G.point π).val (headOf vk z T m π y)).toList
  | _ => []
variable {x} (g : Ghost x)
/-- The cells that a call names. -/
def cells : CCall st G → List (Cell st G)
  | .round π b => marks ++ ctxCells z x π (g.σ.mem π) ++ headCells vk z (g.σ.mem π) (contextAt z π g) (Rust.nats b.val) ++
      ((messages vk z T (g.σ.mem π) π (contextAt z π g) (Rust.nats b.val)).map fun ms =>
        inCells (g.σ.mem π) (inboxUp vk z T (g.σ.mem π) π ms)).getD [] ++
      outCells vk z T x π (outcome vk z T π g (Rust.nats b.val))
  | .fix t _ => (parties st).filterMap fun j => tabCell (dig st.sid) j.val ([10, 0] ++ Log.bytesOf (z.hash (.root t)))
  | .signPost _ c j head _ => (tabCell c j head).toList
  | _ => []
/-- The state without the final tables and the mark, which no answer reads. -/
def strip : Ghost x := { g with met := False, σ := { g.σ with fixed := [] } }
/-- One call of the machine's game. -/
def play (real : Bool) (sd : Pr ⊕ Party → Key) (c : CCall st G) : c.Reply × Ghost x :=
  (answer vk z T g real sd ((asked vk z T g c).map (signWith G sd)).join c, strip (moved vk z T g (fun _ _ => False) c))
/-- The call sets the mark. -/
def MetAt : CCall st G → Prop
  | .round π b => Meets vk z T π g (Rust.nats b.val)
  | .fix t _ => ∃ j ∈ (model st).committee (), ¬ _root_.Seed.Session.Real.Signed g.σ () j (.show (z.hash (.root t))) ∧
      (.inr ((model st).party () j), rootMsg (st := st) T (z.hash (.root t)) j.val) ∈ g.signed
  | _ => False
def Inv : Prop := ∀ π, Good G (g.σ.mem π)

end Refine.Seed.SessionTop.Proof.Cells
