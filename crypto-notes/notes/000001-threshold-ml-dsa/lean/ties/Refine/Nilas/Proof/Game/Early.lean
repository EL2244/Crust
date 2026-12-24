import Refine.Nilas.Statement.Game
/-!
# The relay with eager draws

The reduction of `Statement/Game.lean` draws the bytes that a corruption shows when it happens. This relay draws instead, at each
Offer and Commit, a uniform permutation among those that keep the value of the bytes, and reads it at a corruption at the point
with the value that the model shows. It is a step of the proof.
-/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
variable {Y : Setting}

/-- A uniform permutation among those that keep the value of `f`. Read at one point with a value, it gives a uniform point
with that value. -/
def keeping {α β : Type} [Fintype α] (f : α → β) : PMF (Equiv.Perm α) :=
  PMF.uniformOfFinset (Finset.univ.filter fun π => ∀ x, f (π x) = f x) ⟨1, by simp⟩
/-- A seed and such a permutation, and the draw that they give for the value `v`. -/
abbrev LotE := Dig × Equiv.Perm Fresh
def LotE.drawn {β : Type} (c : LotE) (f : Fresh → β) (v : β) : Drawn := (c.1, c.2 (invFun f v))
/-- What the reduction notes of a run: the party, the stage (offer, opened, signer, gone as 0 to 3), the count of nonces,
which of them are held, unbound or bound, the lots of the draws, and the numbers of the nonces that the model has used up. -/
structure NoteE where (p stage made : ℕ) (held : ℕ → Option Bool) (share : LotE) (nonces : ℕ → Option LotE) (spent : List ℕ)
structure NotesE where (corrupt : List ℕ) (runs : ℕ → Option NoteE) (next : ℕ) (coins : List (ℕ × Coins))
/-- A signature of party `p` in the model: the reduction notes the coins and passes the rest on. -/
def NotesE.signed (t : NotesE) (p : ℕ) (v : Bytes) : Bytes × NotesE := (v.drop 32, { t with coins := (p, fix 32 v) :: t.coins })
/-- One move of the model's game. A reply is encoded, and the note of the run becomes `yes` or `no`. -/
def passE (ℓ : ℕ) (t : NotesE) {α : Type} (move : Below Y (Except Nilas.Abort α)) (enc : α → Bytes) (yes : NoteE)
    (no : Nilas.Abort → NoteE) : Below Y (Said × NotesE) := do
  match ← move with
  | .ok v => pure (some (.Ok (enc v)), { t with runs := update t.runs ℓ (some yes) })
  | .error e => pure (some (.Err (refusal e)), { t with runs := update t.runs ℓ (some (no e)) })
/-- A refusal with the new note of the run. It makes no move of the model's game. -/
def refuseE (ℓ : ℕ) (t : NotesE) (e : Abort) (no : NoteE) : Below Y (Said × NotesE) :=
  pure (some (.Err e), { t with runs := update t.runs ℓ (some no) })
def onNoteE (ℓ : ℕ) (t : NotesE) (fits : NoteE → Prop) (f : NoteE → Below Y (Said × NotesE)) : Below Y (Said × NotesE) :=
  match t.runs ℓ with
  | some r => if r.p ∉ t.corrupt ∧ fits r then f r else pure (none, t)
  | none => pure (none, t)
/-- The draws of a run, from the values that the model shows. -/
def NoteE.drawn (r : NoteE) (m : Nilas.Run Bytes Y.row.b) : Drawn × (ℕ → Option Drawn) :=
  (r.share.drawn Y.shareFrom (m.s, m.op), fun n => (r.nonces n).bind fun c =>
    ((m.nonces n).or ((r.spent.zip m.spent).lookup n)).map fun e => c.drawn Y.nonceFrom (e.y, e.op))
def early : (x : Move Y) → NotesE → Below Y (x.Reply × NotesE)
  | .point x, t => (·, t) <$> ask (.point x)
  | .offer p list i, t => if ListGood (bytes list.val) ∧ (listOf (bytes list.val)).2 = Y.set then do
      let seed ← sample (unif Dig); let π ← sample (keeping Y.shareFrom)
      match ← ask (.offer p (listOf (bytes list.val)).1 i.val) with
      | .ok v => pure (some (.Ok (List.ofFn v.1 ++ bodyBytes v.2)),
          { t with runs := update t.runs t.next (some ⟨p, 0, 0, fun _ => none, (seed, π), fun _ => none, []⟩),
                   next := t.next + 1 })
      | .error _ => pure (none, t)
    else pure (none, t)
  | .open ℓ request τ, t => onNoteE ℓ t (fun r => Short request ∧ r.stage = 0) fun r =>
    let gone := { r with stage := 3 }
    match termsOf (bytes request.val) with
    | none => refuseE ℓ t .Malformed gone
    | some (τ', e) => if τ' ≠ terms τ then refuseE ℓ t .Disagreement gone else
      match openOf Y.T ((bytes request.val).drop e) with
      | none => refuseE ℓ t .Malformed gone
      | some (S, ds, salt, sum) =>
        passE ℓ t (ask (.open ℓ S ds salt sum (terms τ))) List.ofFn { r with stage := 1 } fun _ => gone
  | .commit ℓ, t => onNoteE ℓ t (fun r => r.stage = 1 ∨ r.stage = 2) fun r => do
    let seed ← sample (unif Dig); let π ← sample (keeping Y.nonceFrom)
    passE ℓ t (ask (.commit ℓ)) (fun v => List.ofFn v.1 ++ padBytes v.2) { r with
      made := r.made + 1, held := update r.held r.made (some false), nonces := update r.nonces r.made (some (seed, π)) }
      fun _ => r
  | .finish ℓ request, t => onNoteE ℓ t (·.stage = 1) fun r => match openingsOf Y.T (bytes request.val) with
    | none => refuseE ℓ t .Malformed { r with stage := 3 }
    | some ops => do
      match ← ask (.finish ℓ ops) with
      | .ok v => pure (some (.Ok (t.signed r.p v).1),
          { (t.signed r.p v).2 with runs := update t.runs ℓ (some { r with stage := 2 }) })
      | .error e => refuseE ℓ t (refusal e) { r with stage := if e = .identity then 2 else 3 }
  | .reveal ℓ n request ctx M, t => onNoteE ℓ t (fun r => r.stage = 2 ∧ r.held n = some false) fun r =>
    let used := { r with held := update r.held n none }
    match revealOf Y.T Y.row.b (bytes request.val) with
    | none => refuseE ℓ t .Malformed used
    | some (salt, ds, sum, ctx', M') => if (ctx', M') ≠ (bytes ctx.val, bytes M.val) then refuseE ℓ t .Disagreement used else
      passE ℓ t (ask (.reveal ℓ n salt ds sum ctx' M')) List.ofFn { r with held := update r.held n (some true) } fun _ => used
  | .answer ℓ n request, t => onNoteE ℓ t (fun r => r.stage = 2 ∧ r.held n = some true) fun r =>
    let used := { r with held := update r.held n none }
    match openingsOf Y.T (bytes request.val) with
    | none => refuseE ℓ t .Malformed used
    | some ops => let spent := { used with spent := n :: r.spent }
      passE ℓ t (ask (.answer ℓ n ops)) (responseBytes Y.zBits) spent fun e => if e = .opening ∨ e = .budget then spent else used
  | .other p ctx M, t => do
    match ← ask (.other p (bytes ctx.val) (bytes M.val)) with
    | some v => pure (some (t.signed p v).1, (t.signed p v).2)
    | none => pure (none, t)
  | .corrupt p, t => do
    match ← ask (.corrupt p) with
    | some v => pure (some (v.1, coinsOf p t.coins, List.zipWith NoteE.drawn
        ((List.range t.next).filterMap fun ℓ => (t.runs ℓ).filter (·.p = p)) v.2), { t with corrupt := p :: t.corrupt })
    | none => pure (none, t)
/-- The reduction runs the adversary once, decodes its requests and encodes the replies. -/
def toEarly (mat : Rho × Mat → Rho → Mat) (A : Adversary Y) : Nilas.Adversary Y.P Y.I := fun i =>
  (fun r => r.1.read (mat i.1)) <$> (A i).serve early ⟨[], fun _ => none, 0, []⟩

end Refine.Nilas.Code
