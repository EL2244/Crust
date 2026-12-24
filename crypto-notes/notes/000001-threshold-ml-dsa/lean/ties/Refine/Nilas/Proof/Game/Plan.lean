import Refine.Nilas.Statement
import Refine.Nilas.Proof.Game.Early
import Refine.Nilas.Proof.Bridge
import Common.Tools.Coupled
import Common.Tools.Same
/-! # The plan of the proof of Carried: what ties a state of the code's game to the reduction's notes and the model's state -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
variable {Y : Setting}

/-- A nonce that the party holds is noted, and holds the model's nonce of its number. -/
def HeldRel (O : Oracles) (m : Nilas.Run Bytes Y.P.b) (n : ℕ) : Option Held → Option Bool → Prop
  | none, t => t = none
  | some (.nonce x), t => t = some false ∧ ∃ o ∈ m.opened, ∃ e ∈ m.nonces n, HoldsNonce Y.P x o.kid (m.place o.S) e
  | some (.bound x), t => t = some true ∧ ∃ o ∈ m.opened, ∃ e ∈ m.nonces n, HoldsBound O Y.set Y.P x o.kid (m.place o.S) e
def StageRel (O : Oracles) (m : Nilas.Run Bytes Y.P.b) (t : NoteE) (vouch : Bytes) : Stage → Prop
  | .offer x => t.stage = 0 ∧ HoldsOffer O Y.set Y.P m.L x m
  | .opened x => t.stage = 1 ∧ HoldsOpened O Y.set Y.P m.L x m
  | .signer x => t.stage = 2 ∧ HoldsSigner O Y.set Y.P m.L x m ∧
      ∃ v ∈ Nilas.Run.vouch (P := Y.P) (I := Y.I) (aOf O) m, v.bytes = vouch
  | .gone => t.stage = 3
/-- The values of the share and of all nonces are values that fresh bytes can give. -/
def Ranged (m : Nilas.Run Bytes Y.P.b) : Prop := (m.s, m.op) ∈ Set.range Y.shareFrom ∧
  (∀ n, ∀ d ∈ (m.nonces n).map (fun e => (e.y, e.op)), d ∈ Set.range Y.nonceFrom) ∧ ∀ e ∈ m.spent, (e.y, e.op) ∈ Set.range Y.nonceFrom
/-- The run has the identity of its party, which the list holds at its place, and its draws are those that the notes give. -/
def Tied (ps : List Party) (r : Run) (t : NoteE) (m : Nilas.Run Bytes Y.P.b) : Prop :=
  (∃ x ∈ ps[r.p]?, x.id = some r.id) ∧ m.L.key m.i = some (bytes r.id.public.val) ∧ (r.share, r.nonces) = t.drawn m ∧
  Ranged m
def RunRel (O : Oracles) (ps : List Party) (r : Run) (t : NoteE) (m : Nilas.Run Bytes Y.P.b) : Prop :=
  t.p = r.p ∧ m.p = r.p ∧ GroupIs O r.grp Y.P m.L Y.set ∧ (RowFor r.grp.row Y.T ∧ Tied ps r t m) ∧ t.made = m.made ∧
  StageRel O m t r.vouch r.stage ∧ ∀ n, HeldRel O m n (r.held n) (t.held n)
def RunsRel (O : Oracles) (ps : List Party) : Option Run → Option NoteE → Option (Nilas.Run Bytes Y.P.b) → Prop
  | some r, some t, some m => RunRel O ps r t m
  | none, none, none => True
  | _, _, _ => False
/-- The keys of the model's game. -/
def keysOf (ps : List Party) : List (Bytes × Kept) := ps.map fun x => (x.key, x.kept)
structure Rel (O : Oracles) (ps : List Party) (s : State) (t : NotesE) (m : Nilas.State Y.P Y.I) : Prop where
  (sound : s.broke = false) (keys : m.keys = keysOf ps) (corrupt : s.corrupt = m.corrupt) (noted : t.corrupt = m.corrupt)
  (next : s.next = m.next) (counted : t.next = m.next) (log : s.log = m.log.map fun e => (e.1, e.2.1.bytes, e.2.2))
  (runs : ∀ ℓ, RunsRel O ps (s.runs ℓ) (t.runs ℓ) (m.runs ℓ)) (parties : s.parties = ps) (coins : s.coins = t.coins)

variable (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (ps : List Party) (keys : List (Bytes × Kept))
/-- Each identity has the set of the game and a seed other than the shared one, and it signs as the model's scheme does. -/
def Good : Prop := ∀ x ∈ ps, ∀ i ∈ x.id, i.set = Y.ids ∧ fix 32 (bytes i.public.val) ≠ a.1 ∧ ∀ m rnd,
  Common.fixed g (Nilas.onH Y.P Y.I (Y.K.sign (bytes i.secret.val) m rnd)) =
    PMF.pure ((C.O g a).sign Y.set (bytes i.secret.val) m rnd)
/-- The law of one move in the code's game. -/
def onCode (x : Move Y) (s : State) : PMF (x.Reply × State) := Common.fixed g (host C.X (C.O g a) x s)
/-- The law of the same move through the reduction and the model's game. -/
def onModel (x : Move Y) (u : NotesE × Nilas.State Y.P Y.I) : PMF (x.Reply × NotesE × Nilas.State Y.P Y.I) :=
  (Common.fixed g (((early x u.1).serve (Nilas.host Y.P Y.I a) u.2).via (Nilas.signing Y.P Y.I keys))).map
    fun v => (v.1.1, v.1.2, v.2)
/-- The move has the same reply on both sides, and keeps the relation. -/
def Follows (x : Move Y) : Prop := ∀ s t m, Rel (C.O g a) ps s t m →
  Coupled (fun u v => u.1 = v.1 ∧ Rel (C.O g a) ps u.2 v.2.1 v.2.2) 1 0 (onCode C g a x s) (onModel g a (keysOf ps) x (t, m))
/-- A win on the code is a win in the model. -/
def WinCarries : Prop := ∀ (o : Output) s t m, Rel (C.O g a) ps s t m → @wins Y (C.X (C.O g a)) o s →
  Common.fixed g (Nilas.wins Y.P Y.I a (o.read (C.mat a)) m) = PMF.pure True
/-- A whole run on the code is worth at most the run through the reduction, for values that the relation orders. -/
def Carries : Prop := ∀ (p : Prog (Move Y) Move.Reply Output) (φ : Output × State → ENNReal)
  (φ' : Output → Nilas.State Y.P Y.I → ENNReal), (∀ u, φ u ≤ 1) → (∀ o m, φ' o m ≤ 1) →
  (∀ o s t m, Rel (C.O g a) ps s t m → φ (o, s) ≤ φ' o m) →
  mean (Common.fixed g (p.serve (host C.X (C.O g a)) ⟨ps, [], fun _ => none, 0, [], false, []⟩)) φ ≤
    mean (Common.fixed g (((p.serve relay ⟨[], fun _ => none, 0, []⟩).serve (Nilas.host Y.P Y.I a)
      ⟨keysOf ps, [], fun _ => none, 0, []⟩).via (Nilas.signing Y.P Y.I (keysOf ps)))) fun v => φ' v.1.1 v.2
/-- On fresh bytes, the crate's draws have the laws of the row. -/
def DrawLaws : Prop := ∀ (O : Oracles) (w : params.Row) (row : ShortLived.Row), RowIs w row →
  (∀ seed lasting h i, (unif Fresh).map (fun D => shareDraw (drawing O seed D) w (List.ofFn seed) lasting h i) =
    row.share.bind fun s => (unif Seed).bind fun op => (unif Dig).map fun hedge => (s, op, hedge)) ∧
  ∀ seed hedge kid made, (unif Fresh).map (fun D => nonceDraw (drawing O seed D) w (List.ofFn seed) hedge kid made) =
    row.nonce.bind fun y => (unif Seed).map fun op => (y, op)

/-! ## The draws leave all other answers as they were -/
theorem drawing_g (O : Oracles) (seed : Dig) (D : Fresh) {l : Bytes} (h : l ≠ label "nilas/draw-share" ∧ l ≠ label "nilas/draw-nonce") :
    (drawing O seed D).g l = O.g l := by
  funext x; exact if_neg fun c => not_or.2 h c.1
theorem ans_drawing (O : Oracles) (seed : Dig) (D : Fresh) (set b : ℕ) : ans (drawing O seed D) set b = ans O set b := by
  funext x
  cases x <;> rfl
theorem aOf_drawing (O : Oracles) (seed : Dig) (D : Fresh) : aOf (drawing O seed D) = aOf O := by
  simp only [aOf]; rw [drawing_g O seed D (by decide)]; rfl
theorem value_ok {α : Type} {r : Result α} {x : α} (h : r = ok x) : value r = some x := by
  have e : ∃ a, r = ok a := ⟨x, h⟩
  simp only [value, dif_pos e]
  exact congrArg some (by simpa using (h.symm.trans e.choose_spec).symm)
end Refine.Nilas.Code
