import Moulin.Clock
import Moulin.RedDef
import Model.SC.Final
/-! The reduction for the game with a clock. It keeps the time itself, hands ticks on and skips the calls of expired processes. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO E2E.Fig Fields MM Spec Classical
noncomputable section

def stamp (C : Clock) (now : Nat) (seed : Octets) : Octets := seed ++ (List.range 8).map fun i => Fin.ofNat 256 (now / C.per / 256 ^ i)
section
variable {Q σ : Type} (C : Clock) (w : World σ) (t : Time)
/-- The command that reaches the game. -/
def inner : Timed Q → Option (Cmd Q)
  | .tick _ => none
  | .base (.start p e other a b inp seed) => some (.start p e other a b inp (stamp C t.now seed))
  | .base (.call h e inp msg) => match w.procs[h]?, t.procs[h]? with
    | some _, some x => if x.1 + C.life ≤ t.now then none else some (.call h e inp msg)
    | _, _ => none
  | .base c => some c
/-- The time after it, when there are n processes. -/
def later (n : Nat) : Timed Q → Time
  | .tick d => if t.now + d < 2 ^ 64 then { t with now := t.now + d } else t
  | .base (.start p _ _ _ _ _ seed) => let again := w.procs.any fun P => P.who = p ∧ P.task.coins = (stamp C t.now seed).nat
    if n = w.procs.length then t else { t with procs := t.procs ++ [(t.now, again)], acts := if again then (p, t.now) :: t.acts else t.acts }
  | .base (.call h ..) => match w.procs[h]?, t.procs[h]? with
    | some P, some x => if x.1 + C.life ≤ t.now then t else if x.2 then { t with acts := (P.who, t.now) :: t.acts } else t
    | _, _ => t
  | .base (.copy h _) => if n = w.procs.length then t else { t with procs := t.procs ++ [((t.procs.getD h (0, true)).1, true)] }
  | .base _ => t
end
/-- Commands of the model, below its clock. -/
def below {α : Type} : RC α → Prog (CCmd K) (RAns K) α
  | .ret x => .ret x
  | .ask q k => .ask (.base q) fun a => below (k a)
  | .coin d k => .coin d fun b => below (k b)
def Clock.model (C : Clock) : RO.Clock := ⟨C.per, C.life⟩
/-- The test at the end: the windows are calm, or each session is borne. -/
def either (C : RO.Clock) (U : Setup) (E : Env) (o : (Key × Bytes × Bytes) × CSt) (s : RWorld K) : BP K Bool :=
  if (∀ d, Dated.holds .act C (U.com d) d o.2) ∨ Borne U s then rforged (RSigned U) E o.1 s else .ret false

variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (C : Clock)
def redT (E : Env) (pad : Orc.Pad) (s : Shadow × Time) (c : Timed XQ) : Prog (CCmd K) (RAns K) (Threshold.Ans × Shadow × Time) :=
  match inner C s.1.w s.2 c with
  | none => let t := later C s.1.w s.2 s.1.w.procs.length c; .ask (.tick (t.now - s.2.now)) fun _ => .ret (.seen [], s.1, t)
  | some q => (below (red code room W U E pad s.1 q)).map fun r => (r.1, r.2, later C s.1.w s.2 r.2.w.procs.length c)
def advT (A : Prog (Timed XQ) Threshold.Ans Forgery) : CAdv K (Key × Bytes × Bytes) := fun E =>
  .coin Orc.padLaw fun pad => (A.via (redT code room W U C E pad) (.init, {})).map fun r => forgery r.1 r.2.1
/-- As reduce, from the adversary advT behind the clock of the model. -/
def reduceT (W : Num → Com) (C : Clock) (A : Prog (Timed XQ) Threshold.Ans Forgery) (n k r g : Nat) : Red :=
  let U := setupOf W; let cap := Lim.cap ⟨n, k, r, g⟩; let B := advT code room W U C A
  let F := forger (wide U cap) cap a1025 false (simP K codec U cap n k r false (clocked C.model B)) (forged (Signed (wide U cap)))
  ⟨distOf F, solveOf F, kemProg codec (rprog U cap n false (fun _ => True) (timed C.model B) (either C.model U))⟩
end
end Threshold.Moulin
