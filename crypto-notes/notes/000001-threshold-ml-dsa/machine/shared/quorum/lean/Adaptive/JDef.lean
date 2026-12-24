import Adaptive.Stmt
import Moulin.RedDef
import Model.AX.Game
/-! The reduction under adaptive corruption: the static one, at the family of claimed parties, and a replay of the calls of a party that is corrupted. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO E2E.AX Fields MM Spec Classical
noncomputable section

abbrev RCA (α : Type) := Prog (RCmdA K) (RAnsA K) α
def upA {α : Type} : RC α → RCA α
  | .ret x => .ret x
  | .ask q k => .ask (.c q) fun a => match a with | .a y => upA (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => upA (k b)
/-- What a party has done; j counts its own processes. -/
inductive Act | start (c : Call) (a b : Nat) | call (j : Nat) (c : Call) | copy (j : Nat)
def redo {Q σ : Type} (m : Machine Q σ) (p : Id) (sec : Bytes) (v : World σ) : Act → Prog Q Y (World σ)
  | .start c a b => let x := if c.e = .batch ∨ c.e = .leave then ((v.files.find? (·.2.1.take 64 = c.inp.take 64)).map (·.2.2)).getD [] else []
      (v.run m ⟨p, c, [], [], m.blank a b⟩ c (sec ++ x) fun s _ => v.procs ++ [⟨p, c, [], [], s⟩]).map (·.2)
  | .call j c => match v.procs[j]? with
    | some P => (v.run m P c [] fun s _ => v.procs.set j { P with store := s }).map (·.2)
    | none => .ret v
  | .copy j => .ret { v with procs := v.procs ++ v.procs[j]?.toList }
def redoAll {Q σ : Type} (m : Machine Q σ) (p : Id) (sec : Bytes) : List Act → Prog Q Y (World σ)
  | [] => .ret (start σ)
  | a :: l => (redoAll m p sec l).bind fun v => redo m p sec v a
/-- The act of a command, from the public world before and after it. -/
def actOf {σ : Type} (w w' : World σ) (c : Cmd XQ) : Option (Id × Act) :=
  let own := fun h f => w.procs[h]?.map fun P : Proc σ => (P.who, f ((w.procs.take h).countP (·.who = P.who)))
  match c with
  | .start p _ _ a b .. => w'.procs[w.procs.length]?.map fun P => (p, .start P.task a b)
  | .call h e inp msg => if e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist] then
      own h (Act.call · ⟨e, 0, inp.nat, msg.nat, []⟩) else none
  | .copy h _ => if w'.procs.length = w.procs.length then none else own h .copy
  | _ => none
def actsOf (l : List (Id × Act)) (p : Id) : List Act := (l.filter (·.1 = p)).map (·.2)
/-- The current family, the family in which only parties without a made key are corrupt, the shadow, and the acts. -/
structure Shade where
  (W W0 : Num → Com)
  s : Shadow := .init
  acts : List (Id × Act) := []
def Shadow.shed (s : Shadow) (p : Id) : Shadow := { s with w := s.w.shed p }
def Size.lim (z : Size) : Lim := ⟨z.n, z.k, z.r, z.g⟩
def Size.cap (z : Size) : Caps := ⟨z.u, z.g, 8 * z.n⟩

variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (E : Env) (pad : Orc.Pad) (x : Shade)
def redC (c : Cmd XQ) : RCA (Threshold.Ans × Shade) :=
  (upA (red code room x.W0 (setupOf x.W0) E pad x.s c)).map fun r => (r.1, { x with s := r.2, acts := (actOf x.s.w r.2.w c).toList ++ x.acts })
/-- A second corrupt frees a key that no process has read. -/
def redF (p : Id) : RCA ((Threshold.Ans ⊕ Loot Lang.Store) × Shade) :=
  if Corruptible x.W p then .ask (.corrupt (party p)) fun a => match a with
    | .opened (some y) => let sec := secretOf y.2.1 y.2.2
      (upA (onto (askR E pad) (redoAll (codeMachine code) p sec (actsOf x.acts p)))).bind fun v =>
        let end' := fun V => .ret (.inr ⟨sec, v.files, v.procs.map (·.store)⟩, ⟨corruption x.W p, V, x.s.shed p, x.acts.filter (·.1 ≠ p)⟩)
        if ∀ P ∈ x.s.w.procs, P.who.1 ≠ p.1 ∧ P.task.other ≠ p.1 then .ask (.corrupt (party p)) fun _ => end' (corruption x.W0 p) else end' x.W0
    | .opened none => .ret (.inr ⟨[], [], []⟩, ⟨corruption x.W p, corruption x.W0 p, x.s.shed p, x.acts⟩)
    | _ => Prog.fail
  else .ret (.inl (.seen []), x)
def redA : Adaptive (Cmd XQ) → RCA ((Threshold.Ans ⊕ Loot Lang.Store) × Shade)
  | .base c => if ∀ p ∈ x.s.w.actor c, Honest x.W p then (redC code room E pad x c).map fun r => (.inl r.1, r.2) else .ret (.inl (.seen []), x)
  | .corrupt p => redF code E pad x p
/-- The play, and a last program f on its output. -/
def advLate (W : Num → Com) {α β : Type} (A : AdvA (Cmd XQ) α) (f : Env → Orc.Pad → α → Shade → RCA β) : RAdvA K β := fun E =>
  .coin Orc.padLaw fun pad => (A.via (redA code room E pad) { W := W, W0 := W }).bind fun r => f E pad r.1 r.2
/-- **The forger in the model.** -/
def advF (W : Num → Com) (A : AdvA (Cmd XQ) Forgery) : RAdvA K (Key × Bytes × Bytes) := advLate code room W A fun _ _ o x => .ret (forgery o x.s)
end
end Threshold.Moulin
