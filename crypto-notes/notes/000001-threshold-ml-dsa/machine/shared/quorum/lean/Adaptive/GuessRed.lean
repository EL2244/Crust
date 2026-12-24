import Adaptive.Guess
import Moulin.TQDef
import Moulin.QRedDef
/-! The adversary of the static game for the family V. It runs the parties that are corrupt in V itself, on the code, until they are corrupted. -/
namespace Threshold.Moulin.Guess
open Skel hiding upd
open Skel.Q Classical
open E2E (Y upd)
noncomputable section

/-- A game around step: the command that reaches step, what is kept beside the world after it, and commands of step as its commands. -/
structure Face (Q σ C τ : Type) where
  cmd : C → Option (Cmd Q)
  inner : World σ → τ → C → Option (Cmd Q)
  later : World σ → τ → Nat → C → τ
  up : Cmd Q → C
variable {Q σ C τ F α : Type} (G : Face Q σ C τ) (m : Machine Q σ) (V : Num → Com)
def Face.st : St Q σ C τ := fun W s c => match G.inner s.1 s.2 c with
  | none => .ret (.seen [], s.1, G.later s.1 s.2 s.1.procs.length c)
  | some q => (step m W s.1 q).map fun r => (r.1, r.2, G.later s.1 s.2 r.2.procs.length c)
def plain : Face Q σ (Cmd Q) Unit := ⟨some, fun _ _ => some, fun _ _ _ _ => (), id⟩
def timed (K : Clock) : Face Q σ (Timed Q) Time := ⟨Timed.cmd, inner K, later K, .base⟩
def lift (up : Cmd Q → C) : Prog Q Y α → Prog C Ans α
  | .ret x => .ret x
  | .ask p k => .ask (up (.xof p)) fun a => match a with | .y y => lift up (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => lift up (k b)
def oct (b : Bytes) : Octets := b.map (Fin.ofNat 256)
def owner (v : World σ) : Cmd Q → Option Id | .make p | .claim p _ => some p | c => v.actor c
/-- Numbers of processes, without those of parties that are corrupt in V. -/
def shift (v : World σ) : Cmd Q → Cmd Q
  | .call h e inp msg => .call ((v.procs.take h).countP (Honest V ·.who)) e inp msg
  | .copy h kg => .copy ((v.procs.take h).countP (Honest V ·.who)) kg
  | c => c
def stub (p : Id) (e : Entry) (d : Num) (coins : Bytes) : Proc σ := ⟨p, ⟨e, d, [], [], coins⟩, [], [], m.blank 0 0⟩
def said : Ans → List (Ev Bytes) | .seen l => l | _ => []
def reply (a : Ans) : Bytes := ((replies (said a)).headD ([], [])).1
/-- The last values shown, and the replies that have a secret part: its length is shown just before. -/
def wrote (l : List (Ev σ)) : List Nat × List Bytes :=
  l.foldl (fun z => fun | .leak x => (x, z.2) | .reply o _ => (z.1, if z.1 = [0] then z.2 else z.2 ++ [o]) | _ => z) ([], [])
def filed (v : World σ) (a : Ans) (p : Id) : World σ := { v with files := (wrote (said a)).2.map (p, ·, []) ++ v.files }
/-- Keys, stored shares and processes after the answer a. -/
def seen (v : World σ) (a : Ans) : Cmd Q → World σ
  | .make p => if said a = [] then v else { v with ek := upd v.ek p (some (reply a)) }
  | .start p e d _ _ _ coins => if said a = [] then v else { filed v a p with procs := v.procs ++ [stub m p e d coins.nat] }
  | .call h .. => (v.procs[h]?.map fun P => filed v a P.who).getD v
  | .copy h kg => { v with procs := v.procs ++ v.procs[h]?.toList.filter fun P => decide (P.task.e = .keygen) == kg }
  | _ => v
/-- The command starts a process that names the committee of y. -/
def Due (W : Num → Com) (v : World σ) (y : Id) : Cmd Q → Prop
  | .start p e d _ _ x _ => (v.ek p).isSome ∧ (v.input W p e d x.nat).isSome ∧ (y.1 = p.1 ∨ y.1 = d)
  | _ => False
def claims (v : World σ) : List Id → Prog C Ans Unit
  | [] => .ret ()
  | x :: l => .ask (G.up (.claim x (oct ((v.ek x).getD [])))) fun _ => claims v l
/-- The state holds all keys; secrets, stored shares and processes of the own parties; names of stored shares and heads of processes of the others; and
the own parties whose keys wait for a claim. It stops if one of the others is corrupted. -/
def hold (y : State σ τ × List Id) : Adaptive C → Prog C Ans ((Ans ⊕ Loot σ) × State σ τ × List Id)
  | .corrupt p => let z := y.1
    if ¬ Corruptible z.1 p then .ret (.inl (.seen []), y) else if Honest V p then Prog.fail else
      .ret (.inr (z.2.1.loot p), (corruption z.1 p, z.2.1.shed p, z.2.2), y.2)
  | .base c => let z := y.1; let v := z.2.1; let q := G.inner v z.2.2 c
    if ¬ ((∀ p ∈ (G.cmd c).bind v.actor, Honest z.1 p) ∧ ∀ q ∈ G.cmd c, Vouched z.1 v q) then .ret (.inl (.seen []), y) else
    match ((G.cmd c).bind (owner v)).filter (¬ Honest V ·) with
    | some p => (lift G.up (G.st m z.1 z.2 c)).map fun r => (.inl r.1, (z.1, r.2), p :: y.2)
    | none => (claims G v (y.2.filter fun x => q.any (Due z.1 v x ·))).bind fun _ =>
      .ask (((G.cmd c).map fun q => G.up (shift V v q)).getD c) fun a => let v' := (q.map (seen m v a)).getD v
        .ret (.inl a, (z.1, v', G.later v z.2.2 v'.procs.length c), y.2.filter fun x => ¬ q.any (Due z.1 v x ·))
def held (t : τ) (W : Num → Com) (β : Sets) (A : Prog (Adaptive C) (Ans ⊕ Loot σ) F) : Prog C Ans F :=
  (A.via (hold G m (fixed W β)) ((W, start σ, t), [])).map (·.1)
def heldQ {R : Reg XQ Y} (t : τ) (W : Num → Com) (β : Sets) (A : QP R (Adaptive C) (Ans ⊕ Loot σ) F) : QP R C Ans F :=
  (A.via (hold G m (fixed W β)) (fun _ => []) ((W, start σ, t), [])).map (·.1)

variable (code : Entry → Lang.Proc) (room : E2E.Setup → E2E.Head → Nat → Nat → Prop)
/-- The reductions of the static theorems, on this adversary. -/
def reduce (W : Num → Com) (β : Sets) (A : Adv (Cmd XQ)) (n k r g : Nat) : Red :=
  Moulin.reduce code room (fixed W β) (held plain (codeMachine code) () W β A) n k r g
def reduceT (W : Num → Com) (K : Clock) (β : Sets) (A : Adv (Timed XQ)) (n k r g : Nat) : Red :=
  Moulin.reduceT code room (fixed W β) K (held (timed K) (codeMachine code) {} W β A) n k r g
def reduceQ (R : Reg XQ Y) (W : Num → Com) (β : Sets) (A : QAdv R (Cmd XQ)) (n k r g : Nat) : QRed :=
  Moulin.reduceQ code room R (fixed W β) (heldQ plain (codeMachine code) () W β A) n k r g
def reduceTQ (R : Reg XQ Y) (W : Num → Com) (K : Clock) (β : Sets) (A : QAdv R (Timed XQ)) (n k r g : Nat) : QRed :=
  Moulin.reduceTQ code room R (fixed W β) K (heldQ (timed K) (codeMachine code) {} W β A) n k r g
end
end Threshold.Moulin.Guess
