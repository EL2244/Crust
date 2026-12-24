import Frm.AdSumEx
import Frm.AdMv
namespace Frm.Ad.Pad
open Skel Comp Classical Lean.Grind
open Frm.Ad.Sum (Par net last Done)
variable {Pt L N X O H B A C : Type} [IntModule N] [IntModule X] [IntModule O]

/-- A system with adaptive corruptions that holds a value, which no call changes, and lists who asked on which label. What it shows
may depend on the corrupt set. -/
structure Host (Pt L X H B A C : Type) extends Fam Pt H B A C where
  val : σ → X
  log : σ → List (Pt × L)
  keepH : ∀ c s q r, (hon c s q).Supp r → val r.2 = val s ∧ log s ⊆ log r.2
  keepA : ∀ c s q r, (adv c s q).Supp r → val r.2 = val s ∧ log s ⊆ log r.2
/-- One pad for each ordered pair. -/
abbrev Pads (Pt O : Type) := Pt → Pt → O

variable (P : Par Pt L N X O) (fit : List Pt → Prop) (D : Dist N) (ps : List (Pads Pt O)) (Z : Host Pt L X H B A C)
inductive EA (Pt L : Type) | log | msg (i : Pt) (l : L) | share (j : Pt) | pad (j k : Pt) (l : L)
inductive EC (Pt L X O : Type) | log (K : List (Pt × L)) | msg (o : Option O) | share (o : Option X) | pad (o : Option (O × O))
/-- The label whose pads a call shows or uses: a message that was sent, or a pad of a corrupted party. -/
noncomputable def label (c : List Pt) (K : List (Pt × L)) : EA Pt L → Option L
  | .msg i l => if (i, l) ∈ K then some l else none
  | .pad j _ l => if j ∈ c then some l else none
  | _ => none
/-- The pads of a label are drawn at their first use. -/
noncomputable def draw (τ : Table L (Pads Pt O)) : Option L → Dist (Pads Pt O × Table L (Pads Pt O))
  | some l => lazy ps τ l
  | none => .pure (fun _ _ => 0, τ)
/-- The answer from the shares sh, the pads p of the label, and a value y that party i adds to its message. -/
noncomputable def answer (c : List Pt) (K : List (Pt × L)) (sh : Pt → X) (p : Pads Pt O) (y : Pt → L → O) : EA Pt L → EC Pt L X O
  | .log => .log K
  | .msg i l => .msg (if (i, l) ∈ K then some (P.ψ l i (sh i) + net (P.W l) p i + y i l) else none)
  | .share j => .share (if j ∈ c then some (sh j) else none)
  | .pad j k _ => .pad (if j ∈ c then some (p j k, p k j) else none)
/-- **The MPC layer.** A dealer shares the value at the start. The adversary reads each message that was sent, and the share and all
pads of each corrupted party. -/
noncomputable def engine : Res (H ⊕ Pt) (B ⊕ Unit) ((EA Pt L ⊕ A) ⊕ Unit) ((EC Pt L X O ⊕ C) ⊕ List Pt) :=
  Fam.dyn { σ := (N × Table L (Pads Pt O)) × Z.σ
            init := Z.init.bind fun s => D.map fun ω => ((ω, []), s)
            hon := fun c s q => (Z.hon c s.2 q).map fun r => (r.1, (s.1, r.2))
            adv := fun c s q => match q with
              | .inl e => (draw ps s.1.2 (label c (Z.log s.2) e)).map fun p =>
                  (.inl (answer P c (Z.log s.2) (fun i => P.sh s.1.1 i + P.base i (Z.val s.2)) p.1 (fun _ _ => 0) e), ((s.1.1, p.2), s.2))
              | .inr a => (Z.adv c s.2 a).map fun r => (.inr r.1, (s.1, r.2)) } fit

/-- **Sums with adaptive corruptions.** The value on a label is revealed once all members that are not corrupted have asked. -/
noncomputable def sums : Res (H ⊕ Pt) (B ⊕ Unit) ((Sum.IA L ⊕ A) ⊕ Unit) ((Sum.IC Pt L O ⊕ C) ⊕ List Pt) :=
  Fam.dyn { σ := Z.σ
            init := Z.init
            hon := Z.hon
            adv := fun c s q => match q with
              | .inl .log => .pure (.inl (.log (Z.log s)), s)
              | .inl (.look l) => .pure (.inl (.val (if Done P c (Z.log s) l then some (P.φ l (Z.val s)) else none)), s)
              | .inr a => (Z.adv c s a).map fun r => (.inr r.1, r.2) } fit

/-- Coins of a sharing of 0, the pads drawn, what was added to them, and for each label the party whose message carries the value. -/
structure St (Pt L N O : Type) where
  ω : N
  τ : Table L (Pads Pt O) := []
  add : L → Pads Pt O
  car : L → Pt
/-- Move the value y on a label from the party that carried it to the one that carries it now. -/
noncomputable def St.move (t : St Pt L N O) (c : List Pt) (K : List (Pt × L)) (y : O) : Option L → St Pt L N O
  | some l => { t with add := put t.add l fun i j => t.add l i j + Sum.one (t.car l) (last P c K l) y i j, car := put t.car l (last P c K l) }
  | none => t
noncomputable def reply (t : St Pt L N O) (c : List Pt) (K : List (Pt × L)) (y : O) (e : EA Pt L) :
    Sum.IP Pt L O A C (((EC Pt L X O ⊕ C) ⊕ List Pt) × St Pt L N O) :=
  .coin (draw ps t.τ (label c K e)) fun p =>
    .ret (.inl (.inl (answer P c K (P.sh t.ω) (fun i j => p.1 i j + ((label c K e).map (t.add · i j)).getD 0)
      (fun i l => if i = last P c K l then y else 0) e)), { t with τ := p.2 })
/-- Read the corrupt set, the log and the value on the label of the call, and move this value. Other calls are passed on. -/
noncomputable def step (t : St Pt L N O) :
    (EA Pt L ⊕ A) ⊕ Unit → Sum.IP Pt L O A C (((EC Pt L X O ⊕ C) ⊕ List Pt) × St Pt L N O)
  | .inl (.inl e) => .ask (.inr ()) fun a => .ask (.inl (.inl .log)) fun b => match a, b with
    | .inr c, .inl (.inl (.log K)) => (Sum.peek (label c K e)).bind fun y =>
        reply P ps (t.move P c K (y.getD 0) (label c K e)) c K (y.getD 0) e
    | _, _ => Prog.fail
  | .inl (.inr a) => .ask (.inl (.inr a)) fun b => match b with | .inl (.inr y) => .ret (.inl (.inr y), t) | _ => Prog.fail
  | .inr _ => .ask (.inr ()) fun a => match a with | .inr c => .ret (.inr c, t) | _ => Prog.fail
/-- **The simulator** draws its own coins and pads, adds in O, and applies sh and ψ. It inverts no map. -/
noncomputable def sim (A C : Type) :=
  Mv.drawn (D.map fun ω => ({ ω := ω, add := fun _ _ _ => 0, car := last P [] [] } : St Pt L N O)) (step (A := A) (C := C) P ps)

end Frm.Ad.Pad
