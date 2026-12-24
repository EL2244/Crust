import Frm.SumDef
import Frm.LssMain
namespace Frm.Sum
open Skel Comp Classical Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

/-- A distribution on the module that a shift does not change. -/
structure Flat (K : Type) [CommRing K] [Mod K O] (d : Dist O) : Prop where
  mass : d.mass = 1
  shift : ∀ (y : O) (G : O → Rat), d.E (fun u => G (y + u)) = d.E G
def neg (K : Type) [CommRing K] [Mod K O] (a : O) : O := Mod.smul (-1 : K) a
def keys (l : List (Pt × O)) : List Pt := l.map (·.1)
/-- All other honest members of W have an opening share. -/
def Last (cor : Pt → Bool) (l : List (Pt × O)) (W : List Pt) (i : Pt) : Prop := ∀ j ∈ W, cor j = false → j ≠ i → j ∈ keys l
/-- **Ideal pads**: for each request, the pads of the honest members are uniform with sum zero. -/
noncomputable def pads (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (d : Dist O) : Res (Pt × GReq Pt L X O) O Empty Empty where
  σ := GReq Pt L X O → List (Pt × O)
  init := .pure fun _ => []
  hon s q := match lookup (s q.2) q.1 with
    | some p => .pure (p, s)
    | none => (if Last cor (s q.2) q.2.r.W q.1 then Dist.pure (neg K (msum K (s q.2) (·.2))) else d).map fun p =>
        (p, put s q.2 ((q.1, p) :: s q.2))
  adv _ q := q.elim

def allRows (S : Par Pt R K) (W : List Pt) : List (Pt × R) := W.flatMap fun j => (S.rows j).map (j, ·)
/-- Sums are not conditional, and the public coefficients co W recover the value from all rows of W. -/
def SumSets (S : Par Pt R K) (co : List Pt → Pt × R → K) (Q' : GReq Pt L X O → Prop) : Prop :=
  ∀ x, Q' x → x.gate = false ∧ x.r.W.Nodup ∧ ∃ c, (∀ j ∈ x.r.W, S.com j = c) ∧ S.Recovers c (allRows S x.r.W) (co x.r.W)
/-- The weighted piece of party i, from its entries e. -/
def piece (S : Par Pt R K) (co : List Pt → Pt × R → K) (W : List Pt) (i : Pt) (e : R → O) : O :=
  msum K (S.rows i) fun k => Mod.smul (co W (i, k)) (e k)

structure Mark (Pt L X O : Type) where
  asked : GReq Pt L X O → Bool := fun _ => false
  sent : GReq Pt L X O → Bool := fun _ => false
abbrev PH (Pt R L X O : Type) := LH Pt R L X O ⊕ (Pt × GReq Pt L X O)
abbrev PB (Pb R X O : Type) := LB Pb R X ⊕ O
abbrev PSt2 (Pt R Pb L X O : Type) := (Pt → St Pt R Pb L X O) × (Pt → Mark Pt L X O)
variable (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
noncomputable def sumH (s : PSt2 Pt R Pb L X O) : GH Pt L X O → Prog (PH Pt R L X O) (PB Pb R X O) (BB Pb O × PSt2 Pt R Pb L X O)
  | .inl q => (inL (paH S B s.1 q)).map fun r => (r.1, (r.2, s.2))
  | .inr (i, x) =>
    if B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ x.Ok B then (inL (inL (readAll i x.r.G (s.1 i).sh))).map fun y =>
      (.bit y.1, (put s.1 i { s.1 i with sh := y.2 },
        if y.1 then put s.2 i { s.2 i with asked := put (s.2 i).asked x true } else s.2))
    else .ret (.bit false, s)
/-- A delivered list, or the activation in which party i sends its piece under the pad, once. -/
noncomputable def sumN (s : PSt2 Pt R Pb L X O) :
    Dlv Pt R L X O ⊕ (Pt × GReq Pt L X O) → Prog (PH Pt R L X O) (PB Pb R X O) ((Bool ⊕ Option O) × PSt2 Pt R Pb L X O)
  | .inl q => (inL (paN S B s.1 q)).map fun r => (.inl r.1, (r.2, s.2))
  | .inr (i, x) => if (s.2 i).asked x = true ∧ (s.2 i).sent x = false then (inR (call (i, x))).map fun p =>
      (.inr (some (piece S co x.r.W i (S.ent i x.r ((s.1 i).sh.val fun _ => 0)) + p)),
       (s.1, put s.2 i { s.2 i with sent := put (s.2 i).sent x true }))
    else .ret (.inr none, s)
noncomputable def summers : Proto (GH Pt L X O) (BB Pb O) (Dlv Pt R L X O ⊕ (Pt × GReq Pt L X O)) (Bool ⊕ Option O)
    (PH Pt R L X O) (PB Pb R X O) := ⟨PSt2 Pt R Pb L X O, (fun _ => {}, fun _ => {}), sumH S B Q', sumN S co B⟩
abbrev GA (Pt R L X O A : Type) := (Dlv Pt R L X O ⊕ (Pt × GReq Pt L X O)) ⊕ ((A ⊕ Unit) ⊕ Empty)
abbrev GC (Pt R L X O C : Type) := (Bool ⊕ Option O) ⊕ ((C ⊕ List (Pt × Msg Pt R L X O)) ⊕ Empty)
/-- **The MPC layer** on a source of shares Y: tags, pads and the parties. -/
noncomputable def padEngine (d : Dist O) (Y : Src Pt Pb (R → X) A C) :
    Res (GH Pt L X O) (BB Pb O) (GA Pt R L X O A) (GC Pt R L X O C) :=
  (summers S co B Q').on ((Y.par (tags B.cor (Msg Pt R L X O))).par (pads K B.cor d))

abbrev JA (Pt L X O A : Type) := (BN Pt L X O ⊕ GN Pt L X O) ⊕ A
abbrev JC (Pt L X O C : Type) := (BD Pt L X O ⊕ GD Pt L X O) ⊕ C
/-- A program over F_open (box), run over F_sum (gbox). -/
def up {α : Type} : Prog (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) α → Prog (JA Pt L X O A) (JC Pt L X O C) α
  | .ret x => .ret x
  | .ask (.inl q) k => .ask (.inl (.inl q)) fun a => match a with | .inl (.inl b) => up (k (.inl b)) | _ => Prog.fail
  | .ask (.inr q) k => .ask (.inr q) fun a => match a with | .inr b => up (k (.inr b)) | _ => Prog.fail
  | .coin d k => .coin d fun b => up (k b)
/-- The pieces of the corrupt members, from the visible parts. -/
noncomputable def known (cor : Pt → Bool) (v : Vis X) (r : Req Pt L X O) : O :=
  msum K (r.W.filter cor) fun j => piece S co r.W j fun k => r.fn fun g => S.row (S.com j) 0 (v.at K (g, S.com j)) k
abbrev Msgs (Pt L X O : Type) := GReq Pt L X O → List (Pt × O)
def lift1 : Lss.EC Pt R L X O C → GC Pt R L X O C
  | .inl b => .inl (.inl b)
  | .inr y => .inr (.inl y)
noncomputable def padStep (cor : Pt → Bool) (d : Dist O) (A C : Type) (s : Vis X × Msgs Pt L X O) : GA Pt R L X O (DN Pt X ⊕ A) →
    Prog (JA Pt L X O A) (JC Pt L X O C) (GC Pt R L X O (Option (R → X) ⊕ C) × (Vis X × Msgs Pt L X O))
  | .inl (.inl q) => (up (step S cor A C s.1 (.inl q))).map fun r => (lift1 r.1, (r.2, s.2))
  | .inr (.inl q) => (up (step S cor A C s.1 (.inr q))).map fun r => (lift1 r.1, (r.2, s.2))
  | .inr (.inr e) => e.elim
  | .inl (.inr (i, x)) => .ask (.inl (.inr .log)) fun a => match a with
    | .inl (.inr (.log l)) =>
      if (i, x) ∈ l ∧ i ∉ keys (s.2 x) then
        (if Last cor (s.2 x) x.r.W i then (.ask (.inl (.inr (.look x))) fun b => match b with
            | .inl (.inr (.val (some v))) => .ret (v + neg K (known S co cor s.1 x.r) + neg K (msum K (s.2 x) (·.2)))
            | _ => Prog.fail : Prog (JA Pt L X O A) (JC Pt L X O C) O)
          else .coin d .ret).map fun y => (.inl (.inr (some y)), (s.1, put s.2 x ((i, y) :: s.2 x)))
      else .ret (.inl (.inr none), s)
    | _ => Prog.fail
noncomputable def padSim (cor : Pt → Bool) (d : Dist O) (A C : Type) :
    Simu (GA Pt R L X O (DN Pt X ⊕ A)) (GC Pt R L X O (Option (R → X) ⊕ C)) (JA Pt L X O A) (JC Pt L X O C) :=
  ⟨Vis X × Msgs Pt L X O, (fun _ => none, fun _ => []), padStep S co cor d A C⟩

end Frm.Sum
