import Frm.AdDef
import Frm.RunCall
namespace Frm.Ad
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Run
variable {Pt Pb In Sl X O HX HY A C α : Type}

structure TS (Pt Pb In : Type) where
  appr : List (Appr Pt In) := []
  c : List Pt := []
  pc : Nat → Option Pb := fun _ => none
  held : List (Pt × Nat) := []
abbrev QA (Pt In Sl HX A : Type) := (SH Pt In HX ⊕ Pt) ⊕ (IA Pt In Sl HX A ⊕ Unit)
abbrev AA (Pt Pb In O HY C : Type) := (SB Pb HY ⊕ Unit) ⊕ (IC Pt Pb In O HY C ⊕ List Pt)
abbrev WP (Pt Pb In Sl O HX HY A C α : Type) := Prog (SH Pt In HX ⊕ IA Pt In Sl HX A) (SB Pb HY ⊕ IC Pt Pb In O HY C) α
def lf : SB Pb HY ⊕ IC Pt Pb In O HY C → AA Pt Pb In O HY C | .inl b => .inl (.inl b) | .inr c => .inr (.inl c)
def pass (q : SH Pt In HX ⊕ IA Pt In Sl HX A) (k : SB Pb HY ⊕ IC Pt Pb In O HY C → TS Pt Pb In) :
    WP Pt Pb In Sl O HX HY A C (AA Pt Pb In O HY C × TS Pt Pb In) := .ask q fun a => .ret (lf a, k a)
noncomputable def upc (pc : Nat → Option Pb) (g : Nat) : Option Pb → Nat → Option Pb | some p => put pc g (some p) | none => pc
def pubsP (pc : Nat → Option Pb) : List Nat → Option (List Pb)
  | [] => some []
  | g :: l => (pc g).bind fun x => (pubsP pc l).map (x :: ·)
def approveAll (m : In) : List Pt → WP Pt Pb In Sl O HX HY A C Unit
  | [] => .ret ()
  | i :: l => .ask (.inl (.approve (i, m, none))) fun _ => approveAll m l
variable (Γ : Prg Pt Pb In Sl X O HX HY) (ok fit : List Pt → Prop)
def TS.Ready (t : TS Pt Pb In) (a : Sl) (m : In) : Prop :=
  ∃ p W, pubsP t.pc (Γ.G a) = some p ∧ Γ.W a p = some W ∧ (pol ok t.c).Signed Γ.once t.appr m ∧
    ∃ i, mem t.c i = false ∧ ∀ g ∈ Γ.G a, (i, g) ∈ t.held
/-- Approvals of corrupted parties are dropped, and before a one-time slot is bound the corrupted parties approve its input. -/
noncomputable def still (t : TS Pt Pb In) : QA Pt In Sl HX A → WP Pt Pb In Sl O HX HY A C (AA Pt Pb In O HY C × TS Pt Pb In)
  | .inl (.inl (.approve x)) => if x.1 ∈ t.c then .ret (.inl (.inl .unit), { t with appr := x :: t.appr })
      else pass (.inl (.approve x)) fun _ => { t with appr := x :: t.appr }
  | .inl (.inl (.key i)) => pass (.inl (.key i)) fun a => match a with | .inl (.key o) => { t with pc := upc t.pc 0 o } | _ => t
  | .inl (.inl (.hash x)) => pass (.inl (.hash x)) fun _ => t
  | .inl (.inr i) => if fit (i :: t.c) then .ret (.inl (.inr ()), { t with c := i :: t.c }) else Prog.fail
  | .inr (.inl (.inl .appr)) => .ret (.inr (.inl (.inl (.appr t.appr))), t)
  | .inr (.inl (.inl (.hold i g))) => pass (.inr (.inl (.hold i g))) fun a => match a with
      | .inr (.inl (.pub o)) => { t with pc := upc t.pc g o, held := if o.isSome then (i, g) :: t.held else t.held }
      | _ => t
  | .inr (.inl (.inl (.bind a m))) => if t.Ready Γ ok a m then
      (approveAll m (if Γ.once then t.c else [])).bind fun _ => pass (.inr (.inl (.bind a m))) fun _ => t
      else .ret (.inr (.inl (.inl (.bit false))), t)
  | .inr (.inl (.inl (.opn a m))) => pass (.inr (.inl (.opn a m))) fun _ => t
  | .inr (.inl (.inr q)) => pass (.inr (.inr q)) fun _ => t
  | .inr (.inr _) => .ret (.inr (.inr t.c), t)
/-- **The adversary against the ideal execution with no corrupt party.** -/
noncomputable def toStill (T : Prog (QA Pt In Sl HX A) (AA Pt Pb In O HY C) α) : WP Pt Pb In Sl O HX HY A C α :=
  (T.via (still Γ ok fit) {}).map Prod.fst

variable (x0 : X) (uY : List HY) (S : Src Pt Pb X A C)
abbrev ZT (S : Src Pt Pb X A C) (HX HY : Type) := S.σ × Table HX HY
noncomputable def xH (c : List Pt) (e : ESt Pt Pb In Sl X O) (q : SH Pt In HX) :
    Prog ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) (SB Pb HY × ESt Pt Pb In Sl X O) := (exec Γ (pol ok c) x0).hon e q
noncomputable def xN (c : List Pt) (e : ESt Pt Pb In Sl X O) (q : EA Pt In Sl) :
    Prog ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) (EC Pt Pb In O × ESt Pt Pb In Sl X O) := (exec Γ (pol ok c) x0).net e q
noncomputable def zA : Step (ZT S HX HY) (A ⊕ HX) (C ⊕ HY) := (S.par (oracle uY)).adv
noncomputable def sA : Step (List Pt × (ESt Pt Pb In Sl X O × ZT S HX HY)) (QA Pt In Sl HX A) (AA Pt Pb In O HY C) :=
  (idealA Γ ok fit x0 uY S).sys.step
noncomputable def sB : Step (ESt Pt Pb In Sl X O × ZT S HX HY) (SH Pt In HX ⊕ IA Pt In Sl HX A) (SB Pb HY ⊕ IC Pt Pb In O HY C) :=
  (ideal Γ (pol ok []) x0 uY S).sys.step
theorem sA_hon (c e z q G) : (sA Γ ok fit x0 uY S (c, (e, z)) (.inl (.inl q))).E G =
    ((xH Γ ok x0 c e q).run (parH uY S) z).E fun r => G (.inl (.inl r.1.1), (c, (r.1.2, r.2))) := by
  show (((wrap (xH Γ ok x0 c) (parH uY S) (e, z) q).map fun r => ((.inl r.1 : _ ⊕ Unit), (c, r.2))).map
    fun r => ((.inl r.1 : AA Pt Pb In O HY C), r.2)).E G = _
  simp only [E_map, E_wrap]
theorem sA_net (c e z q G) : (sA Γ ok fit x0 uY S (c, (e, z)) (.inr (.inl (.inl q)))).E G =
    ((xN Γ ok x0 c e q).run (parH uY S) z).E fun r => G (.inr (.inl (.inl r.1.1)), (c, (r.1.2, r.2))) := by
  show ((((wrap (xN Γ ok x0 c) (parH uY S) (e, z) q).map fun r => ((.inl r.1 : IC Pt Pb In O HY C), r.2)).map
    fun r => ((.inl r.1 : _ ⊕ List Pt), (c, r.2))).map fun r => ((.inr r.1 : AA Pt Pb In O HY C), r.2)).E G = _
  simp only [E_map, E_wrap]
theorem sA_low (c e z q G) : (sA Γ ok fit x0 uY S (c, (e, z)) (.inr (.inl (.inr q)))).E G =
    (zA uY S z q).E fun r => G (.inr (.inl (.inr r.1)), (c, (e, r.2))) := by
  show ((((zA uY S z q).map fun r => ((.inr r.1 : IC Pt Pb In O HY C), (e, r.2))).map
    fun r => ((.inl r.1 : _ ⊕ List Pt), (c, r.2))).map fun r => ((.inr r.1 : AA Pt Pb In O HY C), r.2)).E G = _
  simp only [E_map]
theorem sA_fall (c s i G) : (sA Γ ok fit x0 uY S (c, s) (.inl (.inr i))).E G =
    if fit (i :: c) then G (.inl (.inr ()), (i :: c, s)) else 0 := by
  refine (E_map _ _ _).trans ?_
  show (if fit (i :: c) then Dist.pure ((.inr () : SB Pb HY ⊕ Unit), (i :: c, s)) else .zero).E _ = _
  split
  · exact E_pure _ _
  · exact E_zero_dist _
theorem sA_who (c s u G) : (sA Γ ok fit x0 uY S (c, s) (.inr (.inr u))).E G = G (.inr (.inr c), (c, s)) :=
  (E_map _ _ _).trans (E_pure _ _)
theorem sB_hon (e z q G) : (sB Γ ok x0 uY S (e, z) (.inl q)).E G =
    ((xH Γ ok x0 [] e q).run (parH uY S) z).E fun r => G (.inl r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap (xH Γ ok x0 []) (parH uY S) e z q _)
theorem sB_net (e z q G) : (sB Γ ok x0 uY S (e, z) (.inr (.inl q))).E G =
    ((xN Γ ok x0 [] e q).run (parH uY S) z).E fun r => G (.inr (.inl r.1.1), (r.1.2, r.2)) := by
  show (((wrap (xN Γ ok x0 []) (parH uY S) (e, z) q).map fun r => ((.inl r.1 : IC Pt Pb In O HY C), r.2)).map
    fun r => ((.inr r.1 : SB Pb HY ⊕ _), r.2)).E G = _
  simp only [E_map, E_wrap]
theorem sB_low (e z q G) : (sB Γ ok x0 uY S (e, z) (.inr (.inr q))).E G =
    (zA uY S z q).E fun r => G (.inr (.inr r.1), (e, r.2)) := by
  show (((zA uY S z q).map fun r => ((.inr r.1 : IC Pt Pb In O HY C), (e, r.2))).map
    fun r => ((.inr r.1 : SB Pb HY ⊕ _), r.2)).E G = _
  simp only [E_map]
theorem E_rd (c : Cache Pb X) (i : Pt) (g : Nat) (z : ZT S HX HY) (G) :
    ((inL (read1 c i g) : Prog _ (Option (Pb × X) ⊕ HY) _).run (parH uY S) z).E G =
      (S.hon z.1 (i, g)).E fun r => G (rd c g r.1, (r.2, z.2)) :=
  (E_inL (st := parH uY S) (s1 := S.hon) (fun σ => (σ, z.2)) (fun s q G => par_l uY S z.2 s q G) _ z.1 G).trans (E_read1 _ _ _ _ _ _)
theorem E_hp' (p : Prog HX HY α) (z : ZT S HX HY) (G) :
    ((inR p : Prog ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) α).run (parH uY S) z).E G =
      (p.run (lazy uY) z.2).E fun r => G (r.1, (z.1, r.2)) :=
  E_inR (st := parH uY S) (s1 := lazy uY) (fun τ => (z.1, τ)) (fun s q G => par_r uY S z.1 s q G) p z.2 G
theorem pc_rd (c : Cache Pb X) (g : Nat) (a : Option (Pb × X)) :
    (fun g' => ((rd c g a).2 g').map (·.1)) = upc (fun g' => (c g').map (·.1)) g (rd c g a).1 := by
  cases a with
  | none => rfl
  | some x =>
    have k := keep_some c g x
    funext g'
    cases h : c.keep g x g with
    | none => rw [h] at k; cases k
    | some y =>
      simp only [rd, h, Option.map_some, upc, put]
      split
      · next e => rw [e, h]; rfl
      · next e => unfold Cache.keep; split; rfl; rw [put_ne _ _ e]
theorem pubs_pc (c : Cache Pb X) : ∀ G, pubsP (fun g => (c g).map (·.1)) G = pubs c G
  | [] => rfl
  | g :: l => by simp only [pubsP, pubs, pubs_pc c l]; cases c g <;> rfl

end Frm.Ad
