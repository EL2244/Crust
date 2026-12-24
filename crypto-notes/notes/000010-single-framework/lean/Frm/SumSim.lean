import Frm.RunSim
import Frm.SumDef
namespace Frm.Sum
open Skel Comp Classical
variable {Pt Pb In Sl X X₀ U O HX HY A C α : Type}

/-- Admissible maps read only the records that the request names. -/
def Reads (B : BoxPar Pt X O) : Prop := ∀ G φ, B.adm G φ → Rd G φ
/-- The computation can end with o. -/
inductive Yields : HP HX HY α → α → Prop
  | ret (a : α) : Yields (.ret a) a
  | ask {x k o} (y : HY) : Yields (k y) o → Yields (.ask x k) o
/-- The maps of the program read only the records of their slot. -/
def Local (Γ : Prg Pt Pb In Sl X O HX HY) : Prop := ∀ a p m vs φ, Yields (Γ.next a p m vs) (some φ) → Rd (Γ.G a) φ

abbrev TI (Pt In Sl O HX A : Type) := TA Pt In Sl O ⊕ (A ⊕ HX)
abbrev TP (Pt Pb In Sl O HX HY A C α : Type) := Prog (TI Pt In Sl O HX A) (IC Pt Pb In O HY C) α
abbrev GLog (Pt In Sl X O : Type) := List (Pt × GReq Pt (Lab Sl In) X O)
def hold (i : Pt) (g : Nat) : TP Pt Pb In Sl O HX HY A C (Option Pb) :=
  .ask (.inl (.hold i g)) fun a => match a with | .inl (.pub o) => .ret o | _ => Prog.fail
def holdAll (i : Pt) : List Nat → TP Pt Pb In Sl O HX HY A C Bool
  | [] => .ret true
  | g :: l => (hold i g).bind fun o => if o.isSome then holdAll i l else .ret false
noncomputable def impl (B : BoxPar Pt X O) (Q' : GReq Pt (Lab Sl In) X O → Prop) (t : GLog Pt In Sl X O) :
    SH' Pt In Sl X O HX → TP Pt Pb In Sl O HX HY A C ((BB Pb O ⊕ HY) × GLog Pt In Sl X O)
  | .inl (.inl (.info i g)) => (hold i g).map fun o => (.inl (.pub o), t)
  | .inl (.inl _) => Prog.fail
  | .inl (.inr (i, x)) =>
    if B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ x.Ok B then (holdAll i x.r.G).map fun b => (.inl (.bit b), if b then (i, x) :: t else t)
    else .ret (.inl (.bit false), t)
  | .inr x => (inR (inR (call x))).map fun y => (.inr y, t)
def opnT (a : Sl) : TP Pt Pb In Sl O HX HY A C (Option O) :=
  .ask (.inl (.opn a)) fun b => match b with | .inl (.val o) => .ret o | _ => Prog.fail
/-- Open each step and report its value, from step k + 1 on. -/
noncomputable def sync (a : Sl) : List O → Nat → (Nat → Option O) → TP Pt Pb In Sl O HX HY A C (Nat → Option O)
  | [], _, res => .ret res
  | v :: l, k, res => (opnT a).bind fun o => .ask (.inl (.ext a v)) fun _ => sync a l (k + 1) (put res k o)
structure SSt (Pt Pb In Sl X O : Type) where
  ph : Pt → Sl → Ph Pt Pb In X O := fun _ _ => .idle
  log : GLog Pt In Sl X O := []
  /-- the number of reports passed on, and the answers of the steps passed -/
  len : Sl → Option Nat := fun _ => none
  res : Sl → Nat → Option O := fun _ _ => none
def bindT (skip : Bool) (a : Sl) (m : In) : TP Pt Pb In Sl O HX HY A C Unit :=
  if skip then .ret () else .ask (.inl (.bind a m)) fun _ => .ret ()
noncomputable def lookS (t : SSt Pt Pb In Sl X O) (x : GReq Pt (Lab Sl In) X O) :
    TP Pt Pb In Sl O HX HY A C (Option O × SSt Pt Pb In Sl X O) :=
  let a := x.r.lab.1; let k := (t.len a).getD 0
  if x.chk.length < k then .ret (t.res a x.chk.length, t) else
    (bindT (t.len a).isSome a x.r.lab.2.1).bind fun _ =>
    (sync a ((vals x.chk).drop k) k (t.res a)).bind fun res => (opnT a).map fun o =>
      (o, { t with len := put t.len a (some x.chk.length), res := put t.res a res })
noncomputable def simS (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (P : Pol Pt) (B : BoxPar Pt X O)
    (Q' : GReq Pt (Lab Sl In) X O → Prop) (A C : Type) :
    Simu ((Pt × Act Sl In O) ⊕ (((BN Pt (Lab Sl In) X O ⊕ GN Pt (Lab Sl In) X O) ⊕ A) ⊕ HX))
      (Unit ⊕ (((BD Pt (Lab Sl In) X O ⊕ GD Pt (Lab Sl In) X O) ⊕ C) ⊕ HY)) (TI Pt In Sl O HX A) (IC Pt Pb In O HY C) where
  τ := SSt Pt Pb In Sl X O
  t0 := {}
  step s q := match q with
    | .inl (i, x) => if P.cor i then .ret (.inl (), s) else .ask (.inl .appr) fun a => match a with
      | .inl (.appr l) => ((party Γ kind P.ok i ⟨l, s.ph i⟩ x).via (impl B Q') s.log).map fun r =>
          (.inl (), { s with ph := put s.ph i r.1.ph, log := r.2 })
      | _ => Prog.fail
    | .inr (.inl (.inl (.inl .log))) => .ret (.inr (.inl (.inl (.inl (.log [])))), s)
    | .inr (.inl (.inl (.inl (.allow _ _)))) => .ret (.inr (.inl (.inl (.inl (.bit false)))), s)
    | .inr (.inl (.inl (.inr .log))) => .ret (.inr (.inl (.inl (.inr (.log s.log)))), s)
    | .inr (.inl (.inl (.inr (.look x)))) =>
      if AllAsked B.cor s.log x then (lookS s x).map fun r => (.inr (.inl (.inl (.inr (.val r.1)))), r.2)
      else .ret (.inr (.inl (.inl (.inr (.val none)))), s)
    | .inr (.inl (.inr a)) => (inR (inL (call a))).map fun c => (.inr (.inl (.inr c)), s)
    | .inr (.inr x) => (inR (inR (call x))).map fun y => (.inr (.inr y), s)

abbrev EP (Pt Pb In Sl O HX HY A C α : Type) := Prog (IA Pt In Sl HX A) (IC Pt Pb In O HY C) α
/-- Public data seen, the lines, and the true value of the present step if it was opened. -/
structure FSt (Pt Pb In Sl X O : Type) where
  c : Nat → Option Pb := fun _ => none
  ln : Sl → Option (Line In X O) := fun _ => none
  tv : Sl → Option O := fun _ => none
def pubsP (c : Nat → Option Pb) : List Nat → Option (List Pb)
  | [] => some []
  | g :: l => (c g).bind fun x => (pubsP c l).map (x :: ·)
/-- The true value of the present step, which exists while all reports are true. -/
noncomputable def truth (t : FSt Pt Pb In Sl X O) (a : Sl) (m : In) : EP Pt Pb In Sl O HX HY A C (O × FSt Pt Pb In Sl X O) :=
  match t.tv a with
  | some v => .ret (v, t)
  | none => .ask (.inl (.opn a m)) fun b => match b with
    | .inl (.val (some v)) => .ret (v, { t with tv := put t.tv a (some v) })
    | _ => Prog.fail
noncomputable def simT (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (d : Dist O) (A C : Type) :
    Simu (TI Pt In Sl O HX A) (IC Pt Pb In O HY C) (IA Pt In Sl HX A) (IC Pt Pb In O HY C) where
  τ := FSt Pt Pb In Sl X O
  t0 := {}
  step t q := match q with
    | .inl .appr => .ask (.inl .appr) fun b => .ret (b, t)
    | .inl (.hold i g) => .ask (.inl (.hold i g)) fun b => match b with
      | .inl (.pub (some p)) => .ret (b, { t with c := put t.c g (some p) })
      | _ => .ret (b, t)
    | .inl (.bind a m) => .ask (.inl (.bind a m)) fun b => match b, pubsP t.c (Γ.G a) with
      | .inl (.bit true), some p => (inR (inR (Γ.next a p m []).prog)).map fun o =>
          (b, { t with ln := put t.ln a (some ⟨m, [], true, o, none⟩), tv := put t.tv a none })
      | .inl (.bit true), none => Prog.fail
      | _, _ => .ret (b, t)
    | .inl (.opn a) => match t.ln a with
      | some l => match l.cur with
        | some _ => (if l.ok then truth t a l.m else .ret (Γ.o0, t)).bind fun r => .coin (shown kind (some d) l r.1) fun o =>
            .ret (.inl (.val o), { r.2 with ln := put r.2.ln a (some { l with seen := o }) })
        | none => .ret (.inl (.val none), t)
      | none => .ret (.inl (.val none), t)
    | .inl (.ext a v) => match t.ln a, pubsP t.c (Γ.G a) with
      | some l, some p => match l.cur with
        | some φ => (if l.ok then truth t a l.m else .ret (Γ.o0, t)).bind fun r =>
            (inR (inR (Γ.next a p l.m (vals l.cl ++ [v])).prog)).map fun o => (.inl (.bit true),
              { r.2 with ln := put r.2.ln a (some ⟨l.m, l.cl ++ [(φ, v)], l.ok && decide (r.1 = v), o, none⟩)
                         tv := put r.2.tv a none })
        | none => .ret (.inl (.bit false), t)
      | _, _ => .ret (.inl (.bit false), t)
    | .inr x => .ask (.inr x) fun b => .ret (b, t)

/-- The values of the source S depend on a hidden value u, drawn from D at the start. -/
noncomputable def withMask (S : Src Pt Pb X₀ A C) (D : Dist U) (emb : U → Nat → X₀ → X) : Src Pt Pb X A C where
  σ := U × S.σ
  init := D.bind fun u => S.init.map fun s => (u, s)
  hon s q := (S.hon s.2 q).map fun r => (r.1.map fun x => (x.1, emb s.1 q.2 x.2), (s.1, r.2))
  adv s q := (S.adv s.2 q).map fun r => (r.1, (s.1, r.2))
def lift (emb : U → Nat → X₀ → X) (u : U) (c : Cache Pb X₀) : Cache Pb X := fun g => (c g).map fun x => (x.1, emb u g x.2)
/-- **Masked steps.** For each slot a and step n ≥ 2 that opens as a sum there is a shift of the hidden value by δ that keeps its
distribution, adds δ to each map of this step, and changes no map of an earlier step or of another slot. Adding δ from d hides a value. -/
structure Masked (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (D : Dist U) (emb : U → Nat → X₀ → X) (x0 : X) (d : Dist O) where
  add : O → O → O
  sh : Sl → Nat → O → U → U
  mass : d.mass = 1
  hide : ∀ y (G : O → Rat), d.E (fun δ => G (add y δ)) = d.E G
  pres : ∀ a n δ (G : U → Rat), D.E (fun u => G (sh a n δ u)) = D.E G
  own : ∀ a p m vs φ, vs ≠ [] → kind (vs.length + 1) = .sum → Yields (Γ.next a p m vs) (some φ) → ∀ (c : Cache Pb X₀) u δ,
    pubs (lift emb u c) (Γ.G a) = some p → (Γ.W a p).isSome →
    φ ((lift emb (sh a (vs.length + 1) δ u) c).val x0) = add (φ ((lift emb u c).val x0)) δ
  keep : ∀ a n δ a' p m vs φ, (a' ≠ a ∨ vs.length + 1 < n) → Yields (Γ.next a' p m vs) (some φ) → ∀ (c : Cache Pb X₀) u,
    φ ((lift emb (sh a n δ u) c).val x0) = φ ((lift emb u c).val x0)

end Frm.Sum
