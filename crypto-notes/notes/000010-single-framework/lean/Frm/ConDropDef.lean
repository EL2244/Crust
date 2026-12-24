import Frm.ConStep
namespace Frm.Con
open Skel Comp Classical Frm.Lss
variable {Pt In N Im Rep Msg S Pb HX HY A : Type} (L : LPrg Pt In N Im Rep Msg S Pb HX HY)

/-- The parties in Z count as corrupt. -/
def more (P : Pol Pt) (Z : Pt → Bool) : Pol Pt := ⟨fun i => P.cor i || Z i, P.ok⟩
abbrev MQ (Pt In Rep A HX : Type) := CA Pt In Rep A ⊕ TA HX
abbrev MC (Pt In Im Msg Pb Rep HY : Type) := CC Pt In Im Msg Pb ⊕ TC Pt In Rep HY
structure DSt (Pt In N Rep A : Type) where
  a : Option A := none
  given : List Pt := []
  log : List (Pt × Ctx Pt In Rep) := []
  /-- the whole state of a party in Z -/
  st : Pt → LSt Pt In N Rep := fun _ => {}
  run : Pt → Nat → Option (Ctx Pt In Rep) := fun _ _ => none
/-- Tags on the simulator's log, and HX calls passed on. -/
noncomputable def own (cor : Pt → Bool) (l : List (Pt × Ctx Pt In Rep)) :
    TgH Pt (Ctx Pt In Rep) ⊕ HX → Prog (MQ Pt In Rep A HX) (MC Pt In Im Msg Pb Rep HY) ((Bool ⊕ HY) × List (Pt × Ctx Pt In Rep))
  | .inl (.send i x) => .ret (.inl true, (i, x) :: l)
  | .inl (.check j x) => .ret (.inl (decide (cor j = true ∨ (j, x) ∈ l)), l)
  | .inr x => (inR (inR (call x))).map fun y => (.inr y, l)
/-- The context after the step x of a party with the contexts ρ. -/
def after (ρ : Nat → Option (Ctx Pt In Rep)) : LAct Pt In Rep → Option (Nat × Ctx Pt In Rep)
  | .draw _ => none
  | .begin a W m r => some (a, (W, m, [r]))
  | .reply a r => (ρ a).map fun c => (a, (c.1, c.2.1, c.2.2 ++ [r]))
/-- The echo lacks a tag of a party in Z. -/
def Lacks (P : Pol Pt) (Z : Pt → Bool) (t : DSt Pt In N Rep A) (i : Pt) : LAct Pt In Rep → Prop
  | .reply a _ => ∃ c, t.run i a = some c ∧ L.echo c.2.2.length = true ∧ ∃ j ∈ c.1, Z j = true ∧ P.cor j = false ∧ (j, c) ∉ t.log
  | _ => False
noncomputable def note (t : DSt Pt In N Rep A) (i : Pt) (x : LAct Pt In Rep) : CC Pt In Im Msg Pb → DSt Pt In N Rep A
  | .out (.msg _) => match after (t.run i) x with
    | some y => { t with log := (i, y.2) :: t.log, run := put t.run i (put (t.run i) y.1 (some y.2)) }
    | none => t
  | _ => t
noncomputable def simD (P : Pol Pt) (Z : Pt → Bool) (vis : A → Pt → S) :
    Simu (MQ Pt In Rep A HX) (MC Pt In Im Msg Pb Rep HY) (MQ Pt In Rep A HX) (MC Pt In Im Msg Pb Rep HY) where
  τ := DSt Pt In N Rep A
  t0 := {}
  step t q := match q with
    | .inl (.act i x) =>
      if Z i = true then (match t.a with
        | some a => if P.cor i = false ∧ i ∈ t.given then
            (inL (call .pub)).bind fun p => (inL (call .appr)).bind fun l => match p, l with
              | .pub (some p), .appr l => ((act L P.ok i (p, vis a i) l (t.st i) x).via (own P.cor) t.log).map fun r =>
                  (.inl (.out r.1.1), { t with log := r.2, st := put t.st i r.1.2 })
              | _, _ => Prog.fail
          else .ret (.inl (.out .no), t)
        | none => .ret (.inl (.out .no), t))
      else if Lacks L P Z t i x then .ret (.inl (.out .no), t)
      else (inL (call (.act i x))).map fun c => (.inl c, note t i x c)
    | .inl (.name a) => (inL (call (.name a))).map fun c => (.inl c, { t with a := some (t.a.getD a) })
    | .inl (.give i) => (inL (call (.give i))).map fun c => (.inl c, if t.a.isSome then { t with given := i :: t.given } else t)
    | .inl q => (inL (call q)).map fun c => (.inl c, t)
    | .inr (.inl _) => .ret (.inr (.inl t.log), t)
    | .inr (.inr x) => (inR (inR (call x))).map fun y => (.inr (.inr y), t)

end Frm.Con
