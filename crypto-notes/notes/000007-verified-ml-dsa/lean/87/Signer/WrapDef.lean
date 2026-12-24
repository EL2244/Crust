import Signer.Mid
import Signer.MaskDef
/-! The signer over the service for masks. -/
namespace MlDsa.Signer.Sd
open Skel Skel.Q Classical Spec
open Problems (Y Env Key Rho Mat bytesOf rhoBytes tOf sigW1 solOf)

abbrev Nm := Seed × Y
def Nm.enc (p : Nm) : Bytes := bytesOf p.1 ++ bytesOf p.2
abbrev Up (α : Type) := Prog (MQ Nm) MA α
def upH (p : XQ) : Up Y := .ask (.xof p) fun | .inl y => .ret y | _ => Prog.fail
def upPass (A : Mat) (chal : Y → Sig.NP Int) (s : Nat → Int) (r : Req) : Up View := .ask .next fun
  | .inr y => (upH (hpt (r.μ ++ high (commitment A r y)))).map (realView A chal s r y)
  | _ => Prog.fail
abbrev Both := Top × List (Req × View)
variable (E : Env) (pad : Orc.Pad) (ρ : Rho) (s : Nat → Int)
def keyAt : Key := ⟨ρ, tOf (E.xa ρ) s⟩
/-- The answer to a signing call with the attempts l. -/
noncomputable def told (quick : Bool) (l : List View) : Ans :=
  .seen ((.reveal (rhoBytes ρ) :: events quick (l.map (passOf E (keyAt E ρ s)))).map outside)
/-- pats: the patterns of ExpandS; short: a stream ran out. -/
noncomputable def sgn (pats : List (List Nat)) (short : Prop) (tr : Y) (t : Both) : Cmd → Up (Ans × Both)
  | .xof p => ((Orc.known E pad p).elim (upH p) .ret).map fun y => (.y y, t)
  | .make => if t.1.made then .ret (.seen [], t) else
    let shown : List Ev := .reveal (rhoBytes ρ) :: pats.map .reveal
    if short then .ret (.seen (shown ++ [.reply [] []]), ({ t.1 with made := true }, t.2)) else
    .ret (.seen (shown ++ [.reveal ((keyAt E ρ s).pk.drop 32), .reply (keyAt E ρ s).pk []]), ({ t.1 with made := true, tr := some tr }, t.2))
  | .sign g quick ext msg rnd => match g, t.1.tr with
    | 0, some tr =>
      if ext ∧ msg.nat.length ≠ 64 ∨ ¬ ext ∧ msg.nat = [] then .ret (.seen [.reply [] []], t) else
      (if ext then .ret (Orc.chunk msg.nat 0) else upH (hpt (bytesOf tr ++ msg.nat))).bind fun μ =>
        match t.1.memo.lookup (rnd, bytesOf μ) with
        | some l => .ret (told E ρ s quick l, ({ t.1 with memo := ((rnd, bytesOf μ), l) :: t.1.memo }, t.2))
        | none => .ask (.begin (rnd, μ)) fun _ =>
          (upTo (fun v => (passOf E (keyAt E ρ s) v).stops) (fun _ => upPass (E.xa ρ) E.chal s { μ := bytesOf μ }) 1024 0).map fun l =>
            (told E ρ s quick l, ({ t.1 with memo := ((rnd, bytesOf μ), l) :: t.1.memo },
              (l.map fun v => ({ μ := bytesOf μ }, v)).reverse ++ t.2))
    | _, _ => .ret (.seen [], t)
  | .again _ | .expose _ => Prog.fail
noncomputable def judge (strong : Bool) (r : Forgery × Both) : Up Bool :=
  match r.1.1, r.2.1.tr, sigW1 E (keyAt E ρ s) r.1.2.2.nat with
  | 0, some tr, some w1 => (upH (hpt (bytesOf tr ++ r.1.2.1.nat))).bind fun μ =>
    let x := solOf E (keyAt E ρ s) r.1.2.2.nat w1 μ
    (upH (solPt x)).map fun y => decide (x.Ok (E.xa ρ) (tOf (E.xa ρ) s) (E.chal y) ∧ Fresh strong x r.2.2)
  | _, _, _ => Prog.fail
variable {G : Reg XQ Y}
noncomputable def signer (strong : Bool) (A : AdvQ G) (pats : List (List Nat)) (short : Prop) : QP (reg G) (MQ Nm) MA Bool :=
  (QP.ofProg (upH (hpt (keyAt E ρ s).pk))).bind fun tr =>
    ((land E pad A).via (sgn E pad ρ s pats short tr) (fun _ => []) ({}, [])).bind fun r => .ofProg (judge E ρ s strong r)

/-- What the signer uses of a table O on streams, beside the table h of the other points. -/
structure Tab (E : Env) (O h : XQ → Y) : Prop where
  H : ∀ x i, x.length ≠ 64 → O (.shake256, x, i) = h (.shake256, x, i)
  xa : ∀ ρ, Gives O (Fips.expandA (rhoBytes ρ)) (Problems.tab 56 (Orc.hats (E.xa ρ)))
  mat : ∀ ρ, Fips.matrix (Problems.tab 56 (Orc.hats (E.xa ρ))) = E.xa ρ
  sb : ∀ c : Problems.Ctilde, Gives O (Fips.sampleInBall (bytesOf c)) (Sig.sibLoop
    (fun t => ((bytesOf (E.sb c)).getD (t / 8) 0).testBit (t % 8)) ((bytesOf (E.sb c)).drop 8) 196 fun _ => 0)
/-- The private key. -/
noncomputable def skAt (K : Bytes) (tr : Y) : Bytes :=
  skOf (rhoBytes ρ) K (bytesOf tr) s (flat (Problems.abar (E.xa ρ) (Problems.polysQ s)))
/-- Attempts that show the same. -/
structure PassEq (p p' : Pass) : Prop where
  shows : ∀ quick, p.shows quick = p'.shows quick
  stops : p.stops = p'.stops
  sig : p.sig = p'.sig
end MlDsa.Signer.Sd
